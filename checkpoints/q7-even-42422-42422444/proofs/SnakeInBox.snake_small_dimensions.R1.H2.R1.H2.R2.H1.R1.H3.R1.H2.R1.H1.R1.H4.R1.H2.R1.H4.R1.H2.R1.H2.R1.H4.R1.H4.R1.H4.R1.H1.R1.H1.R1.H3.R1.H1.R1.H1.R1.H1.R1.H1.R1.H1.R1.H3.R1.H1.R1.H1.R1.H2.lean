import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28895 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822230220953321111580) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 14630469686) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 1080989262411546724) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 7969849198544423469064) (lf 2056411) (lf 2056411))) (node (node (lf 81000834017446539126980612) (lf 1116978477548781596) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 1116994970223198266) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426767385) (lf 1130507970007253012) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244351) (lf 7305631310497920057364) (lf 3244351) (lf 3244351))) (node (node (lf 83418980732527781374738436) (lf 9150611975841031946284) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 137451705688242) (lf 868424) (lf 137451705688242) (lf 137451705688242)) (node (lf 130307497435301) (lf 1130522264866586662) (lf 130307497435301) (lf 130307497435301)) (node (lf 14228185172) (lf 104460584468506) (lf 14228185172) (lf 14228185172))) (node (node (lf 14966595743) (lf 8265123228703135580212) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1080980466318524500) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058063) (lf 666607513386516488) (lf 132507192058063) (lf 132507192058063)) (node (lf 102261695397912) (lf 909834889216999492) (lf 102261695397912) (lf 102261695397912)))) (node (node (node (lf 1597575) (lf 1116978477548355612) (lf 1597575) (lf 1597575)) (node (lf 828759099600830600) (lf 123152416636982) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15101190349) (lf 1103463281693196296) (lf 15101190349) (lf 15101190349)) (node (lf 3178761) (lf 972852293282758664) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723245044590002182) (lf 94565113970732) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 8412670166292385923136) (lf 16174686353) (lf 16174686353)) (node (lf 50033349713947) (lf 1130525562327777302) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178841) (lf 7453376399873705295892) (lf 3178841) (lf 3178841))) (node (node (lf 84022336846697872777953286) (lf 98963160481844) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935583390) (lf 1117019159478976584) (lf 105565935583390) (lf 105565935583390)) (node (lf 127008828350631) (lf 1130534360165761072) (lf 127008828350631) (lf 127008828350631)) (node (lf 1117018060974129252) (lf 101165808025632) (lf 1117018060974129252) (lf 1117018060974129252))) (node (node (lf 87046201075363972785569808) (lf 1116991671688314932) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12027736546106338197510) (lf 131956428636256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507124990128) (lf 7010438362724686807048) (lf 132507124990128) (lf 132507124990128)) (node (lf 136347495497752) (lf 7969876249829001691198) (lf 136347495497752) (lf 136347495497752)))) (node (node (node (lf 11074084997) (lf 85770363273244) (lf 11074084997) (lf 11074084997)) (node (lf 3221594148) (lf 7822284280641524072506) (lf 3221594148) (lf 3221594148)) (node (lf 14295916739) (lf 1103490769484300296) (lf 14295916739) (lf 14295916739)) (node (lf 3326223) (lf 8191020978444014092300) (lf 3326223) (lf 3326223))) (node (node (lf 2214731785) (lf 1008900880974020652) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 981890280339488832) (lf 1482805) (lf 1482805)) (node (lf 1008928926708908190) (lf 16845176858) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1105944) (lf 7969732112650693017622) (lf 1105944) (lf 1105944))) (node (node (lf 48930482233353) (lf 918833285130944564) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115624272032) (lf 136353133035596) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528037642341) (lf 138001460822078) (lf 66528037642341) (lf 66528037642341)) (node (lf 85770362912792) (lf 972878685588357156) (lf 85770362912792) (lf 85770362912792))) (node (node (lf 6644097059) (lf 102263037575222) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 16107159664) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 7010483398720960593928) (lf 2023603) (lf 2023603)) (node (lf 15301640216) (lf 8191246189211708604484) (lf 15301640216) (lf 15301640216)))) (node (node (node (lf 1630343) (lf 10470015004) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 12483117114) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1130500272888872972) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 891789699013197836) (lf 3211553) (lf 3211553))) (node (node (lf 5570207763) (lf 119858310889516) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 9150666030031676768320) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 1130500274499485732) (lf 6913040483) (lf 6913040483)) (node (lf 136347495350283) (lf 882787997316579350) (lf 136347495350283) (lf 136347495350283))) (node (node (lf 10738704524) (lf 8043735278220454035508) (lf 10738704524) (lf 10738704524)) (node (lf 15235375299) (lf 136353669906516) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 1130525565817438282) (lf 15906676909) (lf 15906676909)) (node (lf 1026919677798285336) (lf 7969849215037097885734) (lf 1026919677798285336) (lf 1026919677798285336))) (node (node (lf 12148056227) (lf 7114129462) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 9150666044325327929434) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 8781397851398063046664) (lf 8523800679) (lf 8523800679)) (lf 126450951569432)))) (node (node (node (node (lf 286731) (lf 8486313007608072929308) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 868406) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 1080989263351119972) (lf 7449731143) (lf 7449731143)) (node (lf 16779215084) (lf 7305793433487435923464) (lf 16779215084) (lf 16779215084))) (node (node (lf 95118293049477) (lf 8043591158634331406380) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333678096) (lf 954868679756546112) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103972048137830297449857048) (lf 137998642249748) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227973) (lf 828753600833699860) (lf 3227973) (lf 3227973))) (node (node (lf 117110136283283) (lf 1116987273641803820) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 1035947767908483144) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003074083391570215076) (lf 1103512761730449446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 15301927012) (lf 7231862355198526914592) (lf 15301927012) (lf 15301927012))) (node (node (lf 999903581619609750) (lf 8855419039062914973748) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1026937276964839618) (lf 1080980467258097748) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1080995317645164718) (lf 7010429355525432049672) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 12885426200) (lf 1071964475802632260) (lf 12885426200) (lf 12885426200)))) (node (node (node (lf 873787397950718084) (lf 837755301054070812) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101166882275464) (lf 1080989262411497526) (lf 101166882275464) (lf 101166882275464)) (node (lf 15101173905) (lf 137997836304392) (lf 15101173905) (lf 15101173905)) (node (lf 3293449) (lf 5534689831825006821388) (lf 3293449) (lf 3293449))) (node (node (lf 1695889) (lf 7084387488397454164012) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 119859653066816) (lf 3691421747) (lf 3691421747)) (node (lf 137453853434066) (lf 137999446966298) (lf 137453853434066) (lf 137453853434066)) (node (lf 3211615) (lf 909808495569223700) (lf 3211615) (lf 3211615))) (node (node (lf 86871553228934) (lf 7084387492795500675124) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 8456585288) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846534) (lf 134703463465030) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 774704900767711256) (lf 855771897110446112) (lf 774704900767711256) (lf 774704900767711256))) (node (node (lf 106113677893777) (lf 864793387331960886) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457663250566) (lf 15301689444) (lf 126457663250566) (lf 126457663250566)) (node (lf 811091) (lf 7969669054559328321544) (lf 811091) (lf 811091)) (node (lf 1026932871938015256) (lf 8191246185913173721150) (lf 1026932871938015256) (lf 1026932871938015256)))) (node (node (node (lf 13221601413) (lf 8043735265026314502172) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 8412580091001303466042) (lf 11879686285) (lf 11879686285)) (node (lf 981901281160872082) (lf 1130522262853320712) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326229) (lf 891789696731136012) (lf 3326229) (lf 3326229))) (node (node (lf 10805715085) (lf 1080958476085690412) (lf 10805715085) (lf 10805715085)) (node (lf 29140413874196) (lf 1008911878103760960) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610177917086) (lf 138001058627616) (lf 122610177917086) (lf 122610177917086)) (node (lf 136348502523928) (lf 7969786155846221561878) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 85231410240267290920763402) (lf 1026919677798449204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 8486529206778466173004) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 1103500669115629636) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 981879282806915096) (lf 828759099599880230) (lf 981879282806915096) (lf 981879282806915096))) (node (node (lf 15235063971) (lf 981890277923356726) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1008926170412744794) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 8191075019440519381000) (lf 1859795) (lf 1859795)) (node (lf 16643981336) (lf 1071964470836527172) (lf 16643981336) (lf 16643981336)))) (node (node (node (lf 79791760533807327459983364) (lf 8486511165991677591580) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 981886980462428218) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 1130512367516958732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195173) (lf 828744804740546580) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 136350985551916) (lf 10134659219) (lf 10134659219)) (node (lf 531458844581576726) (lf 1035940071326974024) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15504023779) (lf 1103500666968145956) (lf 15504023779) (lf 15504023779)) (node (lf 116553870278663) (lf 8781541974282720559126) (lf 116553870278663) (lf 116553870278663))) (node (node (lf 2214846491) (lf 954862084163272756) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 8855419056655101018196) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856929895) (lf 1130534362850115672) (lf 62129856929895) (lf 62129856929895)) (node (lf 98964502642712) (lf 972868785957175334) (lf 98964502642712) (lf 98964502642712))) (node (node (lf 12148121765) (lf 954875276826345526) (lf 12148121765) (lf 12148121765)) (node (lf 5167939596) (lf 1026943867457142880) (lf 5167939596) (lf 5167939596)) (node (lf 16645021926) (lf 792708308187611144) (lf 16645021926) (lf 16645021926)) (lf 136347495776280)))) (node (node (node (node (lf 548899) (lf 810733703289798684) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 1008926169741606966) (lf 12416508069) (lf 12416508069)) (node (lf 1827023) (lf 9150666050922397696102) (lf 1827023) (lf 1827023)) (node (lf 69826908110910) (lf 7453376393276635529224) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 918828891648401540) (lf 837764092583657516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607919) (lf 1116998268757803072) (lf 132504104607919) (lf 132504104607919)) (node (lf 136354476007636) (lf 1130500273559961622) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227975) (lf 972878684514615316) (lf 3227975) (lf 3227975))) (node (node (lf 117110136283269) (lf 837768490630168628) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 123153758814280) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 1130511270421233712) (lf 61029942616103) (lf 61029942616103)) (node (lf 16644104312) (lf 7305658338692754096160) (lf 16644104312) (lf 16644104312))) (node (node (lf 53328528777241) (lf 8486511179185817124916) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 126458467762266) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 7969660047360073564168) (lf 1974385) (lf 1974385)) (node (lf 105561572507672) (lf 108864000032838) (lf 105561572507672) (lf 105561572507672)))) (node (node (node (lf 2483101701) (lf 8412580074508629049372) (lf 2483101701) (lf 2483101701)) (node (lf 12550791331) (lf 1080990361923141686) (lf 12550791331) (lf 12550791331)) (node (lf 123159128408208) (lf 1103473177297993736) (lf 123159128408208) (lf 123159128408208)) (node (lf 3244301) (lf 6124985642184786214924) (lf 3244301) (lf 3244301))) (node (node (lf 1433759) (lf 864785691287486508) (lf 1433759) (lf 1433759)) (node (lf 3959840803) (lf 12885770304) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 16845832218) (lf 1826911) (lf 1826911)) (node (lf 3309929) (lf 82470351618070) (lf 3309929) (lf 3309929))) (node (node (lf 13745439023113) (lf 9150422829054728552500) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362584096) (lf 8486457149184428113996) (lf 4362584096) (lf 4362584096)) (node (lf 1108016365720617126) (lf 16443179112) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 918820090991050776) (lf 7969885240535582031904) (lf 918820090991050776) (lf 918820090991050776))) (node (node (lf 864779649745649808) (lf 12482723894) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 40136939708425) (lf 15435907174) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 738665108095582216) (lf 2023669) (lf 2023669)) (node (lf 981901273039798296) (lf 909831585313407038) (lf 981901273039798296) (lf 981901273039798296)))) (node (node (node (lf 1105927) (lf 8855392004271011168284) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 864793391492759610) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1103512759717183496) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 8191075021639542636556) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 8412634126500250615852) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 1026926276613275712) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332622901280) (lf 1130512368859136032) (lf 53332622901280) (lf 53332622901280)) (node (lf 98965106786356) (lf 972878684648833046) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 18143888236565) (lf 98964502806580) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 9150666036628746534988) (lf 13356277955) (lf 13356277955)) (node (lf 60480320979018) (lf 1130514570432561222) (lf 60480320979018) (lf 60480320979018)) (node (lf 94566456066072) (lf 891813892429758502) (lf 94566456066072) (lf 94566456066072))) (node (node (lf 1466531) (lf 105560230330422) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 9150612001129799385178) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 7969732104954111623176) (lf 2040053) (lf 2040053)) (node (lf 1026943867054456856) (lf 1071965570348154950) (lf 1026943867054456856) (lf 1026943867054456856)))) (node (node (node (lf 79174032212100) (lf 8486529180390187106332) (lf 79174032212100) (lf 79174032212100)) (node (lf 1564847) (lf 1026922976736215098) (lf 1564847) (lf 1564847)) (node (lf 66526963769429) (lf 134699570495500) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260711) (lf 675621314945531924) (lf 3260711) (lf 3260711))) (node (node (lf 14161207443) (lf 8855419034664868462636) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 1026937269984591944) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 134702523793446) (lf 15504007331) (lf 15504007331)) (node (lf 136348502523976) (lf 855771894291628058) (lf 136348502523976) (lf 136348502523976))) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 8486529211176512684116) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826572574823) (lf 138004682096744) (lf 69826572574823) (lf 69826572574823)) (node (lf 116553870131224) (lf 972874283515314224) (lf 116553870131224) (lf 116553870131224))) (node (node (lf 15369412773) (lf 14227767350) (lf 15369412773) (lf 15369412773)) (node (lf 112713566560397) (lf 1117015860944126048) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121139304) (lf 891813890416492552) (lf 8121139304) (lf 8121139304)) (lf 136347898544152)))) (node (node (node (node (lf 1335429) (lf 954848888547098652) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 1080983764853276726) (lf 12416589989) (lf 12416589989)) (node (lf 16040714443) (lf 136347898544234) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 8781541966586139164680) (lf 3195139) (lf 3195139))) (node (node (lf 647185) (lf 954857684640120876) (lf 647185) (lf 647185)) (node (lf 132504104607917) (lf 8412634137495366893632) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1103490770423824406) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 855765300040679444) (lf 3162443) (lf 3162443))) (node (node (lf 954862087049461892) (lf 12080037940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691405487) (lf 1117018059967332424) (lf 106115691405487) (lf 106115691405487)) (node (lf 65428391780391) (lf 1103500667773452336) (lf 65428391780391) (lf 65428391780391)) (node (lf 1117015861950873696) (lf 882806692772347936) (lf 1117015861950873696) (lf 1117015861950873696))) (node (node (lf 87045020344130017658339344) (lf 1026919678201331764) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027628456416746422278) (lf 14630764634) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584153648) (lf 5903633718300100444168) (lf 7584153648) (lf 7584153648)) (node (lf 125351037042712) (lf 118759604682840) (lf 125351037042712) (lf 125351037042712)))) (node (node (node (lf 4630618117) (lf 10469572636) (lf 4630618117) (lf 4630618117)) (node (lf 12483657890) (lf 8456585270) (lf 12483657890) (lf 12483657890)) (node (lf 131956429389968) (lf 138001058430984) (lf 131956429389968) (lf 131956429389968)) (node (lf 3211535) (lf 7231790286609372577804) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 864785693569187884) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 8412697187890150195264) (lf 12148170899) (lf 12148170899)) (node (lf 12913288357932668928030) (lf 138001997414426) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346057) (lf 8043645206227906461748) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691389089) (lf 123158993305676) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273498697) (lf 1130512370872401982) (lf 57731273498697) (lf 57731273498697)) (node (lf 1026906483658555416) (lf 972865487422292000) (lf 1026906483658555416) (lf 1026906483658555416))) (node (node (lf 1008911880453062800) (lf 1035930175722176566) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57730333745221) (lf 16107044970) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007219) (lf 972852292208508936) (lf 2007219) (lf 2007219)) (node (lf 1117009263874179096) (lf 999903577860980798) (lf 1117009263874179096) (lf 1117009263874179096)))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (node (lf 48384216432660) (lf 1130485979237498892) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195163) (lf 101164465848332) (lf 3195163) (lf 3195163))) (node (node (lf 1450129) (lf 116559775957036) (lf 1450129) (lf 1450129)) (node (lf 1098977826827436180) (lf 1035933475868033088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025179297) (lf 134700912672800) (lf 123710025179297) (lf 123710025179297)) (node (lf 1116991672695062580) (lf 7305766419586253045782) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 17594132365324) (lf 8486421107193269551156) (lf 17594132365324) (lf 17594132365324)) (node (lf 13624729795) (lf 125358553464916) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 134703462809670) (lf 16175177957) (lf 16175177957)) (node (lf 954862082686615576) (lf 101166210678822) (lf 954862082686615576) (lf 954862082686615576))) (node (node (lf 55528894341157) (lf 589878) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593524939) (lf 1035947769519194202) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543)) (node (lf 125351439925272) (lf 1071975465952804952) (lf 125351439925272) (lf 125351439925272)))) (node (node (node (lf 1155085) (lf 1026906485403975708) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1035930175990972474) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865689) (lf 1130494775867523092) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211569) (lf 81370839990292) (lf 3211569) (lf 3211569))) (node (node (lf 29139004497941) (lf 1008900881645305900) (lf 29139004497941) (lf 29139004497941)) (node (lf 4161232946) (lf 14630469704) (lf 4161232946) (lf 4161232946)) (node (lf 57181383442468) (lf 1130511269750145062) (lf 57181383442468) (lf 57181383442468)) (node (lf 1026932871938015243) (lf 101166210138138) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 6375596055) (lf 12080463924) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 1026937271729553492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438324303) (lf 7305541231908302716936) (lf 69826438324303) (lf 69826438324303)) (node (lf 136347495350296) (lf 972881985465417790) (lf 136347495350296) (lf 136347495350296))) (node (node (lf 8412526040113556504708) (lf 1035944469373550646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906480269) (lf 1035953265735155812) (lf 15906480269) (lf 15906480269)) (node (lf 136905708437720) (lf 101164197412872) (lf 136905708437720) (lf 136905708437720)) (lf 8486276978811053899804))))) (node (node (node (node (node (lf 155653) (lf 98966515908636) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 15033172022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989323) (lf 1117018059967381604) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 8191210127429340741640) (lf 2056379) (lf 2056379))) (node (node (lf 81000834017453136398098442) (lf 9150666010240467468316) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11215908654132681342992) (lf 102263037968442) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12691792317210304249880) (lf 1103489670777962516) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277119) (lf 7969714097152671875092) (lf 3277119) (lf 3277119))) (node (node (lf 83418980840616371454885892) (lf 1026915281496997932) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564735) (lf 16107044936) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 1130525563401519142) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1026937272333533268) (lf 972886377069330458) (lf 1026937272333533268) (lf 1026937272333533268))) (node (node (lf 12819095703) (lf 8412697181293080428596) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 1117009263874359380) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192058031) (lf 5903624711100845686792) (lf 132507192058031) (lf 132507192058031)) (node (lf 1116994970222805016) (lf 972885284000301124) (lf 1116994970222805016) (lf 1116994970222805016)))) (node (node (node (lf 1335443) (lf 85770363125788) (lf 1335443) (lf 1335443)) (node (lf 101166882275492) (lf 1117015860944044086) (lf 101166882275492) (lf 101166882275492)) (node (lf 16174932173) (lf 1130484879457419272) (lf 16174932173) (lf 16174932173)) (node (lf 3211529) (lf 8781623031379431981064) (lf 3211529) (lf 3211529))) (node (node (lf 1187975) (lf 1080958476085542956) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 954868681233039424) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154083914) (lf 134700241584150) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227993) (lf 7969885233938512265236) (lf 3227993) (lf 3227993))) (node (node (lf 10256524826167014998022) (lf 1080962874132054068) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864796144299262110) (lf 126452293746760) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941351) (lf 138001461477438) (lf 135805726941351) (lf 135805726941351)) (node (lf 125352782102539) (lf 1071957877122252832) (lf 125352782102539) (lf 125352782102539))) (node (node (lf 106113677910173) (lf 98964503085108) (lf 106113677910173) (lf 106113677910173)) (node (lf 113263053914246) (lf 136354475212896) (lf 113263053914246) (lf 113263053914246)) (node (lf 974947) (lf 7231799291609604079624) (lf 974947) (lf 974947)) (node (lf 8456306712) (lf 8191237178713918963774) (lf 8456306712) (lf 8456306712)))) (node (node (node (lf 13221568645) (lf 7822338307344378200092) (lf 13221568645) (lf 13221568645)) (node (lf 3221594124) (lf 105565599039546) (lf 3221594124) (lf 3221594124)) (node (lf 14295916691) (lf 1130512367248523272) (lf 14295916691) (lf 14295916691)) (node (lf 3178773) (lf 666609717644263436) (lf 3178773) (lf 3178773))) (node (node (lf 3288473609) (lf 1026915279751938092) (lf 3288473609) (lf 3288473609)) (node (lf 29140480991253) (lf 8412724209487914467392) (lf 29140480991253) (lf 29140480991253)) (node (lf 123160269373598) (lf 138004682096666) (lf 123160269373598) (lf 123160269373598)) (node (lf 125353386082328) (lf 738672809240461334) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 396334361072533512) (lf 954862082686779444) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 106115624206496) (lf 13691240524) (lf 106115624206496) (lf 106115624206496)) (node (lf 62129454227529) (lf 1130534361105285182) (lf 62129454227529) (lf 62129454227529)) (node (lf 94561624227864) (lf 101166076461092) (lf 94561624227864) (lf 94561624227864))) (node (node (lf 11208532131) (lf 105557948629046) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 16644030584) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056419) (lf 7231844327605877866504) (lf 2056419) (lf 2056419)) (node (lf 15435874328) (lf 891820485338775620) (lf 15435874328) (lf 15435874328)))) (node (node (node (lf 1122313) (lf 981870487788011548) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 134702523580428) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244321) (lf 1071933684510949388) (lf 3244321) (lf 3244321))) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 1080969472141819968) (lf 65425170161703) (lf 65425170161703)) (node (lf 7181475939) (lf 138001058660388) (lf 7181475939) (lf 7181475939)) (node (lf 102263641948218) (lf 7969885235038023893014) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 10537304204) (lf 8265096207105371308084) (lf 10537304204) (lf 10537304204)) (node (lf 8338874188302428700867) (lf 14228111444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 138002266128458) (lf 15906480301) (lf 15906480301)) (node (lf 1035926877187244056) (lf 855775195645329446) (lf 1035926877187244056) (lf 1035926877187244056))) (node (node (lf 15369281699) (lf 131948912115766) (lf 15369281699) (lf 15369281699)) (node (lf 5167988804) (lf 1080983765792981082) (lf 5167988804) (lf 5167988804)) (node (lf 8523800631) (lf 7010555456314998652936) (lf 8523800631) (lf 8523800631)) (lf 1080990361923141656)))) (node (node (node (node (lf 548875) (lf 810733701947621404) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 16107044918) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 1117018060370149476) (lf 7449862223) (lf 7449862223)) (node (lf 69826975227967) (lf 7969876220142187741192) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 112711552966797) (lf 8412526040109193527340) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 12885491776) (lf 11879702701) (lf 11879702701)) (node (lf 136904298930389) (lf 137998775828502) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342661) (lf 855785094202769428) (lf 3342661) (lf 3342661))) (node (node (lf 99516339626117) (lf 94566456573996) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356211759) (lf 1117012562409111624) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099008066820014244) (lf 1130534359494672422) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 15436144742) (lf 7305649331493499338784) (lf 15436144742) (lf 15436144742))) (node (node (lf 1318945) (lf 9150566944242804670516) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 1117009264277127252) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436039342) (lf 7231790284410349322248) (lf 131957436039342) (lf 131957436039342)) (node (lf 981890277923356696) (lf 909835988728627270) (lf 981890277923356696) (lf 981890277923356696)))) (node (node (node (lf 1089541) (lf 7822284264148849655836) (lf 1089541) (lf 1089541)) (node (lf 101166882259080) (lf 1117018059967332406) (lf 101166882259080) (lf 101166882259080)) (node (lf 16174915729) (lf 1103469878763061256) (lf 16174915729) (lf 16174915729)) (node (lf 3326217) (lf 666609712409772044) (lf 3326217) (lf 3326217))) (node (node (lf 1302663) (lf 837764095804915756) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (node (lf 137453853434058) (lf 137999715434522) (lf 137453853434058) (lf 137453853434058)) (node (lf 3277151) (lf 972858890352525332) (lf 3277151) (lf 3277151))) (node (node (lf 10134634630) (lf 8043618184630142189620) (lf 10134634630) (lf 10134634630)) (node (lf 35738356162593) (lf 1117024657037197384) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 134703731900490) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85765531074584) (lf 7305793446681575456800) (lf 85765531074584) (lf 85765531074584))) (node (node (lf 123705863938193) (lf 102259413696566) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177349128326) (lf 131956697071716) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 8191029983444245594120) (lf 811059) (lf 811059)) (node (lf 1035940071326973976) (lf 891817186803892286) (lf 1035940071326973976) (lf 1035940071326973976)))) (node (node (node (lf 11074183301) (lf 8412670146501176623132) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 8486367067296275890234) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 1130525561388253192) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 76972793479180) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 1116987273641525292) (lf 11879456909) (lf 11879456909)) (node (lf 3557064724) (lf 1026926275271098432) (lf 3557064724) (lf 3557064724)) (node (lf 1843297) (lf 1130507970812559392) (lf 1843297) (lf 1843297)) (node (lf 1026906486007955484) (lf 855785094336987158) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 85232590831888008332066826) (lf 1035926877187407924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 9150611993433217990732) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960349040712) (lf 1130525565414785092) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1008900880973791256) (lf 7969786164642314584102) (lf 1008900880973791256) (lf 1008900880973791256))) (node (node (lf 1368227) (lf 1008911876090232886) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 8855446081551400173658) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 720650714149552136) (lf 1859763) (lf 1859763)) (node (lf 1032216) (lf 909835983359918150) (lf 1032216) (lf 1032216)))) (node (node (node (lf 9740205138888510980100) (lf 1008892085552283676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 981886981804605498) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070629994644) (lf 1130514566540247052) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162407) (lf 7010438369321756573716) (lf 3162407) (lf 3162407))) (node (node (lf 12013707411) (lf 11543756844) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 1117004865827602504) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 134701181108260) (lf 15369789635) (lf 15369789635)) (node (lf 1105992) (lf 909809595080851478) (lf 1105992) (lf 1105992))) (node (node (lf 2214846487) (lf 8855392017465150701620) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 981901275455766612) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826572574827) (lf 138003608305758) (lf 69826572574827) (lf 69826572574827)) (node (lf 102258474139672) (lf 1071947978162110502) (lf 102258474139672) (lf 102258474139672))) (node (node (lf 11611185285) (lf 13690830902) (lf 11611185285) (lf 11611185285)) (node (lf 13758980293) (lf 9150612004428334268512) (lf 13758980293) (lf 13758980293)) (node (lf 2039929) (lf 8781442887394336833544) (lf 2039929) (lf 2039929)) (lf 8456585240)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755296490635292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589991) (lf 1026940568519524406) (lf 12416589991) (lf 12416589991)) (node (lf 1958095) (lf 1080990362862747750) (lf 1958095) (lf 1958095)) (node (lf 69826907979838) (lf 7969885227341442498568) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 918828892453732493) (lf 864785690750533676) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12953460909) (lf 105561572573248) (lf 12953460909) (lf 12953460909)) (node (lf 16644776148) (lf 134702523662358) (lf 16644776148) (lf 16644776148)) (node (lf 3260743) (lf 101165002719252) (lf 3260743) (lf 3260743))) (node (node (lf 810733704834072708) (lf 864790088797044788) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 96114251527134608856825886) (lf 1035953265466703944) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731273252903) (lf 1103490772168654896) (lf 57731273252903) (lf 57731273252903)) (node (lf 16643981323) (lf 7305703374689027883040) (lf 16643981323) (lf 16643981323))) (node (node (lf 53330676293661) (lf 1008905279691817012) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964839556) (lf 14630600794) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856913457) (lf 8191020976244990836744) (lf 62129856913457) (lf 62129856913457)) (node (lf 112155286896664) (lf 1071965575314260038) (lf 112155286896664) (lf 112155286896664)))) (node (node (node (lf 4630585349) (lf 864776897476165660) (lf 4630585349) (lf 4630585349)) (node (lf 102266259734690) (lf 1117019159478976566) (lf 102266259734690) (lf 102266259734690)) (node (lf 131955221430416) (lf 1130494775062216712) (lf 131955221430416) (lf 131955221430416)) (node (lf 3260685) (lf 6493920523659648335884) (lf 3260685) (lf 3260685))) (node (node (lf 1695903) (lf 7822284272944942678060) (lf 1695903) (lf 1695903)) (node (lf 3959840787) (lf 131954281152576) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701915) (lf 138001460477978) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342697) (lf 828750302432985110) (lf 3342697) (lf 3342697))) (node (node (lf 48929945346069) (lf 837768495193604148) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738289045536) (lf 954875278302806092) (lf 35738289045536) (lf 35738289045536)) (node (lf 9076870067985174806694) (lf 134706147819630) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 954848888546885656) (lf 8191246169420499304480) (lf 954848888546885656) (lf 954848888546885656))) (node (node (lf 1008894837821505680) (lf 981886979388424246) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 131956831289446) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056437) (lf 101164196773896) (lf 2056437) (lf 2056437)) (node (lf 1026937269984591896) (lf 8191327250706466537534) (lf 1026937269984591896) (lf 1026937269984591896)))) (node (node (node (lf 73735) (lf 9150539909450900865052) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 12482838586) (lf 130304007577741) (lf 130304007577741)) (node (lf 48384216547396) (lf 1130534357481406472) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293463) (lf 720652913172807692) (lf 3293463) (lf 3293463))) (node (node (lf 1187977) (lf 8486421102795223040044) (lf 1187977) (lf 1187977)) (node (lf 101716973625493) (lf 1035933474525855808) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510329888) (lf 1130514567882424352) (lf 6510329888) (lf 6510329888)) (node (lf 12080021515) (lf 101165136936982) (lf 12080021515) (lf 12080021515))) (node (node (lf 18143888236557) (lf 7822338320538517733428) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1117004866230616140) (lf 13624713411) (lf 13624713411)) (node (lf 7382851682) (lf 1103500669249847366) (lf 7382851682) (lf 7382851682)) (node (lf 98959670804504) (lf 909828290939273254) (lf 98959670804504) (lf 98959670804504))) (node (node (lf 1859747) (lf 1116998268757737526) (lf 1859747) (lf 1859747)) (node (lf 120410282221763) (lf 1026940570264436826) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 738665112659066888) (lf 2007269) (lf 2007269)) (node (lf 1117015860944044056) (lf 972888577166475338) (lf 1117015860944044056) (lf 1117015860944044056)))) (node (node (node (lf 106507) (lf 1026906484061798428) (lf 106507) (lf 106507)) (node (lf 1958063) (lf 8855464078357723643962) (lf 1958063) (lf 1958063)) (node (lf 53332287332377) (lf 1130534357749841932) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309863) (lf 855765297221812244) (lf 3309863) (lf 3309863))) (node (node (lf 945853788350218387) (lf 9150566939844758159404) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 136352328261812) (lf 1035944469373550664) (lf 136352328261812) (lf 136352328261812)) (node (lf 1876069) (lf 138001058676774) (lf 1876069) (lf 1876069)) (node (lf 954875280248963148) (lf 891800691847462938) (lf 954875280248963148) (lf 954875280248963148))) (node (node (lf 4228112411) (lf 123157382692916) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1026937270387376212) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856897103) (lf 5460866824533992112136) (lf 62129856897103) (lf 62129856897103)) (node (lf 442392) (lf 1071953475720249392) (lf 442392) (lf 442392))) (node (node (lf 15369281669) (lf 981901273039798326) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871693) (lf 123153758896224) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121139288) (lf 909828288926007304) (lf 8121139288) (lf 8121139288)) (lf 7527046286976412385308)))) (node (node (node (node (lf 1597573) (lf 10469425180) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 1117012562409111606) (lf 11879620745) (lf 11879620745)) (node (lf 14966972615) (lf 1117024657439916144) (lf 14966972615) (lf 14966972615)) (node (lf 3227907) (lf 8191264170624869285896) (lf 3227907) (lf 3227907))) (node (node (lf 385055) (lf 11543167020) (lf 385055) (lf 385055)) (node (lf 132503030833297) (lf 9150503900445091135552) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905995) (lf 1130512368188047382) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195211) (lf 7305793440084505690132) (lf 3195211) (lf 3195211))) (node (node (lf 7822230220957683957892) (lf 981883680853508148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115691405471) (lf 125352782102600) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808136231) (lf 1130525564072607792) (lf 61029808136231) (lf 61029808136231)) (node (lf 123153758814215) (lf 891813892027105312) (lf 123153758814215) (lf 123153758814215))) (node (node (lf 87046200935750735069642768) (lf 8855464075059188760628) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 125359358771296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194349) (lf 6051207670890045292552) (lf 16175194349) (lf 16175194349)) (node (lf 126450682888216) (lf 1071975470918910040) (lf 126450682888216) (lf 126450682888216)))) (node (node (node (lf 4630683653) (lf 981870486714122268) (lf 4630683653) (lf 4630683653)) (node (lf 12483674274) (lf 1117024657037197366) (lf 12483674274) (lf 12483674274)) (node (lf 1728595) (lf 1130507969201946632) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 7305577262904345001996) (lf 3244303) (lf 3244303))) (node (node (lf 1140957193) (lf 9150449846254446313516) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 981890278997311552) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195727) (lf 138002265882650) (lf 123710025195727) (lf 123710025195727)) (node (lf 3187075) (lf 7969714098252183502870) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 8486367063997741006900) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691323553) (lf 125358016593996) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642343) (lf 1130514569895690302) (lf 66528037642343) (lf 66528037642343)) (node (lf 1035913683047514136) (lf 999887085186564128) (lf 1035913683047514136) (lf 1035913683047514136))) (node (node (lf 1335331) (lf 102261695397942) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 16643981418) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 999873890375385096) (lf 2056439) (lf 2056439)) (node (lf 116556688949272) (lf 1071961172301643838) (lf 116556688949272) (lf 116556688949272)))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 9150539925943575281722) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 137998104739852) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244315) (lf 8191210129628363997196) (lf 3244315) (lf 3244315))) (node (node (lf 1204243) (lf 8265096202707324796972) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 1080969471202246720) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101321377) (lf 137999447556128) (lf 15101321377) (lf 15101321377)) (node (lf 9060286518) (lf 7969849206241004863510) (lf 9060286518) (lf 9060286518))) (node (node (lf 88521223348365) (lf 918833287144243252) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 126458065109076) (lf 14161600707) (lf 14161600707)) (node (lf 16175177933) (lf 138001997692998) (lf 16175177933) (lf 16175177933)) (node (lf 12080021528) (lf 1071957877524906022) (lf 12080021528) (lf 12080021528))) (node (node (lf 55528357404677) (lf 119852807815222) (lf 55528357404677) (lf 55528357404677)) (node (lf 119860459299010) (lf 1080983764853407834) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523817079) (lf 7453232278088559411208) (lf 8523817079) (lf 8523817079)) (lf 1080989262411497496))) (node (node (node (lf 42334217805837) (lf 8855473069064303984668) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 8855473085556978401338) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 1103478675661520916) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244337) (lf 828750302298767380) (lf 3244337) (lf 3244337))) (node (node (lf 46731190542357) (lf 9150593961442522431532) (lf 46731190542357) (lf 46731190542357)) (node (lf 34088820293658) (lf 15033172040) (lf 34088820293658) (lf 34088820293658)) (node (lf 55531914428452) (lf 1103490771497566246) (lf 55531914428452) (lf 55531914428452)) (node (lf 112157300195339) (lf 107764488110106) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 6375858207) (lf 131953475846196) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1035944469642133588) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438291535) (lf 7453115184498247565320) (lf 69826438291535) (lf 69826438291535)) (node (lf 8456159256) (lf 104465953521726) (lf 8456159256) (lf 8456159256))) (node (node (lf 1368103) (lf 116555346772022) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 8855473108646722584676) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905708437688) (lf 1071957875511640072) (lf 136905708437688) (lf 136905708437688)) (lf 9150359765465805717532))))) (node (node (node (node (node (lf 286725) (lf 8043591149838238384156) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 15301640246) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 125352782151780) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 855758702970912776) (lf 2056429) (lf 2056429))) (node (node (lf 95118293082253) (lf 1116978477951549468) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124826914795126800) (lf 9150666026733141884986) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691900407449987481624) (lf 1103490770289606676) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3350935) (lf 8191075026037589147668) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 1035922479409578028) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738356244535) (lf 16643981384) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260004) (lf 134701315325990) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 14630838362) (lf 108858631045146) (lf 14630838362) (lf 14630838362))) (node (node (lf 14966579351) (lf 8486484157588052852788) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 116556689129556) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235982) (lf 6124985639985762959368) (lf 131957436235982) (lf 131957436235982)) (node (lf 102263037575192) (lf 999906881764573252) (lf 102263037575192) (lf 102263037575192)))) (node (node (node (lf 1597587) (lf 7084387479601361141788) (lf 1597587) (lf 1597587)) (node (lf 96768164659336) (lf 123153758814262) (lf 96768164659336) (lf 96768164659336)) (node (lf 16175079631) (lf 1103464381204840456) (lf 16175079631) (lf 16175079631)) (node (lf 3227913) (lf 999873891047030792) (lf 3227913) (lf 3227913))) (node (node (lf 1302673) (lf 1116987273641377836) (lf 1302673) (lf 1302673)) (node (lf 8855301943827497320592) (lf 9150539929242110165056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154083866) (lf 137998776467478) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277145) (lf 8191246162823429537812) (lf 3277145) (lf 3277145))) (node (node (lf 10256632915856606773254) (lf 1116991671687888948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 131948912394312) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407143297191) (lf 134703329247300) (lf 131407143297191) (lf 131407143297191)) (node (lf 126452897923174) (lf 7231979448788838760480) (lf 126452897923174) (lf 126452897923174))) (node (node (lf 123705863954589) (lf 9150666023434607001652) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 15033417824) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974931) (lf 7305586267904576503816) (lf 974931) (lf 974931)) (node (lf 954875276826345496) (lf 882809987549134910) (lf 954875276826345496) (lf 954875276826345496)))) (node (node (node (lf 10000375941) (lf 8412634117704157593628) (lf 10000375941) (lf 10000375941)) (node (lf 3020193804) (lf 8043645209526441345082) (lf 3020193804) (lf 3020193804)) (node (lf 14698569923) (lf 1130514566271811592) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 8781316788803793485836) (lf 3195157) (lf 3195157))) (node (node (lf 3288604689) (lf 1035922479140896812) (lf 3288604689) (lf 3288604689)) (node (lf 3557179428) (lf 1008911876761583680) (lf 3557179428) (lf 3557179428)) (node (lf 1008928926708908190) (lf 1130494776672829472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 126452897726488) (lf 828753600967917590) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 50029725442067) (lf 12080185396) (lf 50029725442067) (lf 50029725442067)) (node (lf 869299194036617376) (lf 8486511192379956658252) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500738633) (lf 1103490773510832196) (lf 66527500738633) (lf 66527500738633)) (node (lf 837764092583575576) (lf 8191246171619522560036) (lf 837764092583575576) (lf 837764092583575576))) (node (node (lf 1351843) (lf 954868679756480566) (lf 1351843) (lf 1351843)) (node (lf 50032947060803) (lf 8412724223781565628506) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 7305631303900850290696) (lf 2056403) (lf 2056403)) (node (lf 868376) (lf 972885278631592004) (lf 868376) (lf 868376)))) (node (node (node (lf 40133852209157) (lf 9150566931048665137180) (lf 40133852209157) (lf 40133852209157)) (node (lf 7449600047) (lf 12483280954) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 1130507969470382092) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277089) (lf 675621309711040532) (lf 3277089) (lf 3277089))) (node (node (lf 3422740499) (lf 11543593004) (lf 3422740499) (lf 3422740499)) (node (lf 65425170161687) (lf 1116998269160849472) (lf 65425170161687) (lf 65425170161687)) (node (lf 6778806339) (lf 1130507971080994852) (lf 6778806339) (lf 6778806339)) (node (lf 105561572507655) (lf 8191246163922941165590) (lf 105561572507655) (lf 105561572507655))) (node (node (lf 87971467526284) (lf 8412670159695316156468) (lf 87971467526284) (lf 87971467526284)) (node (lf 1613893) (lf 8412697198885266473044) (lf 1613893) (lf 1613893)) (node (lf 1080994217999302828) (lf 1130534361910591562) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1080962874132037656) (lf 8781505954281794551846) (lf 1080962874132037656) (lf 1080962874132037656))) (node (node (lf 125905692565667) (lf 136347495497782) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167988748) (lf 1117012562812010586) (lf 5167988748) (lf 5167988748)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647)) (lf 126452293746712)))) (node (node (node (node (lf 286739) (lf 8855247889082935050268) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 16643981366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 1080990361923174502) (lf 1695947) (lf 1695947)) (node (lf 69826438225983) (lf 8191237149027105013768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 774704907479523460) (lf 8486313016404165951532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030849709) (lf 981890277923422272) (lf 132503030849709) (lf 132503030849709)) (node (lf 136354476007636) (lf 1130491477466808342) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162439) (lf 882806691967041556) (lf 3162439) (lf 3162439))) (node (node (lf 117108525670533) (lf 9150666019036560490540) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956087) (lf 1026943867054456904) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 134702523875376) (lf 1892455) (lf 1892455)) (node (lf 15435874315) (lf 738678306798600224) (lf 15435874315) (lf 15435874315))) (node (node (lf 35736342749209) (lf 981883683269722164) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026932878448541828) (lf 123159932829786) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080995317645164718) (lf 7305577260705321746440) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1026926274868150296) (lf 972886383511928902) (lf 1026926274868150296) (lf 1026926274868150296)))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 12550791341) (lf 125352782102582) (lf 12550791341) (lf 12550791341)) (node (lf 16175079569) (lf 1130491476527284232) (lf 16175079569) (lf 16175079569)) (node (lf 3178765) (lf 5903624713299868942348) (lf 3178765) (lf 3178765))) (node (node (lf 1433735) (lf 9150422824656682041388) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 125357211287616) (lf 3557187603) (lf 3557187603)) (node (lf 137453652033738) (lf 137999849668634) (lf 137453652033738) (lf 137453652033738)) (node (lf 3318163) (lf 999880488116797460) (lf 3318163) (lf 3318163))) (node (node (lf 10604437638) (lf 8412553066105004310580) (lf 10604437638) (lf 10604437638)) (node (lf 35738289045536) (lf 131949851967560) (lf 35738289045536) (lf 35738289045536)) (node (lf 1071983720075411622) (lf 134704671424600) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 864776894657298456) (lf 8191237162221244547104) (lf 864776894657298456) (lf 864776894657298456))) (node (node (lf 123708011454621) (lf 918836583665713206) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964805) (lf 136354743648356) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 675614717875765256) (lf 679987) (lf 679987)) (node (lf 1117004865827602456) (lf 8781541996272953114686) (lf 1117004865827602456) (lf 1117004865827602456)))) (node (node (node (lf 13221666949) (lf 8486457122796149047324) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 864793390150582330) (lf 15906218149) (lf 15906218149)) (node (lf 48933972369429) (lf 134699302060040) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211543) (lf 7010483400919983849484) (lf 3211543) (lf 3211543))) (node (node (lf 1187981) (lf 94566456295468) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 8855464081656258527296) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690018337) (lf 1103489671583268896) (lf 53332690018337) (lf 53332690018337)) (node (lf 94565113888779) (lf 882806692101259286) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 85232590957989897410068490) (lf 98963160629300) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1026932873683042380) (lf 5033730115) (lf 5033730115)) (node (lf 13282196226605860028488) (lf 134703328591940) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1035922479140667416) (lf 855785095410728998) (lf 1035922479140667416) (lf 1035922479140667416))) (node (node (lf 12013854883) (lf 1026926274868150326) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1026940568922259546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 7231862342004387381256) (lf 1728691) (lf 1728691)) (node (lf 1117012562409111576) (lf 972886378143219782) (lf 1117012562409111576) (lf 1117012562409111576)))) (node (node (node (lf 9740205143286557491204) (lf 9150593952646429409308) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468655) (lf 9150593969139103825978) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 1103500665357533196) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 7305586274501646270484) (lf 3211559) (lf 3211559))) (node (node (lf 14161191059) (lf 8265123224305089069100) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 112158642372680) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (node (lf 125353386082376) (lf 972859989864153110) (lf 125353386082376) (lf 125353386082376))) (node (node (lf 4228128799) (lf 9150539922645040398388) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 8412724220483030745172) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856929871) (lf 1130534363252768862) (lf 62129856929871) (lf 62129856929871)) (node (lf 105557411676184) (lf 7969849220534656024624) (lf 105557411676184) (lf 105557411676184))) (node (node (lf 15369347237) (lf 1117004865827602486) (lf 15369347237) (lf 15369347237)) (node (lf 15906480331) (lf 8855473106447699329120) (lf 15906480331) (lf 15906480331)) (node (lf 66528440295513) (lf 855785093397463048) (lf 66528440295513) (lf 66528440295513)) (lf 1117024657037197336)))) (node (node (node (node (lf 1106053) (lf 864776894657511452) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 1035947767908483126) (lf 11879637129) (lf 11879637129)) (node (lf 13893198023) (lf 1117019159881777254) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 8191246156226359771144) (lf 3162371) (lf 3162371))) (node (node (lf 918828892453707908) (lf 94562832269356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686289) (lf 112163071557696) (lf 11879686289) (lf 11879686289)) (node (lf 16644833497) (lf 1130507970141470742) (lf 16644833497) (lf 16644833497)) (node (lf 3293511) (lf 7305766418486741418004) (lf 3293511) (lf 3293511))) (node (node (lf 954848892909928580) (lf 918833285130797108) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 125351439925320) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808365607) (lf 1130512369932877872) (lf 61029808365607) (lf 61029808365607)) (node (lf 1035947770123173978) (lf 7969786161343779700768) (lf 1035947770123173978) (lf 1035947770123173978))) (node (node (lf 35736342700049) (lf 9150593965840568942644) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630279) (lf 131956025983066) (lf 1630279) (lf 1630279)) (node (lf 7584202856) (lf 666607518621007880) (lf 7584202856) (lf 7584202856)) (node (lf 116553870278680) (lf 972888582535184458) (lf 116553870278680) (lf 116553870278680)))) (node (node (node (lf 1409392645) (lf 9150449837458353291292) (lf 1409392645) (lf 1409392645)) (node (lf 11678351522) (lf 126452293746742) (lf 11678351522) (lf 11678351522)) (node (lf 1080987069697327248) (lf 1130500272620437512) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3293453) (lf 828743704692031500) (lf 3293453) (lf 3293453))) (node (node (lf 1695919) (lf 105564659515436) (lf 1695919) (lf 1695919)) (node (lf 12550840499) (lf 136352327729216) (lf 12550840499) (lf 12550840499)) (node (lf 12913153249393756454942) (lf 138001863180314) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3285391) (lf 7010483406417541988374) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768329) (lf 864790089333997620) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362469408) (lf 9150539935839179931724) (lf 4362469408) (lf 4362469408)) (node (lf 62129454243941) (lf 138004682702958) (lf 62129454243941) (lf 62129454243941)) (node (lf 10469212184) (lf 891800694129475616) (lf 10469212184) (lf 10469212184))) (node (node (lf 1008911880453079196) (lf 1008908577555300406) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964745) (lf 136354877866086) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007267) (lf 891787497707880456) (lf 2007267) (lf 2007267)) (node (lf 1035944469373550616) (lf 972881980096708670) (lf 1035944469373550616) (lf 1035944469373550616)))) (node (node (node (lf 188423) (lf 954848891365916700) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 102263037689914) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216547348) (lf 1103463281961631756) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326231) (lf 828753600296828940) (lf 3326231) (lf 3326231))) (node (node (lf 11879587985) (lf 9150503889449974857772) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319140) (lf 8855473088855513284672) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510280736) (lf 1130522264463933472) (lf 6510280736) (lf 6510280736)) (node (lf 1026919680147488820) (lf 1071957876451164182) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 15944730714125) (lf 112162266251316) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 119860995244116) (lf 14161584323) (lf 14161584323)) (node (lf 7382851658) (lf 1130522267014070342) (lf 7382851658) (lf 7382851658)) (node (lf 98960878764056) (lf 972878685722574886) (lf 98960878764056) (lf 98960878764056))) (node (node (lf 1351717) (lf 105561572507702) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 1035947768177016922) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007253) (lf 828753600028393480) (lf 2007253) (lf 2007253)) (node (lf 123153758814232) (lf 999910174930747466) (lf 123153758814232) (lf 123153758814232)))) (node (node (node (lf 221195) (lf 8855464061865049227292) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 9150611983537613340730) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 137998641610772) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326247) (lf 891794094777647124) (lf 3326247) (lf 3326247))) (node (node (lf 1220629) (lf 981879285223211052) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 116555346772040) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (node (lf 13691314252) (lf 999887084514967578) (lf 13691314252) (lf 13691314252))) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 8855464092651374805076) (lf 55531042021381) (lf 55531042021381)) (node (lf 69826438324327) (lf 630578716367486984) (lf 69826438324327) (lf 69826438324327)) (node (lf 126450682740760) (lf 891817192172601406) (lf 126450682740760) (lf 126450682740760))) (node (node (lf 99517413499013) (lf 1008922871206674486) (lf 99517413499013) (lf 99517413499013)) (node (lf 15906480325) (lf 1080987064327864416) (lf 15906480325) (lf 15906480325)) (node (lf 8121024600) (lf 972878683709308936) (lf 8121024600) (lf 8121024600)) (lf 7822194192156302082076)))) (node (node (node (node (lf 1204359) (lf 1026906483658768412) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 119855223881782) (lf 12416491657) (lf 12416491657)) (node (lf 16040714439) (lf 1103458883646619656) (lf 16040714439) (lf 16040714439)) (node (lf 3252619) (lf 909801898499457032) (lf 3252619) (lf 3252619))) (node (node (lf 647199) (lf 981879282806997036) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 116561118134336) (lf 12953460881) (lf 12953460881)) (node (lf 52232909905947) (lf 1130514567211335702) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293515) (lf 8191237155624174780436) (lf 3293515) (lf 3293515))) (node (node (lf 954862087519248516) (lf 1008905279020384308) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 864796144299262110) (lf 126450951569480) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65427854647335) (lf 134701986414640) (lf 65427854647335) (lf 65427854647335)) (node (lf 125351439925259) (lf 972878685319921696) (lf 125351439925259) (lf 125351439925259))) (node (node (lf 87046201075363972919820304) (lf 1026919679543509044) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027736542807803314182) (lf 126458870415456) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175194289) (lf 6493929528659879837704) (lf 16175194289) (lf 16175194289)) (node (lf 7114129432) (lf 130854232637544) (lf 7114129432) (lf 7114129432)))) (node (node (node (lf 9463472261) (lf 85769021095964) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 136347898544182) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1103489669972656136) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 7453151215494289850380) (lf 3260687) (lf 3260687))) (node (node (lf 2214731789) (lf 864785694911365164) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 8855419045659984740416) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195679) (lf 138003205521434) (lf 123710025195679) (lf 123710025195679)) (node (lf 3219847) (lf 720658410730946582) (lf 3219847) (lf 3219847))) (node (node (lf 48930482233365) (lf 9150449850652492824628) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288670369) (lf 126457528238156) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243913) (lf 1130522266477199422) (lf 62129454243913) (lf 62129454243913)) (node (lf 1080949679992307736) (lf 1071944679627227168) (lf 1080949679992307736) (lf 1080949679992307736))) (node (node (lf 2617548835) (lf 1080966172666970166) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 1032298) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 74773770223624) (lf 2023651) (lf 2023651)) (node (lf 14630469656) (lf 7453376426261984362564) (lf 14630469656) (lf 14630469656)))) (node (node (node (lf 1237127) (lf 10469851164) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 954865384040333370) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 1130491476795719692) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326235) (lf 7305793435686459179020) (lf 3326235) (lf 3326235))) (node (node (lf 1543675923) (lf 954857686116761644) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 1116998268758081600) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272225) (lf 1130534359092019232) (lf 15101272225) (lf 15101272225)) (node (lf 9060565046) (lf 7305793441184017317910) (lf 9060565046) (lf 9060565046))) (node (node (lf 87971467526284) (lf 9150503893848021368884) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235342531) (lf 14227947604) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 1103512763877933126) (lf 16175177901) (lf 16175177901)) (node (lf 981883680853491736) (lf 7231979452087373643814) (lf 981883680853491736) (lf 981883680853491736))) (node (node (lf 10773132750418740527108) (lf 125351037042742) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516738) (lf 1117012562409242714) (lf 119860593516738) (lf 119860593516738)) (node (lf 8121147495) (lf 8191102041038283653128) (lf 8121147495) (lf 8121147495)) (lf 1117018059967332376))) (node (node (node (lf 80999653353768227677749252) (lf 1035913684658733084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 1035930177333149754) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287234073) (lf 134702523645972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260721) (lf 7010483405318030360596) (lf 3260721) (lf 3260721))) (node (node (lf 46732801155093) (lf 8486529189186280128556) (lf 46732801155093) (lf 46732801155093)) (node (lf 4161232922) (lf 15301640264) (lf 4161232922) (lf 4161232922)) (node (lf 57181383196708) (lf 1130512369261789222) (lf 57181383196708) (lf 57181383196708)) (node (lf 1080976068271767563) (lf 108863999754266) (lf 1080976068271767563) (lf 1080976068271767563))) (node (node (lf 10805829783) (lf 136351522422836) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 8855473099850629562452) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438291503) (lf 630578721601978376) (lf 69826438291503) (lf 69826438291503)) (node (lf 864793387331960856) (lf 1071961177267748926) (lf 864793387331960856) (lf 864793387331960856))) (node (node (lf 56628540137507) (lf 1117009263874179126) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062962225558880396) (lf 9150621013826612281444) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521802424) (lf 7231979435594699227144) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 810733698457960476))))) (node (node (node (node (node (lf 548869) (lf 8412526031313100505116) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 15435874358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 9150666049822886068324) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 8781505937789120135176) (lf 2007277) (lf 2007277))) (node (node (lf 112710479126669) (lf 7822230229749414133804) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494649641645491191824) (lf 1116994970625966138) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12691900403601361141784) (lf 134700107366420) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195205) (lf 720657311219318804) (lf 3195205) (lf 3195205))) (node (node (lf 117108525670547) (lf 1080958476085968940) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244527) (lf 1032264) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099004218327990436) (lf 137999850209318) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 15033491552) (lf 118754235842586) (lf 15033491552) (lf 15033491552))) (node (node (lf 14966841503) (lf 981883681927544884) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 9150666041026793046100) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235950) (lf 828743704423596040) (lf 131957436235950) (lf 131957436235950)) (node (lf 954868679756480536) (lf 107764488405060) (lf 954868679756480536) (lf 954868679756480536)))) (node (node (node (lf 1597603) (lf 9150422815860589019164) (lf 1597603) (lf 1597603)) (node (lf 101166211170440) (lf 1035953265466703926) (lf 101166211170440) (lf 101166211170440)) (node (lf 16175079629) (lf 1130485978969063432) (lf 16175079629) (lf 16175079629)) (node (lf 3260681) (lf 1071931485487693832) (lf 3260681) (lf 3260681))) (node (node (lf 1433745) (lf 94566456148012) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 954868682575216704) (lf 1466419) (lf 1466419)) (node (lf 50033282596890) (lf 1130534358420930582) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162463) (lf 891794097059708948) (lf 3162463) (lf 3162463))) (node (node (lf 86871553228934) (lf 98964502659124) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015844126878) (lf 136347495776328) (lf 105015844126878) (lf 105015844126878)) (node (lf 135805189808295) (lf 138001864130628) (lf 135805189808295) (lf 135805189808295)) (node (lf 9060728938) (lf 7969849211738563002400) (lf 9060728938) (lf 9060728938))) (node (node (lf 123708011454623) (lf 1116991672091082804) (lf 123708011454623) (lf 123708011454623)) (node (lf 126457193447558) (lf 126459138850916) (lf 126457193447558) (lf 126457193447558)) (node (lf 974899) (lf 7453160220494521352200) (lf 974899) (lf 974899)) (node (lf 13690830872) (lf 7969885257028256448574) (lf 13690830872) (lf 13690830872)))) (node (node (node (lf 11074117765) (lf 9150503880653881835548) (lf 11074117765) (lf 11074117765)) (node (lf 11879686309) (lf 8265006138411358617658) (lf 11879686309) (lf 11879686309)) (node (lf 14698569875) (lf 1103500665089097736) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 855760899175301132) (lf 3227925) (lf 3227925))) (node (node (lf 9731940489) (lf 94565114118188) (lf 9731940489) (lf 9731940489)) (node (lf 3557179412) (lf 9150593972437638709312) (lf 3557179412) (lf 3557179412)) (node (lf 123160269275294) (lf 1130500274231050272) (lf 123160269275294) (lf 123160269275294)) (node (lf 131950455947288) (lf 7305658333195195957270) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 50031738724379) (lf 1008905279020531764) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115221553312) (lf 9150593979034708475980) (lf 106115221553312) (lf 106115221553312)) (node (lf 66528037642313) (lf 1130512371275055172) (lf 66528037642313) (lf 66528037642313)) (node (lf 11543085080) (lf 1071946878650482724) (lf 11543085080) (lf 11543085080))) (node (node (lf 12013838499) (lf 12885426230) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8486511200076538052698) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 7969714090555602108424) (lf 2056371) (lf 2056371)) (node (lf 16107044888) (lf 999906876395864132) (lf 16107044888) (lf 16107044888)))) (node (node (node (lf 9739988966106397196292) (lf 8412724189696705167388) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450159) (lf 8486484160886587736122) (lf 1450159) (lf 1450159)) (node (lf 9002984002601856041108) (lf 1103490769752735756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178789) (lf 5903633724897170210836) (lf 3178789) (lf 3178789))) (node (node (lf 5570224147) (lf 131952938975276) (lf 5570224147) (lf 5570224147)) (node (lf 531458844581576742) (lf 1026932871938015304) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 7181492323) (lf 1103489671851704356) (lf 7181492323) (lf 7181492323)) (node (lf 112159246352456) (lf 891795196571336726) (lf 112159246352456) (lf 112159246352456))) (node (node (lf 1302559) (lf 8486457135990288580660) (lf 1302559) (lf 1302559)) (node (lf 42336097181763) (lf 981901274113589332) (lf 42336097181763) (lf 42336097181763)) (node (lf 1957999) (lf 134704670769240) (lf 1957999) (lf 1957999)) (node (lf 1116991671687872536) (lf 891803992664358950) (lf 1116991671687872536) (lf 1116991671687872536))) (node (node (lf 125906229436579) (lf 8456306742) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336164282380) (lf 8486529217773582450784) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130791) (lf 7969786148149640167432) (lf 16712130791) (lf 16712130791)) (lf 131948912394264)))) (node (node (node (node (lf 548883) (lf 9150395794262824747036) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 1032246) (lf 11879637157) (lf 11879637157)) (node (lf 1695943) (lf 1117019159479009382) (lf 1695943) (lf 1695943)) (node (lf 69826908110942) (lf 882780300735184904) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 918820095555379332) (lf 810742498040643628) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686383) (lf 105560230395968) (lf 16174686383) (lf 16174686383)) (node (lf 15034163412) (lf 1130494776001740822) (lf 15034163412) (lf 15034163412)) (node (lf 3211591) (lf 891813891221798932) (lf 3211591) (lf 3211591))) (node (node (lf 117110136348821) (lf 1116987274044571692) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576148527) (lf 123152416637000) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029942616135) (lf 1130507971886301232) (lf 61029942616135) (lf 61029942616135)) (node (lf 16107233392) (lf 828753601639006240) (lf 16107233392) (lf 16107233392))) (node (node (lf 35736342732825) (lf 8412724202890844700724) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276495052932) (lf 125358956118106) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407076245678) (lf 7453151213295266594824) (lf 131407076245678) (lf 131407076245678)) (node (lf 1116998268757737496) (lf 999907981276201030) (lf 1116998268757737496) (lf 1116998268757737496)))) (node (node (node (lf 1409359877) (lf 8043645193033766928412) (lf 1409359877) (lf 1409359877)) (node (lf 12550774947) (lf 126450951569462) (lf 12550774947) (lf 12550774947)) (node (lf 131956429406412) (lf 1130493675550572552) (lf 131956429406412) (lf 131956429406412)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149))) (node (node (lf 1695879) (lf 837764097147093036) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 126456722931776) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 138000520839194) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3342687) (lf 972859988789903382) (lf 3342687) (lf 3342687))) (node (node (lf 18143619768341) (lf 837768493851426868) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362584112) (lf 136347898544200) (lf 4362584112) (lf 4362584112)) (node (lf 1108012517094375590) (lf 138003608961118) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 85766739034136) (lf 882793494874718240) (lf 85766739034136) (lf 85766739034136))) (node (node (lf 123708011454609) (lf 954865381221548086) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 15301853284) (lf 57729259987013) (lf 57729259987013)) (node (lf 64877763379250) (lf 720650709317664776) (lf 64877763379250) (lf 64877763379250)) (node (lf 14227767320) (lf 7969903271426765963326) (lf 14227767320) (lf 14227767320)))) (node (node (node (lf 13221798021) (lf 954848890023739420) (lf 13221798021) (lf 13221798021)) (node (lf 15906218125) (lf 9150449853951027707962) (lf 15906218125) (lf 15906218125)) (node (lf 46734814781461) (lf 137997836943368) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227927) (lf 7305631306099873546252) (lf 3227927) (lf 3227927))) (node (node (lf 10805715081) (lf 112161729380396) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740181) (lf 9150611986836148224064) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510329944) (lf 1103490771094913056) (lf 6510329944) (lf 6510329944)) (node (lf 1116987274648551468) (lf 891813891356016662) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 1286173) (lf 1080962874132201524) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 8855473095452583051340) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801099) (lf 1130534361507938372) (lf 61030076801099) (lf 61030076801099)) (node (lf 1116987273641295896) (lf 882806693175001126) (lf 1116987273641295896) (lf 1116987273641295896))) (node (node (lf 15235080355) (lf 1035933474257109046) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 8855464095949909688410) (lf 113813212455107) (lf 113813212455107)) (node (lf 9224480056518695862450) (lf 7305649318299359805448) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119855223881752) (lf 999907975907491910) (lf 119855223881752) (lf 119855223881752)))) (node (node (node (lf 9740205143287027277830) (lf 1008892086894460956) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1433767) (lf 1008908579568877626) (lf 1433767) (lf 1433767)) (node (lf 53332287332425) (lf 1130525561656688652) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227943) (lf 7969669061156398088212) (lf 3227943) (lf 3227943))) (node (node (lf 12013723795) (lf 981879283881033772) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 14227767368) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (node (lf 126452897726536) (lf 1071939182069088278) (lf 126452897726536) (lf 126452897726536))) (node (node (lf 6375612447) (lf 954862085505450036) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1008922871877861460) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856929839) (lf 134706147213416) (lf 62129856929839) (lf 62129856929839)) (node (lf 112155286749208) (lf 891809490222497840) (lf 112155286749208) (lf 112155286749208))) (node (node (lf 12148056197) (lf 112158642372662) (lf 12148056197) (lf 12148056197)) (node (lf 13758980237) (lf 1035951068054077536) (lf 13758980237) (lf 13758980237)) (node (lf 66528373178456) (lf 882806691161735176) (lf 66528373178456) (lf 66528373178456)) (lf 131949851967512)))) (node (node (node (node (lf 1204357) (lf 85766739247132) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 119853881704502) (lf 12416508041) (lf 12416508041)) (node (lf 14966972619) (lf 1117024657037197418) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 891787499989942280) (lf 3187075) (lf 3187075))) (node (node (lf 385041) (lf 918828887084285996) (lf 385041) (lf 385041)) (node (lf 16174686381) (lf 8043699256020504772672) (lf 16174686381) (lf 16174686381)) (node (lf 136354476007636) (lf 1103489670912180246) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342663) (lf 7969849205141493235732) (lf 3342663) (lf 3342663))) (node (node (lf 954862087519248530) (lf 954862082686631988) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 96114251522628260181950494) (lf 1080989262411497544) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 56631493189671) (lf 1130514568956166192) (lf 56631493189671) (lf 56631493189671)) (node (lf 119855828156506) (lf 855785095008075808) (lf 119855828156506) (lf 119855828156506))) (node (node (lf 53330676293657) (lf 8486529193584326639668) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 136354072559706) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129789796400) (lf 675614712641273864) (lf 62129789796400) (lf 62129789796400)) (node (lf 589848) (lf 999917876880851032) (lf 589848) (lf 589848)))) (node (node (node (lf 2483134469) (lf 864776898818342940) (lf 2483134469) (lf 2483134469)) (node (lf 12483674284) (lf 136347495776310) (lf 12483674284) (lf 12483674284)) (node (lf 131956429406352) (lf 134702523547656) (lf 131956429406352) (lf 131956429406352)) (node (lf 3162383) (lf 7010429357724455305228) (lf 3162383) (lf 3162383))) (node (node (lf 927837191354318982) (lf 8043645201829859950636) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12148170915) (lf 12885934144) (lf 12148170915) (lf 12148170915)) (node (lf 105785658228184424664121374) (lf 134703462531098) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309935) (lf 7231844335302459260950) (lf 3309935) (lf 3309935))) (node (node (lf 48930482233367) (lf 105565196386356) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691389105) (lf 119860458373196) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 1130511271360757822) (lf 66527500755045) (lf 66527500755045)) (node (lf 981870486713761816) (lf 909815092638990368) (lf 981870486713761816) (lf 981870486713761816))) (node (node (lf 1008911880453079184) (lf 1026922976333217846) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259986953) (lf 15436071014) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 909801896485797896) (lf 2007251) (lf 2007251)) (node (lf 1080980466318344216) (lf 8781623061066245931070) (lf 1080980466318344216) (lf 1080980466318344216)))) (node (node (node (lf 319495) (lf 119857237147676) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 9150503897146556252218) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 46734747664404) (lf 1130484879725854732) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162395) (lf 891813890684928012) (lf 3162395) (lf 3162395))) (node (node (lf 1319057) (lf 918828890439909420) (lf 1319057) (lf 1319057)) (node (lf 1098979476296319124) (lf 9150620994035402981440) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101321433) (lf 1130525562998865952) (lf 15101321433) (lf 15101321433)) (node (lf 98965107064884) (lf 7231979443291280621590) (lf 98965107064884) (lf 98965107064884))) (node (node (lf 18143888187405) (lf 8412634130898297126964) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 123159530176596) (lf 15235326147) (lf 15235326147)) (node (lf 7181451338) (lf 1130525565549002822) (lf 7181451338) (lf 7181451338)) (node (lf 918833285130780696) (lf 999900283486847014) (lf 918833285130780696) (lf 918833285130780696))) (node (node (lf 29140078338083) (lf 112155286896694) (lf 29140078338083) (lf 29140078338083)) (node (lf 113263389532354) (lf 8855473103149164445786) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007221) (lf 7231871349203642138632) (lf 2007221) (lf 2007221)) (node (lf 1035953265466703896) (lf 999917871512141912) (lf 1035953265466703896) (lf 1035953265466703896)))) (node (node (node (lf 614411) (lf 9150611967044938924060) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1026922978078392378) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 1103472078591655956) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178801) (lf 972858889278275604) (lf 3178801) (lf 3178801))) (node (node (lf 29139004465171) (lf 8486511174787770613804) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576115739) (lf 1117009263874179144) (lf 34638576115739) (lf 34638576115739)) (node (lf 57181383442500) (lf 1103489671985922086) (lf 57181383442500) (lf 57181383442500)) (node (lf 1026932874287022156) (lf 87967909806106) (lf 1026932874287022156) (lf 1026932874287022156))) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 9150611997831264501844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076833871) (lf 5903588682303826657288) (lf 61030076833871) (lf 61030076833871)) (node (lf 131948911968280) (lf 909831590682116158) (lf 131948911968280) (lf 131948911968280))) (node (node (lf 125906229436549) (lf 1026937269984591926) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758931085) (lf 1117015861346893920) (lf 13758931085) (lf 13758931085)) (node (lf 136905775325369) (lf 999900281473581064) (lf 136905775325369) (lf 136905775325369)) (lf 8412490002516081475612)))) (node (node (node (node (lf 1335431) (lf 1035913683047727132) (lf 1335431) (lf 1335431)) (node (lf 12416589961) (lf 1035951066443415606) (lf 12416589961) (lf 12416589961)) (node (lf 16040845519) (lf 1130480481410842632) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 647215) (lf 1008900880973873196) (lf 647215) (lf 647215)) (node (lf 16174817457) (lf 8043735284817523802176) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 1130522263792844822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342667) (lf 882786897804951572) (lf 3342667) (lf 3342667))) (node (node (lf 1237015) (lf 1035926877187260468) (lf 1237015) (lf 1237015)) (node (lf 105565935583406) (lf 1080990361923141704) (lf 105565935583406) (lf 105565935583406)) (node (lf 131407143526567) (lf 138000521297968) (lf 131407143526567) (lf 131407143526567)) (node (lf 1080989262411497483) (lf 999900283084193824) (lf 1080989262411497483) (lf 1080989262411497483))) (node (node (lf 87046201075363972919787536) (lf 8855473082258443518004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736546106405347334) (lf 15033253984) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175177905) (lf 828744803935240200) (lf 16175177905) (lf 16175177905)) (node (lf 131948912115736) (lf 7305793463174249873470) (lf 131948912115736) (lf 131948912115736)))) (node (node (node (lf 10000343173) (lf 1116978477548503068) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 864793387868880954) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1130511267736879112) (lf 14698586323) (lf 14698586323)) (node (lf 3293455) (lf 7969660049559096819724) (lf 3293455) (lf 3293455))) (node (node (lf 3288473613) (lf 11543314476) (lf 3288473613) (lf 3288473613)) (node (lf 837768498751226002) (lf 9150566950839874437184) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123160269373646) (lf 138003608223770) (lf 123160269373646) (lf 123160269373646)) (node (lf 85770966892568) (lf 7231862349700968775702) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 48929945329673) (lf 864790092957876276) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115624272048) (lf 13691076684) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755017) (lf 1130525565012131902) (lf 66527500755017) (lf 66527500755017)) (node (lf 1116978477548142616) (lf 828753601907441700) (lf 1116978477548142616) (lf 1116978477548142616))) (node (node (lf 3422871587) (lf 1116994970222805046) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745161) (lf 136355548954736) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023635) (lf 828750301493461000) (lf 2023635) (lf 2023635)) (node (lf 15033171992) (lf 7969885260326791331908) (lf 15033171992) (lf 15033171992)))) (node (node (node (lf 1368199) (lf 136349911810076) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 7969885229540465754124) (lf 3178785) (lf 3178785))) (node (node (lf 1812111379) (lf 9150539918246993887276) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 105561572851776) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709958062240) (lf 1130494776941264932) (lf 123709958062240) (lf 123709958062240)) (node (lf 136347495350279) (lf 8191237156723686408214) (lf 136347495350279) (lf 136347495350279))) (node (node (lf 10738704532) (lf 116560312827956) (lf 10738704532) (lf 10738704532)) (node (lf 14161633475) (lf 131955623329876) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 1130534361642156102) (lf 15906676941) (lf 15906676941)) (node (lf 1008905279020367896) (lf 7305766428382346068006) (lf 1008905279020367896) (lf 1008905279020367896))) (node (node (lf 10773348923200854310916) (lf 126450682888246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 119855224012890) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 747672311913824264) (lf 8121147447) (lf 8121147447)) (lf 125352782102552))) (node (node (node (lf 81000833945388945089052676) (lf 1080949679992946716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 1080966172667363386) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769369) (lf 138001058529300) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309873) (lf 7231844334202947633172) (lf 3309873) (lf 3309873))) (node (node (lf 46732801187861) (lf 1026915280154820652) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959832602) (lf 15435874376) (lf 3959832602) (lf 3959832602)) (node (lf 125909316706469) (lf 1130514568285077542) (lf 125909316706469) (lf 125909316706469)) (node (lf 112158642372619) (lf 972881979022753818) (lf 112158642372619) (lf 112158642372619))) (node (node (lf 12819112095) (lf 12080627764) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 1035944470984310868) (lf 125908377182403) (lf 125908377182403)) (node (lf 110621361578709332299202606) (lf 5534689829625983565832) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 12482723864) (lf 891820490707484740) (lf 12482723864) (lf 12482723864))) (node (node (lf 10846928735012479320070) (lf 116556688949302) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695823) (lf 1035953267077333092) (lf 1695823) (lf 1695823)) (node (lf 136905573990584) (lf 7305766411889671651336) (lf 136905573990584) (lf 136905573990584)) (lf 7084360458003596869660))))))
set_option maxRecDepth 524288 in
private def p28895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4417d50a181924282322c6450d7a188a88dc43d0b5d3ffe7ff8c28a233170c2dd91178a5e163a88ac413016d444e85a8346a1f3101c20190f8a2230294828510f80ba060c093510d84f621ea885c2ab05894426300901f18d2326c016813500cd441e30083d918d20f7c882c02d00fd440e35c866ea203198c87fc6b90c4943f60a88198a1f71804622901f188543be02b90eea1f333fc80f8cfca14f015405090a7024943de0718caca1eb08f482d50c781ae347e26e81b699b7030c05f90a3183d21ee43d90c90c06180466d90c71939336e43d8d1f213a34d4301860119b6431e13890c6a1db02cc19350c7864e02cc84cd0c707b9336e3018cff04e208dc875823d19a603140b58cbb064e01d40c3909908163582634c601203e0f641f78c68981b03140618c2c969f2b4c56a857115bd21ee82d9091047a43d48768d35080a01dc68f909d0c0a18042e185bb04e243ac87b9099018a32a42d0852b19b6164c2888bd710f630341e3808b169d43de0b58171195143d68768d35080a01dc8648d1f0c0609c411b90eb047a32340628c8b02d24262879c5930a223032878c03f200943be0178066a1db34d484e8d1f2192323c02a840500ee097c3018271046e08f4656817121d6331406290570b26341a875c6032169354667f851b1aa118be35e862ea0af415c14250e999fa439e2878d069ab7146c2888d5aa1cb18046568cbb0a36407c65c50e3808e0232870c03d00e14296852866ea1bf06b41a350dd883642da86dc56b17b1436631b86bb0c591fe63fc880903b221c286bc60314fa15ac53c487b8c0618045eb8a7b028e21ea860c03d007e058a851c40d2181187e20284091aa1185e33586730c2e187c31086952145435631d80a08c3b028431b863b0c2e187431086912147428c03550d381420e6c31d90d18d721a42867c18320c9433633986ad0d29432e02b805919f943260c190c580ba04b2860c60120cd42a60ad81b09a3f412c8608d352172427467782630b8616ec05880b302fe331c0608c35215208742958d1f0a224312854c6032151431602b860319c206f410086730c3e1a5486290c7804e08ea862c60107ba3fdc68b8d1521870d3c1d050c19a6a42e484e8cef04c6015c301904b0162059c6578075014218ec30e866f1a3e144485fc201217b06ec11d504b8c06412a85dc5111a3d42e630084050812345c80f8d14a16f180426450b582fe0c9a859d01f1aad42c6848905aa15f32e480f8cbaa15b019c0018120850f0a1c050467980fa0a0c31786bd0cf142ae20680b6a1530d1c18f4ae38d72193a56acae315b615d456a50a78c9e429635c863a850f18fc143867f8c3e19fa851c007073542860ad9050a13f1aec325509d84ea420283ec05520f9426e03390538142414c31050818c06420269ac6031a6a09d4840c1cb047541a630190809a6b180c69a8167209709c41934d359a6a34843019069063d34d6685905b047a09c46618075209642640628cdd20fe34d2825c60304e208ec00f904b07fe413c05b81871ad9426612d80570c064164194831ea0df41bc335509782e2048284ac6bb0cd5424e35e8658a1231814301825704e24232847c257211b071411d508b882e1322346c6bb0d1942260a580a10cb21af431c508782fe180c135833b0645421632f819aa1070c9c1358346a1030cdc18f507f8c0605fc19c8322a0fb038c83dc0a10c7641e630e864f024541de0748126a0eb194435a8670a0e7048403390718c9641be35d8620a0db1984835c6bd0c8941a619b8d34a0b7180c82d506787de0f62832c603064d418e30f8672a0c3138c2a8505f8ce6028430f863ea0bb180c18f505b84e208da82cc28320af028482ac67720a71aec31b5051808a0232827c601080e100c6af901f1ac9413630180ab015a0c9a825c603014a029c193504988c20462823c5e10c2141160f8901ca087106c2644ee98bb617c2190c5c30b7614aa18fc32101620c7a0e7c60304f2163c0598322839b07340e785ce9d8f3ba476385111dcd17ee2e882f10bf541062ed8612a07f02d4263503d8ba217ea0e3c1c7005140ee2f18612a073065c198503783260cc22fcc5d10bf10a8e3018301057608d2148c2a3052202da81ac08703560582819c1d3206309cc11a502f8352021c0b0502d8b8616d4304502b84de08d221cc5bd0b6a122c2fc442f885e02a421c50298bc60c341735027802e00941c550258602408e0e2902184e208d2800c3592001407e20a835907b940762eb82eb05a9406e0748112a03319ac35d8676a02f02a405981b2874701841d150158d26404e35a8650a0230ad416a41c9815e00a20e3c1c70392173a807c061082a0e8a806c2d30225402e03085f90bce0eaa804c41f016d401e0c084c0a00b033c353c05b00e106e635d86a6836b06e405281b48bff17442ff5003882210da541c6031505400620a83d49fff311424f8c4a9ffb175c0f8850a9fe70d4c7f944c3881e01841a883a4897f130c05984be9ff7103c21b4ff98302136c20884c49fef016c20783a49feb016c06980709fe70fac20683d49fe3103c1d14fef8bbe11fc2f94fed878e128a7f5c273046d3fa62b186089fcf177c2f94fe58882110c0144fe38be6169c162456d8ada15bc0504fe184fe16627efc2af060a0be27eec1cb04de08327edc27f0481) (ReplayFast.packedGroup 6 0x9848394615861e0c1c09a80c1016232b467a80e319c22b6c83c8c5e861f062c08f8189060e04d406080b10c2a32b467a8ce118be0c3c83cc14f02a231e4888823d00a643d41258cef19be0974018828300ce320687f867a861f338462f8cad060e04d406081670162180c0cc8c810cca0c3c35a867d046e43d411e828319dd33866568075060e04d406081670162180c0a981990cca1ad43198237047a00b403e4c8181c601d489f81488c2b04d4060816700a60b8465980e30c2a053c83c81988c2b0b8430a43078c060ca4183831f19c20b8489d8615a20a34f465980e300ea062c08f8189026a030405980530c02451c03486210d761854009834907ba12fc69d84cb1901451e052802b005a00cc63291451a6d320665980750182059c02980690c42189435d86b90c2a198c009819b069a320469b51058162180c85e4d3d8316047c0c48601220a34dc1dd8d3d09ae12fa882ccb301c601d409a80c102ce02cc05280530246192c35d862d0cbe32040cd84cb08620f7c1fb910518c93206052815102a632046328045228b0fdc047513b8c060c7c1708cb301c604d4060816700a6053c89d819b20f341e4331513b8316180c18f811f0312180489d514380a601ba89fc6010cb21af4330819b2277132c25f4ce18652180c183831f026a33d4182830d0f090c1e09a80c102ce014c1838ce1195a424432586bb0c4244ec66f913d8062019a89dc0c1014a014c033802b005a317c125808ca15b00b489d4ce182ce45046708caf215a433c65550ad826a03040b380b30162014c0de9073215a098c3568cc30ce644f2670c1672282338409a80c100a6424432586bb0c4244fc630802d00cd450609a80c104b641ca89fc053026a059c84886510d6a19c432586bb0c42030405980b120e6019c1318005006233b489ec2030a1a163a89dc15300f933b68678cec860f0c1c0c5816119c3014c09a81672276424432586bb0c4204d406081670162014c839806704b600c487a8ce0a27704d40608167016241cc12d90f5195d0c1e0c58161029e04d4060816700a632b403a80e32122194432786b50d7218f432d814902960c1c8518cfe860f01d40b3849f1a06061c67a86dd060e0f24050513980a6426a89bc5250b1d44d60298033077a01a287cc60121f144ce1958288920f02c4483507380a642b4356867303fe00340029072a15b014c31486532159413e205904ea14b429410251318c02180c50e8309136544be5268ca6a25743d462c51278c02100c2038c9d203e326a846cd0f05c23242670c603211a3382892c0e92225433e0e290cea24302d421b511380ba061409446898d721a22887c0e9221d1a5e3428696a1eb180c1248236a1b3436405050e38c720282867c603048e08e253cd101033129c653c8a70a13b28c41888c12a123038c090508186120cba66ac2670475327e3018a8295b7014c060816b03320484571866295a7032c12890e29507072c137823a94ff1ad431e4a7994f232340a08c2694f304e409b8c2c94e3327c66a8135189129362ce858a937710f423c8454917318fc05048aba10e42423c0c12f058d1b8e15582c68dbb0ca430186dc856322ac3018cb305620ca436ec8b9224e2a0a158c781115632cc3938343067e0bac158827319861b8c36e89a311ff0aac17f46dd8c021b72393c60311fd1b8e661860115061b763068ff9197d0ac64558cb30f0242046568a4d05621b741a142b18f0222ac526832905620d0a36ec60102fa06040d38c8b197e0b8451c8a1709662882158c781195e22ac659825d0562180437186dd1472274433586bb0cee0a0c05c80b708263fe4661860d197d1b8e37188ab1966180c18882e10e4e29c2371c8ab1966180c37189bb05c229c66458127004608ea526c8ab1966180c526912b1505293645588b91965274602b89078c0642f40ff48ff91722932455c603063e1e041588caf213a21ec88f86030652444c656825b00ae447c300906520fe02cc0b381871952446465f80c5203e32ec03b840320b11e0615887810c060c7c19b8cb08f031e0445588b90526242c18888a0917322e4182831115bd22e651c830913a122ae455827b1a820cbc2e185b30432181428288ff042616ec45c8acb052e0a2c56d8535219e2b4a47fc29305e20a7c48388ff0a822422455c78111560a4c4858a71114122ae3c088ab13a22b7c538c3111a4522ae3c08d2306120c1451c47818c062a0c455829705260a2c5268781224a180c53f8a830b66170c2dd86050426086428289bb14e20c346a0853514f2433e295852f083a162a158d12f21ea0ac43c0ccb1210e32a488f8603043e433c8908780a25f43d41588a830b66171c2e186050c0632cc65882191956141453881d9125e4074895512d861a0cba895ca4d224f0c344dd512593760c3469150f5995e0ac487a8cb30c062a0c11e8601224a029c05880b5224e32ac11f8c5b047209cc00c8cc3012202343068cbf098a109c53f827f149a44a60d68342a24f180c11e83cca24b180c891c23d046d4486645813518511a7669d84051a850f360e2823885630bfc15882af047a18043018239046e006401381c50396029c05a825904ce09cc1ee8cab195a32bc6618cbb047e015c0ff8077080a316c33980910d5a0f7c34e83cd069a0fdc65a511f84f209ac43d511d855e)) (q (ReplayFast.packedGroup 6 0x2ec68b90f518d5338e2998d5114f90e960298603193e08ec67f801f004e06ec131832d0a1a0e946a84cd1815e29ac24f8d65209e05d403a806f00a6180c64f823b19fe008c0dd8263014218ec35c866f03fe049c19388bd05c234ea652c0c308021872650c3371a5d3246037906498c3030c05d8c6098d3030c20385130c392d3e1d882e4948b180c11d801f0c0a180c11b823b016e07145224a6b969e02b45354b4f8c0629ac00f823a95a7008405b4a6b80de18143018273046e08ec0e284130b1602dc2ce8a45819a095a4e8c60304e608ec013860108320f724e4ccd10c3e054c6344907899610c2320c641014122f6650849f193922a635c861a9127180469c8d3f203e127c69d4681814218dc35d862100d519ce0298135024519ae01983b100d501be64f806e8c3b0edc172c0530c390b7e17282df0b5d194680f8d608c3f187c6af84011ac918fe31b80a08c6b22a445e8311112518963008403080e42ba2bbc0a106564154144456da03e34e218ac31504c6099467a43159a1609846a14307a1663582037c06f016202ac301823b004604aa16ec2dd0b5d01be183806f02ce02c402986031916323c6508075220a449c11d8027062a329c131856d065a030c05d912b192115b605980ab0a1a146c1d58c9a862b01bc6458307194202cc30180b1191e08dc893910500ea059c029858f0b16143418a832d04b60a5c648432da0be080218ac0c30b3a3242183c06f030a323c0c38c950302323405980b1060e0cac36e8573192244bc8828c8b00ea098406081670166014c18a86730d5a18fc31480a1079210248848c9c862b0984100851119490c1e0378185191e44146458075030e32541308181191a03040b380b30162014c300830704021434196858f1922329c28d8c9b203e327420280a10c6e1aec3168314865b44146458075191a030464a816700a609ec1a1872715b6329c2bb8b4e860f014c0378185030e32546458c8f03023234060830700ea09840b380b3016219cc33586ad0d7618fc33b832d211a0d0c14487270b2215b42c58ca6865b01bc33986ad0c6a0c560c28c8b00ea060464680c10162180c11b90f5047a42b462c430780ea09840b380b30162180430189070ce619ac35686bb0c7e19dc050823b046e009c11e83dd050632746488405225d01be0378307065a189413082e1148a09840b380b30162193c4e8866b0cde1aec35c86770d020c543068cc30b1616443288caf01860a22328c0b301622932312c625196601bc6658307220a047c0588a6b0ca20cb402989c91a46338c5698d43201a42340618adaa01b02cc058858b0c06344614b823695a732cc03a9105023e059c058805304c6102c5a7908d15a6080433986ad0c7e028405d90f518c92d3e13180530186028431b863b0d761ae433b866f051208042c885690a1a2d3a671ccb300ea44140b380b100a6180c19e908d0186096c56d8d4308163386891905895b7096c05980b10b1e162c2868591040240641444625816201bc1968307016643ac82e862504b6098c6638cdd20b60a642c54625816602c4029860319920cdc66380c30c4a33742c7858b0a1a1644144867b0d7219bc85f46258ace21ea196c06f01621894535832d196643ac6544a6b8302061c665432d8162047c03786250ca20ca418380b30c0641744e4832d04b6098c535908c865b44140298adb040219cc356869519c234ec201832c99c302cc300901f07ba34e41a4840707412b6e05980b10a1a163c6a18ad38a223502196c07502ce014c31f80a101860cb24e4d10501c6059c0298ad3139207fa569c0b30162180c12d82631a1e29ae6a18237052e162a522c05301c6059c48389c98ce61ab432981248ca334fc8758cd68c4b1894183464f997e0604654462585c218941848a0e8c4b180c4d8430780de02cc05886010c0632b466290eb030233d468183070ae6127c84c8cfe8ae718043019131060a0c34535430780de33140c08d0321f202c48758cf5195a01d40b380b300a6180430183071a16162c2c8823b046e009c11e83dd19fe127c187829919de030c12e8286861f180430189c915820c44522430780de33140c08d03016243ac67a860d04ca43e4656807502ce02cc02986010c0608ec11b8027047a0f7467f849f158233cc19e8cef01864162037c307061e15cc037906919e501be18783070ae643dc09a80c102ce02cc05880530b8616ec43d858f1a0e14bc569806f00ce44d41df802b005a00bc67c8d0118be31e41fb835108c20e2a2b9c1350182014c2b986630d7218943278067026a059c0298003024515ce56d81350182059c0298199029e338432586510d761ad431086770c7a19c4033802b00020014016803319c6059c05980a50162096c14182890142080411e85910ae602342c58c7299c7029463091451a2133860b380c1026a06640a78ce30c060c7c0c58adb068e014c6708cab0246036c06e8c751a7b012c8064ce38c062b6c09a80c10162014c30a86210c4a1aec35c864b0cf63384657825b22460a0a670c16701c6048a56dc1350182059c02990691962038c8678ce30c2a2b4e31086bb0c96048a30ac05322790c3e18381350182059c029830f0c2a45046708cb31a1e038c8488adb0c96053c0a986bb1a7a3194310806915a600c46724ce182ce0c3c30a81350182) (ReplayFast.packedGroup 6 0x1a0e85c8d208a2b0ffc28a4667840e199c43d8c910ccf327c33390430d0634e441d8061148b0c841d446838cce410c10380830c0a1a0c6858a452092340a341c66719da01d40299043062a028431b86bb0cee1a0c10380830c0218145ea8d15015a02d42868d4b1a9e2f7c2b485a117c5353e30086030aea15c480c8a689a970ea46af4d15814218dc35d86770c060cb40dd8573047208f41414bd58d06180c80646678b76410c2e183950a660c546768683010601d402986010c06199c67a81c10a362f541968bd9037615ac569c239047a415a333c083208616ec2e183950a6633b403a8053062a02843008d151a16199c5698d4b1a05199e05a840d0cce0d3c67f4d158106410c676807500a60c5405086370d7619dc3418d151aaa16ec2e183950a66020c300904d0a36353c4e4504d80ea1a0c5698d6d18d235c268ad04319da0c543418603016a4032676c17302d233b43284683840e1a0c43d8c910d07081c82186831a2a327c2078d0f1a42020c3028ad31a36412630685a10c022f7c2e185bb17c615a46a3c52b17b11a0e10390430106327c3418d46a087081c6abc4131aad40661848288a01b08dc11e807500a6020c2b990589aaf01bc28a4d558b2215cc1444d4fa1b62f526a3c3950b76170c29986011a1e33bc6908d1b1993183428d8bd8939318045f18bdb0aea2f5a103cc9f040d1c5e86e87169077103c69c463981421a6c31c469181b202da328c17302ea34fa191c06f04d6180c1918337210e33222b6d0a50141081e103806f04d64192103c08300de180410380d90ca20ffc526869d0d2215b2328c20700de1804328866b1a7d194610380d9010601bc0ba8651149a1a4469c80611a851a460e08cf50c02170c2dd83950a3614cc38a8d428ca3081c67a807500a6103420784131a7634e418a81c1069e146c050863b0d721a441cd83b71a81081e041806f0c02081c1ff84c90ca11c5e30083ff00de1314041861f21463fcc7fc84d702c2351c4e48d55077620ea328c3ff0c021c5c8278d6d081210143288d348e2f0ffc52642078d06081a32cc299046d081e041806f0c02081c52686591a06342c30680d90e2e350a32cc17300ea014c1038a4d062a028432c806100de340606c8d428cb3020c03786010b8616ec2998d350cb2146c38a8bd517b215ac6808bd6949b09b4526420788260c54103840f19f1081e04186010b8616ec1ca8533040e340c6858d4b8c1a439c5ec420782e601d402980a10c761ae433780b5010618043018d4b0a36299c5ec8311217a081a6a5c17300ea014c32c80a08d371af434d4d4384ce02da69ac6010b8616ec6ab8d5f0a6618345ec8bdf0e2e15a45f18d0184ce3402688c053014218dc35d862100d600141964d018c0608dc14dc29b016d035606a81b299f302d404186010b8616ec3018d571abe14cc3068bdf17b215a46888be298bf127462f4c65893a3192648c279192133b63008ff91995338e30083dc99a3413405b4a7b8c06435c53d4ca18c023fe46634c5d8c023fe424e8c5c98f312746394b4f8b8616ec5a74c6184ee44da172c17300ea0b925a7c26d222d2b4e03790b681071a0c0414a4580de18048218cfc8ccf18e435e86190c6e1aec333862100ea014c3018237047608f400c80230376071466f80310026077403580df05820ed41d88c791a02412467c489383760cb20a2c05302891a0e03786010cd7104426446598c761ae43378c9f1a160c0c18a806f00a6180c6768267037a08ec0ff801f00460b840938ca68c7b0b84839451984ba0984677451584e62912172c0e305c2429a0a2c51b0659020e53580831ada18040a2901f1aae102403a8c9f1a06098c28d851505ba34fc0b982e48a2b020c0a280c30cb2099c68d42e58a2a180480f82e51aad1456300901f1aae0ec47f98d4a828b020c0a280c30176346c637849d84ce43d20a2c0831ac2051469f8a6b010621ec037860304d6328419142dd80de412a0a2cc9f0106340c5358d6d080a01d40b9805304ca028425081451a360b742c98d6a8627153c2d742dd84ca028431d86b90cde180c82b823d047206ec19681ff0a32145416e41458c721af430c86370d7618b4041807500a6180c13390f5046e08ec637823d037600b4189807d078a051400942e38c02103406c8ad307b9020e64f8a6b01060704171904f02ea01d4300863d016a0964138826707ba224c67a8d0f06a6146c0618b4f1a6d070669a8d428107327c17186010c7a02d41ee802704b2180c13382390106428c6304083847a29ac30082e3203e0f741a9849d209e05d403a80530c06028431b86bb0c4219ac30690a314ca01d402980a10c6e1aec316860107b20f7c0a382f70106441c62f851b038119ae0298d5f0cd6353a32cc06f0c0602e411d801f215518f630082e30c060e9611d8027062f10341ee4313805a0202171c3a504b2029c0568a6b093e3594827817500ea01bc0298271193e099c69d8cff1a2e183406180a10c7218f435e86b50cb21a0c171831706260b84194832b117a334c0d88127029e036c0a442e394d6413c03a8175074a0964029849f04ce345c0618c9f19fe35941388d3b093a0bdc0e085111ac50706050863b0d7219bc196820503820b8c2d74c6b9aca170c2dd860319c50e96535849f1aca413c0ba807518d633441d24c6b8186))) (q (q (ReplayFast.packedGroup 6 0x448c14342df8c9e02c416e83430642181430183130962061418782370476187c16f8cc519ba323417082f70dba0f1c30589c10b4215ac4de42df847a0c3c250851902e601d424e832b018a1c9c1e486830a9e196464782df05ed1a0e685865980ae416224ec30f0942180c6778d21211a0bdc36e8fed0c1626b44e0808b0aea1274517460b861e051c1848813011627ba17bc30f0942180c17b872686270b741a18321062633bc66386831a42346c02b860a8c9f0b741a183210a3205cc03a86010c9e33fc68b8cd3065603143378d6109920ffc32c466f80de311402d8d650c02180c3068ac114a2051c41b90c102c2031c038464f85ba0c84300864f0cd60c4a17bc54f13520bdc4ea465980ae180c05a8ce086270b741a1832106260b8c037860118a630b47ff8c4b06561834560431386860584337832b0626196402b86e50c1a340a337c343028a335a189c6010c060cac32c84050c160c4c63746598c0235b4639849f02a620ba327c3430c0233bc66386831a42015c305866b1a35080602b82008c3f1814301908f046d182e28c817300ea180424f860d15821f3c0cb8195096e028453f86aa8627054c4178825106e0c4c419432185ba18143018273046e08ec00f81c504ae0c84064911504e6180c305823a86430b74139860304760c84305c0b30b1e1276013801f0b8616ec7f8852e864318141398603046e08ec0e28257003e08f428a851902e601d424e832100de30cc6168c0d00ae0cac82c449d80de30d4190c0c722290c5601e900485c700f47fa42dd8c060b8c05880a50166059c16e8cb3197632b403b805704c20c8466190cf093a08dc2028cab18b608f401b8315117a02f43278ca90c1a05f464582e1141d0c561ef829708650b7619082dd05c602cc0558a4485bb0b74037866e85bb16ec17180b3169e170c29980b10c060b7467f8d651aa219640598b4f1aca35442dd85c30a6618040be81851ac218346358bd9028e21f424e816085bb0b8c0598b4f062a16ec2e185330c3e432c03a81670162180c16e860b03021c54867849d046e08ec0b0823d037629345698cfd191e331462f8cdf069e038c0a98037017a004c454807c95a70b8464d8c8d18b2146c05e832c949b28bc8748d5b145f180430189b9142a051c40f47158b76170c29986010c06342c6538d5f05c235c428989b9142a051c24e8161103d182e16e82e301662d3c05886030c1608da16ec2e301662d3c0be818515a6087c1a082dd061d196664e82e1137228bc51a83090ad6273c32c8a3085c71c5403782e28e2b180c133823b003e29ac38a8c65219e339401b8cf500ae0c8434e81c11a7601d43018267047606ec69c834f0a36293464a80e30026186435e868f21851c5630182670476007c38a8a6b81b21e2e20780b68e2b180c133823b003e2f542dd8a4d0642170c299878b19fe32746b28d510e2a35823c5c60304ce08dc1908a4d0c17182c3c58a6a8c1716ec2e185330c02182c6858cfd1a06341c24f850f1429182e3008a010c06127c2508d6d1ab628bc4dc8a350a9e0bde17b860b0b5d204e301882310260c2440a4bd581b22c2620880b6949b180c1338a4d04752b4e2dd85c30a6601bc3008c3318a6310c7ff8cc9189529ae149830e915322a43184a4d8046007c09348bda1b202023c5c49f117a0b84681466f8cde30ea38bc813061a2092189c2f70942182c189466f843e348a31dc28f016d0b8e614821f19610b7624f8d2e828b127c187406f85ba01ba041c26b064d01be0418cb3193e1804171808300de05148458206828b1804171901f010632e40a282e30a3227441e0808300a6330c6578cad21ca1024061840d19c60d4c65a83b11a22185c004820085c7327c1718717028a0c54041806f198632bc65d8cb9195a01dc202863b21ba081a31dc0c301060ac40298603014218dc31d86bb0d72188433b866f0f16322c170856d03fe15a40dd8ad28f17030c041806f0c061e2c01180e9047208ec63a823d014e43bc141813b027e0ca46548d1f19791e2e037806102510b8e64f82e28e4b0cac0cc42e3828a1c5c18a83950c3e020c3008cc3197632b4171851b00ee020c65780c30c3a330238bc1451aad0b8e0b682071ff232a20a2c0831966327c1718145010601bc3018cb900c2099c11b8295016d0b8e0a2806f0c02132419081450b76170c1ca8533010601bc6618cad197e0364306851b04ce1c9405b4145993e020c2088145081e32e20a2c0b500de0b8c041820706420c541ff80b50106180c6618cad197601dc24e823b18b606ec05d81448e2b18341708a348ccf1a34310432188262932103c17b197d020e03782070172020c190887b064709e42098cd08643020c10380c10645020e0418207018629ac06086010cce32846878d211a36327c3068cef064242ec5ec432194d6327c1904667840e02ec6328c9f040e02ec62f80c118ba29ac63c806f0106199c38a8d3500c2340238ac6010b8616ec1ca851b0a661c546804667810629ac30085c30b76103c2998cf90a362f64333860d076e35aa333c601161115ce849868e860f14bc5334207840e0c1c821887a861f15cc18743078cce0ffc103808300de410c82786830f1610242028717060d20ee195830e860f1804183478b80de18040e08d6d098a3fe426b834319ba35a419581410f15) (ReplayFast.packedGroup 6 0x18221aec35d06b6173a659d06f0401153e170854f20ea07fa658cbe3071530ee1298c3a995f136c0db41bf80ba06fa655c59d054932a60168066994f02d42184ca58b3e1822650c55b0c1106c60bf81b0993b0c6c05b4c9b84d6061c5ea4c79830e31e264ac115023a03ac16a4c9186960e6234ec18300ba1a72647c025074532360cd807f191718bc3304c4b883e312a63cc279201131d620d83a898e7191c3184c6fa202066a635c35108360e8a634cae30245319615582f898c3103c62e4c5f881e10c262ec3510745316e280860898b3009c1c64c538ba21822627c63f2109312e13c858c9893008c0fc4c4588a2040218ec2f50639310e26c85f8987f175c2e882f298770fe40484c3982e2038c0914c35883a02da619c279064930be01180ef05ae07e2616d02d0a0530a687f8066984f03341fb809098470d441c74c1f808a304e066808c8ce7019c310909f0ce52f8e1ab83550b9d095612a86088cf302fc01b823f0cf12d3e06b843095b704d45284ad5840a2b4e866839a8cf301cc33c432d80ae0cb253fc05715b515b602b856c94f700fc3534a7980ee3292535c25b18d1185e02c86168d7b0974899432382fe0c8a172c26105c91aee20190c28d73174480546b78c064092158c16b05611ad60308a6a8ce705ac33946b382d64502358c06f1ffd01ae029806a80cf014c033406d80a601b2034c05300d1052603a814883ff015c0ff408180e602020a5c0750295053603a814c873b01641ce439b80b20e6a03ec07300f90e6602c8398874301641d0439f80b20e7a101c0570405081602b8204824b0154092412380aa048a090c05502410f2e03b83ca80ff01cc03f40138d72004a351c6b90d45191e35c86468c7f1aec31f46998d761a62342c6850d651abe34286ae8d171a1434546ad8d5a1ada352c6ad0d611a1e35a86a48ccb1ad433246198d7a1862334c6bd0d0d186e35e86688027186c00946198c32004a32cc0c100a61962528c0e300aa425a325c1690c9529360308ff0948b034c7fd45058ba6141216cc5d705b1083602f820c8603180c18044658baa1192254c601095112ae30084aa895b1804256412980ba04a2281c5d30a05142e2e9850a8a0f174c28345098ba61422235c5d508d5119e2ea846688c7175423144698baa11a216bc5d705ad0b6e2eb82da85ab175c16a45fd8ba217f2257c601095d0e9e03083a6875301841d44a2f80de43ea4f7c5e70bf127562eb901093930d6480749c1808640124d6c05f1fb926a60378c52917b01bc62548a980de3122449c06f188921f60378c42907701bc61f482f80de30d2412c06f1865204e0378c2e8f9f01bc616472780de309a38ac06f18451b960378c1e8dbb01bc61446ab80de30ea34fc06f189d1a7613c91148d07157c304466f8282066a32cca7900cd195e0be864f80ba41da325c07501be05440a4463781d204ae02e812a8c4b030c877460b87f21822093c05d024d15de12e80c506560a0a096c05d02fa04b22a7c17300ae0b8484845198d76192c33944a189ba10da24ec4dd03690eae03083aa87930604263431381ae10ca17bc6850d3d0b7e35d865685bb01cc05f823f006e01f2158c0dd025e0482143c60319a9081e0378c38824f05f409341bf82fa02da038cc9f00e1028620e8c6080e318040508ff9014201c465d807705ba32cc65f81bf198618346588cc3195e01bc61485b30b86181410e81c1195616846608505196a164c27a8c08837f32cc6588cad195e104c65f8625040e01bc61480cf00b6146410e8cab050e02fc0df4287837a015c196850d04e6163a0dfd0e118b502860388cad00ae32ec03b82dd1966146465782b10c060d0c654816d065603140df82871986101405086370d7619dc82c9133047a15a44498238850f32cc65682b1050e0f2441d428780ee0b7c062816d00ae15da0dfc2dd00e232cc6568519195e32a40628cbb00ee05b402b8cbf0c4a028431b86bb0cee44cc2c881451986164c6604145882609cc2c5407185ba18040a28d3b037e3fe4189806f1876033c02d860300e107060218ff4837f051416e8d3b19960a1c34e81c11a1e03140b48cf504b6015c03a85c30b7618142d0852b1a820bdc2c9851121e61284609832d0ada153c0df83218bc616ba189cd3f093e0bde0e08d0f0b8616ec30285a10a5635042c989c885bf107c30085910b1602c4264428780de30ec02d860301a601c6139823b003201c20a2c601050e3fe419082dd028a35946b0860d1aca345c67f85c30b76181424e414585ee0c8416e814505be0c4c68185c30b7618142d0852b1ad6164c2888ad514f60c2460943138b8616ec3028312828b05146b642f786420b742e185bb0c0a0bdc67f8d171aca3584306849d8b4214ac6b185930a22304a17bc2dd067e0a1c19085c30b76181417b849d1a060c4e2d0852b0625127617b82df0b8616ec30285a10a560c4c6b585930a22427453d43138c02127c30689c917be15a45ec42f780de16cc30085c30b7618146298d0b1ada087424f85a10a5614146b8831305c2329c0be82f68627285450c853514250bde0378c5300b604b216fcd211a36127c3068d2119de18042e185bb2176351a143c32105ba14640b980750c060d0c32780b105be33fc68b8d6519a6015c19580c50cde35840c28c9d0e4e0b844ea85790ad6)) (q (ReplayFast.packedGroup 6 0x3f1a8c0cfc700de008400a917f871e0e2c2af80e6a2f331bc30a4edf80de008400a8edf08c20e3c1c5916b8ba61a0a76fc05d09ae137476f81351e59453e6fc83af1bdd3a9e1de8fcc8e0f169c1634531898a1c1a28ec51d00b601846c68ea5015e02ac75383bf1d46135c263451d80b61c5428e83b1076e0ed48bf8eab1d5a135c8ae451d80b6364c28e915f22d612546c8451d80b601746bf84db1b06147426b8d908a3b04dc36044c58996457c8bc8531098a457c24a805b188e457228bc4e90a09039e00e801521420462072c25b00a2438c8a786190a3a145c07280e70b5d35de130863c8a6314c42628061230646041df83bd1aee354c8ae4d77898a457c0308d771a8a45728c0c06122b635648c05183a2be0ec41db83b5230612547e25183876a0edc29884c522be35dc6b3915c8a6314c41d8917f22b6460626286088a6302bc0558061098e3a92296c5310b7a14b28bfc021002a17542e9838f190545f676681351e313bce652822898e7055c6394e499c923bcc0aa8e4e9c93055c0a88e48a2f7018402e8eb902623a028bcc47b0e2141f60de914e9b5f008400a855b0ab20e326bbc461092d1c861a783ca8db305c483e44c5815e02ac02d8601098a22f2367c6cf0db207643904d759aea360c6b981531b0135d66ba8d7702aa36ba6bac15702a235d28bbc1d909f931ce03f8c73020145d62ad83d699eb00440028cf4a2e71564281517185320d1a8b1c05d00b6458a268c46d031613428b7c5610c1145b607e845899af0d2c66b516b8d821c1c23e86eaa2d317842b8860ea2cf37d409b8d9ea2bf02bc05584c722bd458e8b091631b0e017402d9165825e367a8b1c05d22c2016c6df5161a2c204d409d8e68a2c339ec0988eb2a2bf016c45e85d122bb18248adc0af014610dc2ad8430a2b30fb4304515785de04628aac30d2075454e09a86c0a2a313a4297514f84b60cb230bc617040145361a583ad0731452e0de914984c608028a3c4630231119e00d8021004e3f942335145816602a40db51418152029c2c7513f893e053289ec05502f222e289dc3610b9d44de0518353009a00a2899c269049244c60e58234a25f03c4094512b88320d841eb51278bbe282a891c3c109551d863b091230e7203f4425512381f203fc3d947618ec2201c07d8964a22f017405b51118c061822884c371220f138c27b510582fe416a87dc4a30b5215422f7c5db0bdd113e2d4844f09f543e60b0815f008a024287bc4e90a0543d627084f69bd71414281804f1bd543ce15c810905b1128e25984a2a1df15a42738550a1d70c3419850e9809202527c4cf891bf60ec47c950e79baa3d3c1d88f50a1cb07a416d4cb3996601aa870c47b0be543762f284e70b5d436e15790d986220be286bc327067d433e2f3903ca19b156430450cb81fa0b1a861c5df0be142fe15490bd81f20b1a85dc2a9058d42e685682c6a167138c27c50af835a0582739c4731ce542b607a8162a14b399471481531ccd425e1e385569de310f423980fd08a939f621f84ac9c9b00b467cc40119f1391e7268e4685d3177c1744e4da12e39f40aa8e4c9c8f391c77850a384360d1a850c5d70c11129625984a4a13b11c47f34e73887a1152723ce7302ae391a84bc15102a638da848c0490121423e2ba904683a30744846c1d30b9d422e03b84030c7d4216130817b21a941ee0658249012141e60bf80b6a0ef12a47f9507388c21374247506f883a0ea258fce59006a3a4a020c0410d4d2c5e2a28541163d1bde29d853f0a6e2c5a376c4e309f51b9e37686e706e21bda376c37306da1bb2834c27f065d419671f81391c51417e24f83caa0bb012c08c414982e2038c0a44c458076311282dc271016d19161dd84510c8a01a282bc0dd01c638aa322c645020141561fc80910aba10d2827c05520f541360278028a0931024287839a872710541c9504380f60fa2129c253205b032c04850258116059264dcc9b068d406627084f8a0230a4c1a3500f85de0b5a806c2f10bfd04760f482d4822f047400b8116a01715ac30850098b92140a7ffc27106493fee25d83d69feb10fc2314ff1891635b21c9c35907550e261c4801b07253fb62e186089fbb03340484deb86a60e2a6f1c5f90b7a14126b8c2a9058935b621f84649ad710fc23442fd86120bf26b4c08b02c5359614f85a09ac711c42f94d6183e20b6a6afc2a9061a0ba21aac5c90a0a140c0278355071514261c085089ab715ac2aa4d578b7218226aac1ad0681354627680289a9f176c2f94d4b853e0d1a6a3c5a50be535060cb84d49a7704342344d3989da13ac014429b887e12ba146c28d053534d60d581a5016d34be08782d8848709fc1214d2183e20b5268fc1c50469346e03b8d0e9a2f0a4c19f4d15882210b405b4d0f89c6155a685c43d094d341e02b869521a2418c86a80090401340e03b84050c7d33fe06480b699fb01240474cf9869e0edc67ac39b19df199c0354cdd99ba378c1328dea99db060406b8b0899cb015435d9015024933860ab807c99bf00cc06183bd00d5337612f825d1c0d335e01983b10736199c0344cd3807a023a668c56307f9332e05480a70b15322e03e8c8b033533260bb82e10241331e05a8432998b16c43044cc182fe06da260c499098132fe20884c6997b42840ad804504a6094464a8cb58baa) (ReplayFast.packedGroup 6 0x30a60308e4f017603d48bd8c2898e701847244c6f82ee35da312c06f00c21afc1428c6f1c9201bc14286bf00c231bc0a7805d1d72037407a917b00be3c443128621213e3324314867f04b6030c0518015011a08f4198828298df018402e8eb901ba03d48bd805f1e221894311906b0c5e030c0178101089631bc79583bd1e6931be0308021002a0e2c1ef83f700fe393a32cc16b0cb11b9e225848e8d9705ac06086f28d7f1b2c0b5805d00c23264142806f0276016c43e80f50c121b9c6be81650d7d1b2e142806f0276030401780af014631bc218915b07be35e4365918c985300bc61446cb81ea018402e85d30a6232646a28c6702ca03740ab8c7306e21b2a6bcc0af0146456c218806107ee46342ea85d11a8a0eec2468d5298df0a14037813b018200bc6378cb79852198a637c4cb050a01bc09d80c103361b9e030806f050a1b9c0ab8c6f1c3e39741de8e6098df0184633918a8dcf0544030805b10fa32dc363428580c2016c43e806f00ba31046d280dd18de3714097816b02462b8c33182851af202f43734d798996016c030805d1b4a05ac0978c4110fa066c0ab86e6850b016c030805d1b4a01bc6378dc502d6037409781230ca619fc326805b00c2371405780a3086210dc2c88da3050a00d401d8d7907ee3822142c3df0c5e016c0308d8b1af2028c00a808d047a017c030805b1bb209246f2825b018a0a126c5c1571b15368e07a80ad003e409411a4d8b817a01fa637c06100b6310443e915d00b6018463784dd1c2531be02d806100ba3694388c1330d811c2e01a815502011abe323865a898b16fc23241fd806a02f463940e78b9211a2072c381201211a2037c4c500de039438281fd22b9039603780e71f82018402d80e50d5e13746e246af80b61abc26e8dc28d5f016c1d784dd1b95039603780e700c2016c072914f1be1039603781fd01ca1aba373cd790d8f35f430446af80b6018443e8609015a007c357855d04691abe05780ad0146007c36340e59f821abc030805f18de1b9c24580e50a261c2c388852d0a8e166c38740e580de07f4262870518de03946bec0af01460fe48bc843281cb01bc02d80e51af91b9e073806f18de016c6d18d8b075e1b9c1fc80e51ae5368e7e0801d002a046417784928dcf02bc05184330ab21b9a637c4c50e0a01bc0fe86088e0b12c4057805b0042180467186b10e0907f602d801d002a175c2ea811918410396073806f00b6383c05e8073098a039c03786af02de1b0c203805b00a20d2c01c8c6f043237a412d864101ca1a5c0fe4c6f815e02b4051805f00b6007c626869f044a329430486c78866158c11a46c380ba016c6d183af1b591abe03780e700c2017c02d8dd91bae0ebc6ef406f8d8e1b0c1de86af00de01846ac86088e2b0b8435946f3826a31bc03346c98c42019a363c6c3077a1abc7e0806100ba3b9c36291531e69020611f80808d8b13748ad46c381ce1abc03786c322b601846a286088d87018407386af1efe3f0474d805d1dba007400a84dd1e5604d437986c30d92122c8ab46c38a7e151c2a286c50d8e1b0c381c55921ed1bce07386af00c23f0a357cfc10de6137436083b70762039c35781351e5d1bce1db83b100de039c74f86f322b91abe02e8ee081cf1abc7e08021003a005438a84610e060e3c08c82d30a0a170c07350a79afe0edc73841fd874200340fe90a68e2b016c38a9182a31f06f40ff51898ae20c3482351838a623d127e6c1351d011abe70f805b040e3b7a25cc6550d5e12e27e0cfc100de3b8c1d883b7076a46248c14ee39f82018402e8fcd1dc60efc7734fcd9f8201bc03086c102723f32001c0c304b618fc82786210006019a7e0c06100b63f047098c47115238841d78f451c153f0602d8fc10a62387c8c783b30d3e18228c7cfc10a624636030918b80b621f4304518787660ee4704507f815e02b40108ce320fe01c28bfcd9107663652755c3b7076a3aaa7dfc70f0a8e1c42753cea71f7e0efc7e14ea787763a9a7e2c51d1aa60eec6a2451d87620edc1da8fc4898b131428e917f07620ed48c391898a6235228c3c3b5076e0ec403791838c12387c7e2517f898a1474037806122fe3f366a98fcd077a3d147df517f8a3a0efc1dd806f00c23f0c6ac8f458c12387e05780a307ea36bc219451d898a147405780a300c2016c7a2843322fe460c1d983b91c1236bc70f805b00c231043045183a2fe460c70f8531014602bc21991859b5e18228c1c06100b6460670b83ad1c1d45fe05180af0866387c02d8c4700c2384c3048e211b5e0ebc7055179802a3f747e3c55d0c113d16262806100b63d147e390b79c26382c1d78e209f8f3d147e0c06100b63f0470483b91c2d3f0602d83ad0766383a7a2c4c50a3a387c1fa8edf8a62182270fc0af015642da706c13702d6067a298c021002a17542e9838e8a3b018402d8e1f1c2a0ecc71244c58a621474030805b0042005426284d7117a385471283af1e8a3832073c46101ce1c0e2308f2c8de7007400a85d70baa0462373c6e70de60dbc38144c58a6213141de83b100c2135c7e744c58a62131428e84d71dbd3cb60108015071e157c1c54edf80de008400a8edf1e8a13747964f4588c245fa76fcedf00c2017400e801501823f1c7e08f8f1dca11840b58119022a0b4c0a791791e893f1e1db918108c2)))) (q (q (q (ReplayFast.packedGroup 6 0x21d65ba88751a1629ca431c3c1125e343c5e78d5b17a50bfe17482ff10c62174530814711fd218e7df82e905fe29a44318b6701fe1b8a1d2cb830b42099c1d24b83883209cc84c44a7894e155a17fcfbf05d20bfc497c1d3047602d41ee892d86c22e0a405c2671cf5074e0e98fc085ff0f04709880b1a1e0bfc4968983028e201a405c92f130e202c685c1471a152fc61868a3685d32fa41744bed81ae10da5f4c6031cc12e0e1a9850285d32db417483c11e262ee45dd8b830a823ba45de4b839e5a301243ccd0f1ab621e25bec4190b152dee2a085f496f3064c0ac4adf95be2e025b6c5d122212c3e24785fe961b179c2944af5843a087c12b4adf8ae22dea562c56b0aea2fb2551c56b0aea2df2550c0ff01fa1d02547c4731c3d21ce2b58575133d0ba621182e890d711ec577483d887a128a419c0ff01fa1cb2174c2971f7e0f741a983610a063efc56282e907ba0084301842b15410ba6125842707ba006c3018c53004a046c1a9904f078210ac56f8833107a343c1748b6d178a219c5f58b0d087a03fc23a845485d30f0468783dd004a006c08d82e910962d945bc81930966394477a81551d090ba61e08d0f045a0f7401080b71d3e0ba418190371e2221da174c30103120a9c08f8e5d05d120f676e8a8f1d3e2a8a419c833107a2dbc4358be917e22c3c07f837108ea116241ecd57060620f45c28b8316e63a7457a483d9e1640dc4408873107a3a762a28ee89aaf180c6ab83009cbb0bcc72e4adf87823f0c4bc4ac587de095a551cd0f139a3f9c5674aa18c12441481542e990ee21e440e830d05d12a3e5518d0f154120ce4198ac515962b7c5518abb151e03fc25983711d39413e116842307ba008430186090b7210ac64e8300a05716e4180499b8ad22dfa2aacd0f133615527e1cd0f12e93f060e285049f7f12a42db8f458c021822796cbbb17523b7c5dc4f139a1e2eac6ad8bae9e233f9c40e4f0b983228e65f9909d1471266e4ce856b13353b8e2b890469dc307541654edf8a823ba276ecd0f0aae2db443385ab01fe0b1a5f3c53f17cd3a9e07f82ca8da300543684e9f88de11c46878b189d370dc4376478d83221e3236bc54322111b5636a8d0f0dad39ee13985a09cc3174c3044e5d81fe064c73d4e4f88de11c45824e1f88de1e5a709c9651a1e25a2707c3030685382e22a85ad058d0bfe2ab85ab09c60bfc4964e099fce249a6f2c47108e61d9a645c0bd191530be0748c2e9baf015c842466f818219ba672c17919c9153e130854e9b5f034c53d4d8b8b960c02385c0df0e15020601b80808a3b14747534d618ad643ea670c175227d04960bc81249987033482a4b178a6e2c5a65dc03519c11af606286bc8647035c19146bb80b21aea65cc0351b1532b629a90189867061c6194c3b85d635824e8c0cd18750ac602a82b08da701d430080771976407c65c8c9f195a274466185c30b761b4a6d3c6ff0e4602426d2c3d907ae10fc1a984689b470f641eb835f09511c8e00c801b0e3f08d405a83d6894f16a4253471d881a0f5a37fc0a7015208d401383d68dfb107c37dc273016d1be613382248da7146c299870c8d9b1b4c366807700e60f92366c0770d9a15642af86fb0dfa356c37f46cd8d9a1be42ad871f0e3a01dc6ad87228d9b369436685631b4536960398d1b83b20912366cd1b0d99368e68d86fa9afb179c2fd4d798b7e17e267ac5cb0a5d334e09a8d76999f030c30b4c99856a0c022c4c41904e6162230bccf50c2d324e1b986ec96531ccc39784750e7d2c8e2a1853d0a8e2ff2590cb21164615a45944b218ae215ac58e4247848e1ada393c5350a86150459046f796321bdc5894709818e334a382c43f09511c062e78be30deb13c401446c3839640aa360c17d019242a22c3c1c3041916162c280b50b0d02be15485ae80df146c8a4401580de005405783b707620174770805d00b61c9c8c140af80ba016c0378727002a309405786088c4b127c6d340af9c3e1b0a037c06f0e0202bc37a806f19260054360812f1932189424985d50e0a016c26e870899331254312c70500b617443128709999e0ebc6e14531887a114a057c6f5192601bc64c86c102621c2405785310e0a333c6bc8daf1f7d35e63828ede8e1f12a41ee47098e0a14c479686088e0b016c83f87ce815f14c4245915f0e0a02bc3848ccf0a8646143874ccf80b618946e540af815e028c664c38108613266037812f0d811c460b580c5209d1bce0b580c1005e1bca37ac06f0dea1c0609886c08deb01bc388805b188e22a403780f51932382c235870106da0dc437a86830e11326602d8c4711523d12649c06f00b61b046498c99026204cc6fa4c999926005402e805b1b3e0ed47684c9380de03d4360916300b6081c02e8c991926189264cc05b0d8201bc0988c3701ea458c103862498e718b403f4c2982d61b1e06e81228d8b05e40914015802a3b8a1b3c3eb1fe60a166b6838a802b0a14298801500c2016c43e8624850b0054142806100b621f41b386251d4d1afe13f83348c4b1b14304436780c214c46ac8051877a351200ac28500de018435f8f1b0c4a3c4c00a8061199e016c43e86c6802b018402e8eb901ba017c78880f522f600bc0288021002a393c03980bb18e630a4318807f07be08647858615037a188c30c906b06ce0404795844b0715) (ReplayFast.packedGroup 6 0x2cca8aec7bf09022bea8adc2bb057a00a28abc7c5078e1e9a0dbc15f02c603240db4317862e0ff28a9c5df1405453e2e990cca29315ac2f1860e89470f1c2514d61878e358289fc211207944ee5f4842ea1f711f46a050b9832e1fa2856cd4f08fe1ef2854c3c707c52fa62ac8be8a13b14bc2959099883a0e8a842c0b1030e0a8a83fc87513e5128e25185a90aad41562af838121ed33fe0b1815f1b4e0f4467f42c985520912043c4151a16021c05b42458592091403c90aca09f07646b88a08a05711ec7f350218ba6157c8884fc389d2141a380c60300520aec3804fc1847e0b2a796c35307b53bd677a85410a8e2c5277acc010a8a2c925e6c8ef179a3a7450b4edf870239762af85029c273a7451b4a219d3a28826b1c55d222135461a9871c97e711ec5804bd1851e0882530cbd114c12fae2598b8e97a31c141614b738b0614b413485a094c329843f948d383b2234a5b6ce9d14452d362598ba2966740841804ae78ab64442530c2c31437156c5b2498f88da17ca4c3c2a911a70b2446984fa925b10fc2318d6d12070d4c026838c8e0f1c1c2f948dd8ab2256a0f2c4ed03ca1412469c36501ea11a21f3c3e711b920762ac892c87cf07646b889fa858720742ad8b6d07ce1cc416188d316c22d8c774854515dd234e1618b588e63156439848878ab6314a161c3e70586156c3f942e989c602bc44f42c396da221c16183e705d21cc41e088d3130e2f7469d8bc891a730144d1890b1832234c5f942c396da0b0c443c3e7111520f6027838e85870f9c39882c28fd717742f944578aea1784307444d86da11bc29842c385d20f9c1e08a61107a11341618d0f110d0b0e21e85db0fd6138c22b82c31a9d1fae3f58d4e889b0f0422688f3110e07646b88a1a889b176c48184e308ae353c22682c38b5e114416186ec920734ec5e2483d920620f4687898e9207260469d898a91a711c4468c1d91fc5230e19282a29117103421383d885d30f9c17487f2910f2fac41e8bd090bb0764859481d87ce1fca3b4c0fb0ed1201e2d885b50a511fde2e085cb0a511fce20683d88e6324b418b43e787ce3efc2ad85590aba1c7c39887f31666213c46e807b1a362dca3f9c7311f7e15742ad871f07ce15643f983c11a1d1fce3f989f68e633efc2ae855b0e3e0f9c4438953100201ec2ad8edf12a50f9e7df855b0aba0f0438f873110ba156c2ac855d175235441f347318782343c7df85590aba156c38f8731100e20743f9c2a90ec20b1a398c7311dea1fca352c6a50d291cc63f988071f7e15742ad871f0fee15642ad884503b20b2c07e87308fef201c3f98fbf0ab615643fb85ad01fe0f043918e5d0bb62b9a3fbc55b0ab203fc5a647f38fee384c7df855d0ab61c7c40387f301fe42ec44b47f79f7e15742ad871f100e222c2ac89030fee234407f88c31ac62402461c0ff0bb6230a445c3c11116234c709c37307820f8a469c55b0aba234c70988d6911715642ae89030e4623f2403cfbf0aba156c38f85590782222c6878957100e01ec1f2895691173efc2ae83c10ab2343c4454d5181fe266407f90bb11410e162858505070a3542789c29f067d1b5623a8afa810f021c36a45ad83b23a9a22bc2cb058e16b42d3845709ea17c2788cfe7123d18ee150863a9e17076444d4ef580f63b7e1e083e49dbb011c04a4e9f855240a2190c2a906413a760ec8d709d0b11443764e7b86be44ea72ecb4b1ac62d22573c0ff0be60b2c23a81d915cd2d365a6899983b20b2a461c5f3058e11d42d6845706e6230a4adc92d0e391c8e27385750aa11c7e38f87231b4e1b52405c80b0469223e03d82448e3f008c012871e87cf223c4cc895b06e601ec1f34e5181fe387e16385ad08ad384e2ba90609ac727bc2368e0a9ab7111c2544d5798160c345154d3b88e2353a685c359082a0f5a66ac30d0c252f4e1f5840d08c6110421f83dc979f103421b4b838bce14ca3e8c193031e1f425bac6a704492dbe7f2846308ca0d4c083802896cb17548884a73832213523c6c78d106126ee0598324933b125423249838a82150c59346f1870634ea17fc0150de10ba67df82e901160bfc497816320ba046412b801919a924be0118025047602d41ee42ff85d23efc49782fe8fd711c45cd42ff8fd60bfc04583c10aae16ac85c47eb8c06260c3f5899d1cc22dca4cecb810a8217c42ef89fa8fd7180c73082ff1306267453987eb13763b7c3ec47eb980a15042fa84790fd529ce4dd87e6933b260c5e68bdb1dbe2f7a497cfbf07822fa4497899d14c229cc6878b5894e70f0441e8d0f084e2e6a4ddc0fd137529861e08d0f175d26765f483c1133a29845398d0f16c929ce2ed84270782343c6b18bc494c30f046878bd2933b180c62983c11a1e2f42497cfbf05d2022c17f83c1125e26745c28a61084e2dba530c4a30b5a42e251cc0f5058d267621383c1130628e44c3c83d173d260e3018c53177524be3018c5316ce2f7c5ee85db1ac6109c5e448ff852e095a43cc56b0b2921d62f18863861a184236ac11902c51556012801b02310bfe3018e6105fd129e0db8160874b035c0b042ff8782384c17f83a51a1e15544ce883d084e263a1d2c3c105fe1b54116808b134620f44c98161081a34d217fc9871a1e260a174cfbf05d20f041d282ff10c624bc687887510f2356c253814714ed)) (q (ReplayFast.packedGroup 6 0x346c1208579017e01fc31682df0d320f2c25984a509a6192c16545a7836e25f2164cabf0b4e26841648a368b4f0c04181897d048a343c2d383c1116d2afe4d382c91479128e2518c9303b2262a3f8c9a717ca3bc43f847cd8b9a465a2b7c56f0f9a2a6615a8bea8f9b06dc54b8a0d19322a6415a83030d6e0ad416c80f517de178c55f83310c26065c25987cc957f1e3c7398abe97df1fc481c8ae495330ad464c8fff0606421425583c11a1e2a625f5c6b720392f6689d8bbd836e2eb24ccc1d913323a147f14b8d8a823f825c1cfe711392ce646891aa95971a643164ac59fce285a55cc3731926480c22c4a9995ba42e41984a97836e2d8250ecfe7123927ae7f181d9130b3f9c44d49398dda114416548e792fa233e5068e9d11d11c6e4af871b03b2236238dcd7113e115be0db8ba28aaf159430441db8bc62e920dbc1db036e0f8e89d8b9a83b7076c0db8b9e83b70f8c0db81db171a481459c41db836e0f8c0ed8ba50c06221c5c684e3140625cc5d085e3055215ac8a485af093641820edd1d3036e238c0db81db12e6129e0ec8d711405090e0118b3283b70ad40ed91b51931076e0db88e3036e180c4438aab07be138c0a784a70aae2a245d086bf0ad615bc7ed824302da1c6c0ed80bd1a0631ca253d0691741107e23685f887c706dc2e8913b094e474c8888939232e15942e485cd205e0c04599831b06321b0c00f80b707a212ac20f841b17060f8c5444457887e465a1f1cac517de2fd20dbd13b07c62ea489d83e3036e2ebc8fa8beb171e180c251860f0ad62cec4438baa87c7115c1f181b7119e239682788e4919f180c4aa91f30946239c44388cf1d3a27aa473c8e71d3a282a4aac8e11d3a280249cd1970b9a2ccc21f8603110e4722164c1d905910f8e1f1845691eb35f45ec43e391ea23aa0dbc457036e44ec30191970b7e173421f844706020f8c44391e120790f8e599801f06020c6c2e891110aca40bc82d83d1095612c41f144d183b232b21f1c2c107c6474426885fc88af06dc3018a97143a24e48c98a99110e25e44aa84571afa26124aac4a312a92a668f8860f12f215ac4bd4939836e2a5c50e91f112712a5e4bf8a1da3a606da49cd1970b9a10fc2238b33003e0064180831906360c0c08c8cff116f12ac458c4b10c251be60258c4887c70c045998339004647420dbd13b094e1be40db83e3171e2ebc9048b3a87c72b2c5688a9909462ae20dbc6f9036e0f8c45888b7241223ac4bf88f583b241fa45bc8b1240e2d0a458cab7152a128c55843e3836e1be425383e323c623d44c681d91ae228721f1c939152e2aec45b81d909c6324c1f188b0836f1be40db91ff177a481c904c4b322aa128c5045207896645544f54bbd96862ef4902c3c71a1d480e07a81d505b148060cb90eaa3ff06dc2538b9923c7478c8aa8a00a3c72dd40cb90eb140106de8ff86f9152a478c54e810f036d478e8f191e8a3ff129c55451fd8ad6154a8fdc0fd059547e61b284faa3ef12cc5ca51f58bc628128f9c56b151147c62f18918848b0764122508d85c608925bac4b30f791be65ba85c10bf22dd415a82bb0b9a180c443913b091e1bc40fc86f91187029405984368df3230c05386a70d861be20dbc15f036e02c40bf82a296eb2ccc30188871ffe08c405282a50d86006435b8b74930f180c8468b32894f261c8cb85cd094d1c7e38f84aaa32f12a42569085232d129e253915fa10a3ffa4c3c98723e210fc8af51f1895a12a41e89085098d479e15a8c991ffe42140bf84ab07e6058261ac18b06612a362a1885c9513138c2a94987856a479a4a6c061186924d60ec82c4916714e480c43e386de0f8c37683c103b222cc73e88b691632a3454489351162270c21f81d9130d231e4f088c71d3a25328f7c3710a6147b607e90baa3d73a744f851e986e614c2224c6031666008c013844903a1479e35b82ef13a9472600c80232391474e15a82ed23a947460af8161008a04626d1d1d115dd1bfe8e98afa894f12ac6d18da70dfe02cc25351e5a32e12b28f1c4730f11478618d833921f202a437f84c70955477e0598430a3bb11dc4a351db81e204aa8ecc41707b1475e0f88506a0d741ac34751d58d6e0b528e9c4770f7d474623e87aea39f042c0fb82d8a39b00640118118a3970f5c00d91c98232469a8e3c2f11a9546ee28b91bb207947162b5899aa38703f470551c185520b1c3c480fd153946fe8d3804902c541fe6b88a0e953f2a7c2b5907ea37b15ac43a51bb809e13a41c58351042214ba8dcc5c1207946de18091b59ffe02940bf90f89fff3ffc180459784fe165a8afc5cd088e2ccc00c915e97df15a45f751b3882e0f5a491cfe7124546c6104852ea35f156428b51ad8ab2142a8cec9ff233a3f9a8d5cfe7123524567f389149a8f351c22951a98966133a8d3c15f02c6032404851a58032009c1c551a380860892252c43d094946860f9850aa33f177c2ee89f8a33b11fc3dd515f82324612727d15f1c9e458c5b0515f96ae1b545d140ad815a457a8cdc3a30a591bae00a86eaa277408489d5199a33217ca8a9d1530be546662ef8918a32f105c26351958a5e14a4105858aa32725fc2598970a3231fcc1b140ad815a08d28c6c973231711fc3ad5185836e0c048c1c17f02bd45ee2a3894aa2f3456c180516388fe11ec3cb515fa2b6) (ReplayFast.packedGroup 6 0x7e1ba871f0c5a0af400f808704861a64562842709450af60438531057a17ba316c3750e3e021c2d3c1ad07e5007e0438375003e0af415a85ee8a630f4431643f385d6352a1bac2430e360ad41f982a706ea169a1f9c7cd0e360ad42dc824310d62b9c1f988891fc607645c185311fce0dcc44b4889922a0dcc44e8531111122769028b3887e716e457383f290d71c6c15a824310d623447f38b7b114521ae5bd89228f9b1c6c15a82430f9a3f9c44c47cd9fce234448b471b8e3e090c00f87cd1a9e1c6a3e6c5d715ce46da00fc71f04861f34435801f113a2e0c8f4889f1a9e235a44fc427010d2276121871f0f9a21ac44e853106e226646a78950913b090c38f87cd10d6007c59c886b8bae2b9c55c85f30bb62d0a3e6c7cd0485007e00f862c8f9b3f9c6a789fe8e3f090c37a8b7b04851c6e4d188d112151c6625282d48deb449c2f946d58c16058234ccfe713f517be0d691d086d70dcc5a0424384860dac15a82a712fa2d8416282c703b203f43a7436b86d6021c3018c530aca17bc15a82bd23a2021c2e081a5218e17e21f9c2b5057a173404384a9095a12ec8e5436b86d60ad41f386990daa0fcc5e64699856a25e21f9c43d0d310dae04382b50dea0fcc38f871906d61c6a38fc97111c2076474d81d91ae2276a38dc53106e222fa38cd1ef12891bd615a871a8dab021c1f9c60318a617042e684a9095a0fcc62181608d33114c1b888c68487090c8db86b7166640748e4462da3922cca2f7c1ad238d128e8f48b3e8487021c121842717762efc5b086d71609007e2ad80870946007c59945a58bc62832251cfbf060240d425d84bd20b511c6176834087c71084264424384860f8c5ae91ef16010f8e3018887048611c41f191ef16050f8e23886d707c6179c1228afe87c712641f144718c06221c22bcb5f23e62d8a121c603110e090c1e88b93172a47cc12288f4889302a426443d186020c6418d83d08487180c6298243110e115c22488ef17be285c5ed830d20d11126301888718a6090c22b844908e22e642518e9d10ea15ac47844a3913a28640ec8fda88e32804301888708ae11c42d28b99172a0c3480544718c06221c22a80f5201e26248de898c88af2b0455e91f3157511263018c53110e11221e8c087166640d400f80b707a212ec255444984862da45b58a9f16cd090e121808723ce3ffc0d291d088530dc429c910687c7174422442e985d60d02122c569151102b62148421016d021e04380ad07c5090615484571fcd06de07a8464815b02b489d8087140a3fbc3e040ada2762ef4043c1b7010e0ad40568993144223e2056c1b7010e173412080ad048a11b4231836505d2129c3a5848111810ba60438245015a06dc15a875f0902251a122c2450482138c0db8087054e173446988e2848b021c15a81b7143a02b2120c4a3048a09040db85ef08e2236c44f88ed0bbe10f417444718ade11c2251c24109c606dc04382b5054e24744b185df0bde446c4c042458482454c0dbc1b7048a128c5f987e908fa2c9a251c087048a18b425182a706eb0b140ec8374894718b412281b71212128c04385cd0fe118b61228087056a06dc2d389a087cf0f9c4b445ef8f9a021a2d3cfe71241129e0ec86ec88af11b451c846486d70a9c49a424586d6091405684e3010e0a9c2e688d308ae26121b5c0ad010e0ad48c59198848b0dac0568087054e24d4122898486d702b404382b5036e233c4af8d4f06d502b60db88e9015a09042718087054e173446940ad810e0ad42d34087810e238c0568087094d16de27786f48adf076449c44719d3a27d2161c4f1236102b623880ad231a0b0a238c47108ff043c35b82d888e302b404382c30daa2d5a161c2c31a9e02b2164c37b08d10b0e0438ba4815b021c0db8995010e06dc120810f05b21c642b74087810e239405640878c5a021c16184b30591115e23f87468593176c309830306010b0e31682c308fe02b4164874708da076416586ed01ea1a621bacfe711410b0e05689eb0c5902b631682c3015a462a161c62d015a4662043c62d010e115c85688b6810f1c7c31682c9010e0b0c6a740878c5a0b2405682430d6e0c045998019003e21ac043847123d60912043d1970b6e021c7f385ef0a820dd445140878d860c6c18c8303232e17242df8086919f37944af42c388e22d52122c47111b1021e0ec85db048a184c2d584b109f2184425585370a82159c16180870a662eca435c303208212c44bc91231a1d1c7e43588cf10d602b438f895490d702b443580ad12e21c7e301919706023ffc2db908502fe12ac38f816107e6182245bc8b70592233e22b8954916f0b24056886b88ae25c23f8c1d905960b1407a85ab23f211a234cc36508d518b60db80ad119e169a056c0ad094709041648d3b094502b608782d903de07840db856f004202b22b7c1ef03c23f944ce44a583c207bc01444a384820b244358d4e86eb1b0c573829f23c2088a164c2c904810dae7048fe71332229a164d19d08e217d42a28fe713cd09065ec81b7048223ec2b78b6d1329090612081b711d1090654b856f04820a9c2e681b7059224d40db89a1124a138c2f191972236262a164c2a7126a269a120ca970ade06dc16487f104822f742598301146e0c0c81d4241836e1fc40a782f50b4e128c0ec86ed06ea0dac2718d0f0aa6))) (q (q (ReplayFast.packedGroup 6 0x4bc6e54a218aba0a642d04a1d825e30a250bc08b19a114262ac91a0817f157c2844081817e02024fdc0bd197507962b081e493eb04cc63449eb99de0e624e2c51b15a601ba4d1c6710c4e019c00282008db301d436c43359f820cd24d0c29703d208aa4cec04d204e04524ccc1ed0a2d2656026838a88ab035c88a433384fe0cca21ec43d01f611524c9ce911bea04c4768498d896640ea40ec049009a0572368c0b10166162a010c5d30ab200840f886d080431564010881d011607b447f49298a3a42da40ec81d123b15640e9823891d716fc2e080f2903b00842e98ae6804315642e9802103da1b467f68504818f031c048444d89d60dfc28141c9835a352a010c5590392145c0ea80210e060dfc39881d3089a1b443c2444d83921c0c01084610e62469a0e4c1c90ab223ac2268559084a174c0e78609103a338a475c55903922472398c559070e4682226cd65132606b421288e5068507260108559089a1c0c28b84e906fe0e1c0f1820f0e6242742df8465020e07242ce919a8e631134150870321220084230849509ba057227fd08700e11136226821b0432081c8a7444d851e0a8414f80210ab2142c282838709da083417986a7044d00862ac802118590d568498622804311342ac8021114210942d08be90e62409c1aa85d31316070444f831f05e601c4114822b038609dc27f82bf0b1e148e29185ce913f06b40b2402185424244147844d204e227c0f9838b0042262c0ae84251a691dae184876a889b409c2ac835517d2174c4c68993063e26540ea84ff03c637ac15f80710b9e17647278897125223ac22649958ba615644c985050b86172c2de8cb100860bcc115499390d606a40668160931b409c5f485d3113e07cc0f1821b041e08641c582bf040e0d445f185e90b3a14b244fc29f051e15642e985170a0a170c2e585bd09da32c41068043113d23ae6a788eb12f911362f9844c913f0bcc11346dba2b6227a368c6d1002a35c436d47cd870e1f3244fc89f0051262e026811891af235c572498982fe05724c2c0a7194d26061ec807092d345846df91651b0d2556836810092a31fcc03849478ab2141249cc18706011cc6398881d236624a62ac835511ba12ba448c30d06122242493c305124d248e1338236924302948ef491d90d624568a085a09227013c281490b856a0b5a15ecb97057a2eea47cc353005111365c5844d17ed23d64798e831b2204d473748f391e236a409d8eba91e304bc0988dc6889b2cbc5a9844d17c923be671807091db0d7c1ea48eb858a442c15489be91cf2d345cb4449814a1122472c2790b1d238e79c8e211ee23bb43598f6891b7057c0be80f291b3178c6af48d7950e0c1451e48d186120cc2467c447095246cc256489f820e4612435c89f0b411a6634c8e968aaf155c43548c98612294a463c30918c923068b1915c916f14142e584eb09da0b64082c1050051228e15b82b900511f361bf87cc91430124613489f882610c244ec4110861073e30485a1039e01c244bc4ad097d000e02b8002911309dc10647cd821e1f32435ca4f0622274a3e6d0f305b20adc01447859fca00a408384648e3f0c2418689b08e370c2452c46998d323b6a36ac30905f11b3e18287848d3304c4700462d96ea1efa2d2ca8f1b4515be52083111389155e1868309137d14c607580ed0b9d129e2ed85a488af02140b043e392260c4449443d186323272121c01f08da090c04381ad09be421421083e308ae021c0d684df210a108415a83d10991115e264853102c216e41fc911087cf129c5ae42ff96c21f2423b8b048487021c21383e7048623ac2ed82ff0be1090e00f83e708ae090c2ab445787ce115c00f441f88ea107a2abc557160212043e245578aae1514240885d0eb5155e4ec8e9d1289115e22b849b91b211d445f445788ae11d45818b8d1515115e577841f89021eba1f3c62d07ce1c7c20f890f117624348de88a4883f1c7c3e6849b1d3a47cc51d43e7803e11b43018c5307ce107c2df869887cf0f9c00f855711b10f9e3018c53003e11b41f3871b0ba21b521f3c62d003e0f9c25383e70ade251423b875a87cf115c1f344a7894e1f12316c2b50bae1b522abc74708ee22fa253c47716010aee6a78fe7141d007e15d8603010e007c2ea860907c615940d6842d21f1126e597890f151a306a1f1c603010e175430481ad06eb0fe40b042bb86ea27ac15d437585760dd48cc42ff8a8a150446442bb86ea007c2ea886b05fe2b9c1f185cd0b820aec2328463021a0d942fc81f905e63d04367862d16de3e54256849b121207644d0449b878e262c25388f287c721ac17f801f0baa021c57383e3034a021c26f9085084a13221f1c087087e2ccc0138888834b06947ff42ff8c06007c2ea837510d6225c17f8556864303d416542ff810e0bfc44e8321210a0f8a190c71f05fe22745cb82f309c62f4c3e68f971f2a126c5068321178522768af870485ff173423186f106f60bfc8ad489790d6007c3018c530aca1c6c00f860318a615942ea86d491131c147fd84ac90d7007c043848b06ea239a192c0a7014a0c923e6c9a523e6269a38fc9091c26268236ac0870c063ffc0d286d48e37173434cc3f508c518b646a81d912b917be212842d20b5128e1148041044511fe29c8c1086eb090c00f42bd878e2d02121c2b508fd) (ReplayFast.packedGroup 6 0x3dea56cc2eb1e252b561788d16951b021412b4a7180323162525c1ed0ac2141233cc38108c51856195825d0cf10a0e1418614939f17547a240c7807a031a4ccc0471fb92556477835300e11396026846286d30abc17c40818ac22662003c23f0022001c336862f0c3602040ef84e506d213da476c55f0a1503b607684a890cb09cc22a483984c20812343c51304c22b5233ecad914960c444e7458b817601aa25bc27304750f1620783a88343122c2fc41499c763a040a98e74823f3a1c72181531cf1026e0ab81551ded004e0c5807902c2004a03ec2790b15004e0e0801308c205240d082e9031629c408f83290996175404d823d0c12158c03e83c5096d06760ce86650cf901f605e803700fa18cc332819d02d22f62174d167028204d4768409b813606840a4818b0026118426f81c10baa0ba204dc1a10292004c230811f03820ca426586250136062c1a3818b0382004c2308149034229c402685d505a6044c0118c5b16a918963128141026a3b22312c6251b390ba60c58a7108220ba204dc09b096f12dc0a08a8c813702f416e86790c66026c332819c8c4b04dc6f344b79ba204dc6cd445b8046044a1e2c04d05a6140435141d786fe15920ddc07902c1068608f818b00f2058439a40e381c6052a0a4c18b0026118489284de8207074411940138382062c0a481a1027a004c26f886511e9004e26b845b029202f40e0811f0896132c1948955078a004c6d5816f033a19848498d971b562a5c83b86248027318422d8149017a070408f803509960ca41e2807320ee004c0b4819d0cc2197c849862f152e192c03f807d0376075c02c81030c7d075e70a849f1c2106ee1e18e1b080e3842081c23d05ea096411980230255004e05e81c102920f1401a811f00e60ca426585d5089636ec6da8db702de01641a7819d0cc6198432f86470c5e422c03e8259047a2f3400981030376075c1608db104662d542809110834302f40e0811f029200d422584cb065225541e281a10cc6191c080870b01b604ac6cb43c589960ca405e8149006a047c09d8cb70341052608f8079113e052441c41b9826a39c20a4cc61031602f40e08079113e047c039832909961a1c0b4819d0cc6198432f90930c5e06e45768d8d005a01fc03e814909be1c14752846d09163fcc7508403096d052611e83df00a605a426b841110ca11946b68ea31cda23b40a0814901c63a8439b82f5078a0f0c009863f037609641194aed865202f408f84cb03821a1c0b4819d0cc2424c5f990a701c6052c24c8ff315da135c755917e97e70ca405e811f099607043438169033a198484988650e0a3fcc576814b179b036c0954aed95da0edc6c9849f1b1d2bb6756849f1d51219626b818508ca110c09444b7893e21946a784b68d0f31845f9411f95da047c3438c6102a6055c5e64aed8d0e07040a981571b010a0e64082828d0f118408f80bd0382054c57683290996443c5ec8bf502d6067c33190ff18c232a43438db497eb3abc6cb83bf1d612f665ec8db9026a3aba576c1c1023e062c57684df08c231840a9815717e736045e6ce75076e39e2576c18b0baa07040a986dd08220ba41a146a3871a009408946878d0e0ed41d98dbc8d0f36e41db8f0685d318241fa8aec823f062c08f82e9179a047c0848bf707ea18140c5846109be10440a981c1099617543438aed068e0ca4176910f17e61e82343c3030316137c25881530652132c820868717e61e8a343c4df030e04a2244c2ed0bfd047e5fb818b179a118426f845f009a054c05e81c10652132c225811f17ea309c1a1910f1b2e3abc5f786270d0e12240c383f5082212c426486a3125a12b2613cbcd08c22fdc1fa86050316137c20885d515db329406c84329483144c30b411f979a11840e083290996112c08f46a38ac21564576843320820364707411f82d6047c0268153017a2fd452086a3033d2fde0a981c10baa1b7430446a38cc61a8c2414bf582a6053c08980e917e72f645204bef805a01a25ecc141026e365a520c0bd1b723abc016816b026a29040cf4bcd97b211942368bcd17d717cc5f2c5df13b12f7e05280b308652f660c580bd0382055c0a980790652132c22d84431b0239dc016814100d2189c3328e0d033e42940b38128979b055c0a981c103162c1424584df17a62f343cb4aed919a01ec5764b93802e2e4a5e9c18521892f3673281351b012ef6474807b1681255606e8954972700941c64b8d804e00945c6495582d604bc0ab803512aa067a5c6c2bf17c52e0e00b86a696f714448a586750d0a152a5bacd070736002e0058b6f80220cb2437c86f032e064c39a486f8f12064441647d58faa2b243c88191106d1f565b7886f031e1f525b7c19703261d025b6c35323652b8e2ac8d648d8f2b8c3634b6b84ee161a5aac04f03f12d0e17781f1167f46e416a46a98c02314a25ac4b50296424c3544b39819e06ca573cfe508c52b4e14f91af0b42142c209858f228209dc1128ac580861a9a560c04f11f12afe28d85111f212af612d8cce85470c042dc91110ac60a8a340c0530d012aee01780df02a203040a5835500d105e60bc86c69573101c8a64a9f88020d3c1cc4a9781be05a40a5466f899a05bc3374645805e1912547c0d309ae2272546c1351d81271620481bd13890bee15582fa948344040344a398262)) (q (ReplayFast.packedGroup 6 0x60c26c9071228504960558e310aee059c4e48e3d00ee04940008e45030638dc0cf8e29065b4264195c0250255067e13082e10ada1434837418382fe060c71681351c5104964e48e3d00ee02ac718832b1c8215dc0b380b3065a391409291350a95049603b80ab1c62015c0b380b3014a188431390ff213e0b7c84586651bae096c71b8e3302fe060c092859d1c5a38a4715843720ae127c265814d1fbe067a306c1d1047515de04c832b1c82101c71d84030d590cae0558e3102ce06140c381811c5238dc6698e2c8157059c05585771c5a00340c0817f1ae638ac7208e37000201d47228e35042608447218e331c5e030c12e832a8aef18340558167026a00040608e291c8a38d40c181850422084c71b8e2b1c82390c7178e3304ba01d4195c031014238ec1db84070d0102ae0558694851303140618e2d001a35ca055c0b11c6a085c6b982890c5219fc3388e37015638a40be8e2d0cea15da055ce35042e02ac720832b213e415c36246718656427c26cc167030638a482b81228657188430682899c861a5405980c319be450c71c83b718ba38ea036c06d077a0edc71c84c31c7508160be8e2914a238aa092c17f030638b43428e288157061c0c0832b1c59025e71f9065028205f471640018d92390c04b8e3104c614440008e29026a38b40c0817f20ae390471b82e1040a19c480981248003098c0b3817d1c5a03043438000812f014c031816709b2025c0558e291c6e05f47158e2d00ea030431f8e350cee0a22364c409080a38ec356c9c91c791a1e1db83bd1c76318471c44d989b205fc7168687026a18360df8d7289b306fc26c857f80ea38aa26ccd731c6e09940b384d9026a38d47168213042206047198e431c5e390406185930062102c306913d0d021ab41db83bd0afe38ec71c850d098513666b98e3704ca0cac71681811c56390420586c9006238bc10784d9018638ca364c1811c82102c132805502ce426c06186958ce638ca343c1bf030e39042058e2b1ae6030404b86d8865719cc195468595b638aa195c0b11c660a0e6b98e370656097406089b71c5e0a0c33ac23d226119ce1098e348513084c719832b0b260a2226cc07502ce136489c40ab82fe060c7168e291c56030409a86d8812f02cc05280ab1ae6025c132825f1c6e38cc88281831c5a38a482b8135041e38bc01886728a97317471c432d80a6098c288832d0c7e00143644549876e027c04b8259069e152428685871c5e00c44f54549812e33e426cc0311ad9080e71c834b0a95003600681bf842e38d2006ce310a9200346a88e3a801b152402d8273001a38a40be8454801b38c47218513037e38fc4e08e39075e0d2c26c8e41080e0e6c34a90630d26404c2a4800d05c238dc0bf8d8c801b080c0068124837f15247188e43019e016c0e08e390772104c33a8e3b069644141398e3719da06fc7208e29080e0b8434346759c6235442a4c1c11c8638c47228e391b22152471f83b900122dea2a4ce451b22390c71885110ee238bc658914b0cea1a1426e85490bd612526c8ce430b2629f25bdce2f19622dea6a8c41d019e016c88282731c6e02dc0df8261030238a472082e120ae04943299063231e35426c6c05b10c935be6b7819e9b030cdc6194d6f826a26e26b6ce35042238ba6a8c0091c5d340612d8d011c6534261ae8a4c99672f8c82644d998ae033c26c8a8f2006221c24a4c798a26390a568c1751c550cf619e8e3494fb38cc352c21f1c69162613984190b120f5c013823b1ac608d22a5c50f1c7232c41d790490d4a152a53bc9c91c75292671c8a3587d63542000c51100023422004c21d1c6900060008009196528b60c0841b139b136c263463d9c52419431e49b9825238a24dbc2111c6922be2048e4518f244ac2158cca833b0cac0b6819c8cfb19f453e83051469229e5168ad1060a29da448c891139a0c445244891861a0c244db47918cfa0c3418489b88c6b18d444888a7060a22ba367c76b0d9e1e423bdc58704551dae3b5877a948f3c746df81391d65235e2ab88d69397272c1888a469abf04e409f81411ccd1eee3b487ba9abb45f46f74d119ade356428d8d048723013c1c8411b809a046a684c2631a2133ee67d85110a26357267dcd090a1e33ea550c04917e5204600783988edb1cec42680fd10111dae3b5876c8ed32a843b4881095e30dbc82149b586120c344da4aa789ea2bc252ec9ff14ba0c145534a6594ca283c1828ab69a9f17842f189de9a770064013838e9a370a7c1154cff83b2442a67ec1f1235d1c1e07c870699eb157414b85a08b170bbc867454d805a15342c586850c5533be78b81351d9533860988e8a99a3144c70c41499c920522667c4e90bce14bc89f8516997707548854cb78b8233d2658ce2f09ea38e2654c15303351aee230838e8ae71aec2b98ce0870b157c1c24ca7804e009415f4c9d8aba314a073c38101ce02fa156c445095903de15680f7058d1dc606780408ea71d4c3b880ff0e5532062e885d5092531ce07d880298d316ac1624c5b8d1a1a82333c667153d31660d684de98870eec6a64c29899610d2613c0cd07ee33f25fbc6070b412fd62e885d51c9d2fce2e985d518452f662e985d10baa2ddc5c3854315ed203e42980fd101d2f363ad873501fe1eba316c62d0f952d562f183110c212bb67ac8ed305c2) (ReplayFast.packedGroup 6 0x44719851f1c5200240018d7280230364000400b9c5e070c00080a7014600246b98011041a143401488f906a238f471d8a791c8500060058e3b081e0004030801d20b601aa00ec05f1c7a01dc0058e3b081e01840008055003a15da02ac00b1c7614341e2401d803a015402e8e3104b60a240088001029a15b2035ce37081e00040bd816d1c822734716405f801629da00ec00b1c76007472284050d59007600e805f1c81007602a805d1c62096c14480091ae6147c00e80971c6e002c71d80610002102c2018e451c7a09e4855401d8a3e38a41ff800b1c76018402a80091ae600043648e4500d639042018e3d21560e4c00e8583094238b2035c6c91c8a017e28f8e29001638ec0048a2d0029002e008800100be0274094800a80bf00246b9805505120174718825b18f20494721400b80aa0174718825b001235cc14480011c52017c286800b1c8a390c2098125080e39044e680148017015402e8e3104b60a24005405f80aa0174718825b0512017c722800b8812002a02fce2900aa017471880091ae600047218513076e1c3455e8a6b1c820054377886480bb09bc02f8001215638f4035805d1c7501ae02f80010f15017602f800100ba2c24720405d80be390c02a80091ae6000405b84131c8a143c12f8ad114f1015602a8e3280b70fac21940559c86152c02a80010a22144c7228e3b04da253202ac0091ae6015402e805f00c201bc7188e3b076e38d410c8e2f037a00c403586210d1a4254100809f073d01562a580551c8a00046a18263001235cc00080b507fe016c09286b51c7504961db861680b700246b9851f00dd01560008054801b097c86a400994fa00240bb8e4500b6034c0008125081e02dc71781bf1c86164c12c800d1c5a14440de8201220619ec35e827082ef016c0698001024a103c37d414d85c226e2092c0d300b600040928e4508261bea092ce3b1c86164c00481c1040502661ad8468812f38a40bb863c80df025c1448e33000201bc35a8e3b076e1e5a04bc0c11c5a0a24719800120ca0cf4863406f8512099c719405581b2025a00ace2d1ae604d402a80151c6638d419b8099013a017c6bb8e3080ab0004037826d17a9005609a8099013a0044000805f1c621c5400a8e37228630cc31383290cca35bc265805480df38b46b98e3300de38c40928d73003a0a0a092ce2d1ae601bc71883ff000200742638e2d1ae604d400084d71a2a312c2928e3b1d561e5a037c01d026a026404e809f0022000438a8e3718660ca402a84cb1a2a35bc62586650a1a268a02ac3ff098d007613b82791c621c5471b4011802238aa005c51b1a0e002c1d040118a9e38ec28f8e2900aa049403a8171033e38c40088e3305ca0a24286801d1c82101c32086970a4100761398e37003a0b940cf851f11d6153c71d806f080238f4457852e80df09cc71b80111c6601bc00e800105120c7405b851f1c5205c403a8055024a036c8719093064e0bd40a68499089109ce00882731c6500460088e45003a0004136831d0d210cde6c08e36863b00442098e4485cb0044722841300020044722806f003a450405b427380de0a240cf8e310a3e38a4172851f1c52007400083ff016e034c06b8d730e2a38b2037c01104e63912008c19f1c62147c714801100de38cc144852305c209c61388e3680df099c008c54f1c76067c718851b0a3e38a406d801d0002004405c82890a3202dc71982e10822103471b8e351c8238f419b831d0ae500462a78e3b0812067c718851b0a3e38a40b8807500aa049445c864120c61a5c03780110741148e2a78e3b0812147c7148171024a01d40cf8e310a3615b228cc54f1c76147c71480db003a000405c80b7082210347208ce51c79067e011819f0a320a24719826984d2083228cc19f0a32147c714817100ea153c71d81250a46391471a82171c8635cc287861c8a47067c01188888a33153c71d802308122224722419f8a3e153c314865304ea148c28f8e2902e2153c71d80db003a000420984551c8602dc716819f01a6188428c8d728a47153c28f85230c51194e721854f0a3e38a400e80010c5209dc32983ff016e035c06c80d31c5a38cc6b98283826a0a0a329c51f0a9e18a413b85230a1a147c714817100ea153c71d81251c6a085c30e8d728c5323ac3fb85290b9203ca0dfc1bf1c6115de82d8e368a9f103c647454b8ce638c20ffc2e103fd148e00e800101724452290cb6f0741147e00090c489b30c0411d44c98a42149c2e74205826a077e06b8e2c833f035c0698e2d1ae604d41db9142824b04940cf8e4504be1a520cfc41304b2008c11d8259003a049401280170046315c62a915b033e083428f8522833f009417a812504b2036c0118001088e0f747158e3d041a14342928e3b0ae613247204125803a38c4055c2631c8a00042098d00812f09b488a406d81820504034400580361a9a000c0051c6600043528d72800b02940558e3104b6390c0008d730162070435380411962006400d802b1c5e06f400282010cda186c0ef823d0469001628685131fee38ea000ce43015638c409280c11c5a05f40bf8e291c5638dc1708001040a153c3299013000a418c313806d0a1a20e2000c125018238b40618e330166029400080971c8a13740c1c59d086d04962bb80ab1c62059c0928e3b0a260edc5ba82611c6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34d24d2c6eb19d90a463758290816f1bac05b40298dd600a24d1c6eb1fc9264e7e3801e93073f1c17f801e8f270dcc3c9496b878e4182121c61d0485259e74e89d892cb156c850496383b213e24b0c5d11fd12526175829303d225224abc08b215d25362eb8fe89293439411590f1068d111e04a90e9008a11a21b5caf706d62c620cfc19f088d1c663758718888f1bac254822f088d250e1bd8462820b1bac085810492830d2c1bb49338316134a478c8f105ad249e2ad8cb4915f043c4574911821e23c469748ff826a04bc61048f18b9a1192475c10f08d113160d0848b098922e624c814a915f34bc2e68468914f158465a48919f763d942898fac9113043c23548558116158c12b4851821e11a42e682d688af157485041a98352115a424c1dd1f7503962af80e490733bd46018983182d0c7618e896506da255a41bc5d51c9e359a415ce5902ae3c82414c07b0001145e2af851690473f94234481580b21024869437988a200ec1bc480f8c02173c223c447088a00a2390c5c90e41203624087c68efb118408b43558d7a0d543be480599c237b238bcae916620dc45a4470d8e2e1c3441447d589662c1a3ddca6105351ec67ce8abf1eb11d960bb873d01fe1d923c5d01518711df601780c10276019a16ec0d9086d077616e81dc8ebf17342208443094a34ba3acc8c10f922c1423e8ba28eab05ec6d24533870a14ca239c6790b9202fa237c46f08e647744b1446f8eaa1d7c237875888e711f423989428ef7232452a409b8136394c0a88e4a828f051c88e476d83da0a5c8d68c2704ad1dae6c481391cd51da609b8d7e8ebb1da43dd885501f225ba38bc7170e1b1c343ae88368237409c08d475d862220520a6c14d0f6203fc3ae47678ece203c07d80f912d91d9e3dc873f01fe1d9a3b1c30d06122442393c92712651c8607985b68e1b0c2418288228dff0aac86546fb9d0e28e475e46f79122229a17dc30905f51a062e085b90b8e173430646198b9617042e385cd03a22a0c25b852a8bb7177c2ed8a0e880b05a434043d381ae1862130c169080907fe13081fe855b0f4c15646ef830232ba36cc55915a5090e2798242803f13cc00f46cf88021c8201bc0d9006d004606c80108d9302ec5f74179826605e235ec151152d03260ad80c880fb16ec2e185850a5e1074300901f00fa01c235dc0dd13e91ad68ba8c528d5b0ad48ea46a5818633e234ac017185d1a4609988f085ff107c17f409986a20262343c40f0ae51a163bd8228838f012c0e34681817a32a233fc04b005241740fc837f15cd016e206805a8cf7043408385b68cef14dc58e46758aba32d2339c61d010d16562b885948ce30a740d483468cdb179c28b821122a1196620880a5098d194e245846481e303a407884648c9f44bc32784648c8b326c6aa46418ac632d231ec5431fc118a62f384e90a2e44fc84e461d8ac6444230dc5d322dd186620980548c2f122c80645a587021c0a0cec0c503390b7616e8c110aea305a16ec56b0ae2303a0eecc15183615a460c418399de37b207bcf231daa04d46fd40378826060a003c1bd00ae08fc01b80730cda001c317861b0c320b7407b81dc8b27006c526409d8ae2027220fc41f0f2e11e4577457f8b4a1bfc5ab457788c20e4a2b9c4dd169d15b602686ba8a9f013423090270231152e7878ec5026a37522a4c2750419148e24585fe8a43083c2d044f998d213e20cec19d0d79147e2a18541165d146614e8346894305ac0cd4483826a196223fc13d1889101609d8aba873f03e407e882a872701342aa838e870b0d741d1433d8032008c08a43378046009c8d28385071d0c764a482e992820dcc4a142e585a64172170c76d05c203ec07f876285c31ed407c8966859b101c266839918b6120a158c30506222a4a14cc0df0c890a26201905e85070584022815e84e7012c023816284e315744e740c9819209be022808e84c746e416b425f857204aa102c5d7207a0b342e742038faa06d478e42018e3e271a001c003164608042a2853f17f508065918c0709e62c8c23f41f5804e08e20cfc10b033d07ae2ae81eb11fd077e28385cb05b1070e1c18468837f063c198419f83ea002a0bdc0250036044a0bbc17701f603f4406417790a203e44b5414d829a212407c8960829b03ec07e8804824b103483340ab910603e44d240a39326028c734813f1b3d028e09c81331b0d028614c833e813f15742b18432813b14d42ca409785d2291a037c0f50dc501ae7b482e11dd901861b283c1142d017e0c384c680bb304c1fe405584f241e2015c11712d10036062800c803b1dac367830d06221df200ac2e1056241d441c401184da32aa004c3ef1b4d000e37b8b170e4e2caa000c01d1c6219cc00e8e310a3e38a40048d73002a38b409a8003013e000405c8e33002238ec72189ad0a92143471e8cd7149100760018001014602aa00ac0d700010046001825f1c8a096c0508e308007000406b8003002238f400a8a768023147c7148009080a100c00840158a3e38a400080090812101c06b80119c8a005472040038a3e38a400080091ae60814001400b856a0b62001c055000638c42bf80111c66000405c80091ae6014c84d802b006600c40058e388007147c7148001001235cc102851f1c5200042bf801d00050156000851f1c5200760b581de8007) (ReplayFast.packedGroup 6 0x2bfc120c547036e14fc1c38a310e0e1f8a0dbc387036e090423d855903a607c44a385c909d611e42ee85371612263a29bc5eb17a911e64ef879b1fce11e42368b3115e51156490845488f709041c385a315fe14dc2738b1b087715d42a94241870e06dc1f28241163a15640f888b7128e172c8e743e58aba07a414b89ad211a095a120c2410a7e0e1c39d85f30bbe281a120c3e5036e10ec21382408877156c1c080e5235a042459643e58a7e06dc1c38b1d0ab23ff41b285ed07c90fa603d8c9287cb17cc6a3919e848314fc2a28387144e40ac5b741b787ca0fa40db83870dea253c57f853b08762c920dbc1b707d225120dbc3e907ca17540db8d6313cd06de1f483e508f617542ac9111070e09044f089df036e26aa23dc3e507d20e1c2d187170a6e11ea2d1c3870cee2c52120c2410b9235c40ea894688f7277421dc2a921ba10ec12043e9870e17ac2a2853f08f6253c4cb80210a8a14fc4cb876d0a7e202444685a312b201ec3d183b907d11e8e29f8f108b4714fc48f85df084e168a23dc53f0a8e0e1c23d8bb28e9b0e04476447b88f617ac0108b1c8e0f177c64c447b88f61db458e447b870e11ec21387070e7714fc1dc84810e761eac821874c8e0f0e1c7f3853f103e1dd4240870688f72c742ac853f07ca0e1c39881d313461fac3d183b908f621a447b904316891e8e1c38fe70f451fae1f285eb092a19e23d1c53f103e287c23d87070ee91db62ae876c8e2f277c4628b128b4743844c8441f86da1c5a1f2c41f07ca168a37ac9df0a76278a1f2c3870a7e0f942f6c47509021ed22d1cfe7070e1fac4ef43e58a7e0e1c1f28f110a7e151c1c38fe713f228c47f18d4703aa0d948d643e58a7e15147f38a26870f0e1c0408c570b460e1c2f5851f0aba2d944f343878b46315c2f585ed0a3e0f941c381f110190f962d185ed0dea0f944ec8be50be611b45818c2f119223343d18abd10810f962d185ed0bd6315c28f905515b60f9240bc1e713450f964f08895102e0f944eb480d8f9a3f0a37acc570b4617ac2f6851f0f4e0e1e46083870b46075440643878b46315c2f585ed0a3e13a47e1838706fe2514535824087cb01ec1f283c1078e39f44ed45ed8bda46bc0f885a318ae17b482a91af03aa1c0c1b285eb00421bd4406cd7112891bd644a88172086275a2f6c80d0dea11b42f68ad10b46276454588c916312b4656881a710192b462d18afd0b462b44460c5a313b1069e1f98ad9034e17ba406c8c10deb2fac2d1c5a30a8e20342a385a30de929ae2df8a6a8f4f2fbc61d90450e6b0dfc15b8b088b47168c0408b1c8b47315c58e870306ca13a476f85eb004233f42d184810e8e1e9c82187348b4746bc2ac870318f2159c2d191ae91930c344644b1d9936120458e4c9b9fce15145024c99890217ca649c0fb0001145e0f88516991f228444f4c798b42083c62ccc610a590e161c28ca71499315e20f82ba8b27164c3534c55894a002a625c0a9054930ce1be8e5c8b4707542d14c2f9516151c559499f808e012c0b245a39fc625e42f985a30aa5253e4a7853b22f5253e4a7853f133d2fbe0f88bee91db157c07288ed020e2cb2609c29321bd30460f981e300512fbe28381df17cf13ac2768b08931f263c2324b2d889a174c28185c90b8616f45964bd585fe17ca5bdcdf51d2204ec78e43d38702402433c40a194420f4c05044238856108c05b41cf852e3f1c2ae86011116073a4c9c60313252dd63d58c930fc116be3018964836f139c15585dd0fd616bc163846d036d2dbe2a28be68c7718ec1124b1b963614fc5ff4b498e0a105c73e4233804e08ca1a2c431169e03641a24b3188ca2c260888b0889cb13942324b2d838e11a2591c04f23452c6658c8481160d2c763cb85450f812c663ef85450f452c5e0c380b69613042401441af835e146257dc27b0b312bbe15a82eb02392ba60c790ea833f0ad464c819f030e3ffa4c6c311131928fe6b2855b169d279e58389d921b6294a464c331031623224e1caf909662bea3bdc10f0ef5232645884de8a83022c0b0451f8a3e150457e477b8ebe119228fcee913ce147c8614645835a191462c451f9636147c59642b18ef60ac44e1403180621b2a158c77b056228fa3bdc77b060a23244f34ae79db6380409a8f268eab1d548d941d183a208e24a5cb930dd523164a58e9d11892b6e2ef87590be52b4e33a8086836f10ec0db4ad1928a3a7445f4ac19346119255ec18f0d7d2aee0538cc6852b0a2c14a80b6952f07041124a938092094a53ec1ad02bd29e60d6810f02bd24b64968e7c94ef125423546258c4a3c52535c9a304124272068c2270446034435345338b921734299437582fe0dd45ef4823867a0b622a0c54116051bae37588228dfb1bac37e480f8dd6203a390c6eb0e41071e37581c68ebf1bac3af467b8dd619ea1e9c6eb07a5191637586448cff1bac33f463b8dd618ea19bc6eb066d16de37585b694c31bac8554a558dd632ca528c6eb15810156375805494931bac69c4a478dd62b9a432c6eb10c911563758454945b1bac8bc48b78dd622da36dc6eb0db523e637588f887a31bac1e847858dd61e12451c6eb11451f3637587cc815b1bac05645ef8dd617ba252c6eb094927d6375915a8e031bac38049eb8dd644124e6c6eb1a8526e6375905a851b1bac14649b78dd6)) (q (ReplayFast.packedGroup 6 0x227a1f9c01302160cec0d382ed21be06b41f9825102c10fce17690df035a0b542e38c5304a605820d3c01306760bb4145848f034e214219dc33b051712241f9801305160bac322875911520fd485044ed84d208aa0efc50703be13b4275810487e7004c33b80130516175c339888905fe075c175888d081e1e9a145c0130cee10bc0ebc28b0026075c19d83f305da069a0ebc4890516004c01085a7021e24440eb84648b4f004c010828b05fe0e24454896485170a2c009833b05da21441f9c5a7091d0cee009849314f21252145c28b00261224175885105fe22a485085d70c8a3294207859b147e0d1a145c01305d61914244885105fe028404387a684733294115401385d6004a0f3ca391b59075e2e28441009e249c1c6406b9f6a01ac4714145828a14b2041c5cd08822c2416c40138106004c434829d019e0d1a0d7c5e914a902860509170834f40f42ff85c108c20b5a0a3cc1911022a040a38bdc8027004c16a828b056e275411c401387e6069c041867d009e079c145808307e619f402781d703c206bc38c8429011e15941a990a10dca01c400990b106761f3a0ebc46105ae171c451878703ae428233ec083101a19f4231480d87e60a2c26e9023068114d63f685430fb911c61bd842e87e7020c29a8471092a1d644548927101a0fca238c4710a69203680b8b4e8f3b0f141f68362855b273c1568564848b09143ce4535810614d440641e783ce0dfc214428b8516020a29ac4950bd6020c1948535107110a645184288ee3086c3b88346906716fc1b147e19eaa04e476247a79252279a3cfc7cd0f411c3e38785110a263e4a387cf510a1e3d6a19ec33d1bb2143c6f0427581ee2afc2a54083810609d438783f305d643c416d470f84ea020c1758d1a887b3ce471081351dd90e3e026838e84eb020c13a821d0ee2352a13ac2eb087a07a40418ad9053e2a641148275216911c68678478887b0fcc04143e7804e0e8a19ec51119a1020e19e808307ce10f424987a711d510f6175903d161e17040d7804105a9020e19e82eb07ce020c24987e0810720cc4a4833d15320bac1f385ff207a433c5a185bf0b820b5416b81d503de078408a879f004a137423888670106061c38784ad087920ce175833d07ce123c24487e18f4e3e6221ec7e1106621fc5c0843d17b51f863f388410fc11e9e0db87a6867b0cf42f582ff092606dc475c2eb1f31236e012801b0229233e05380b1036523360ee85851fb1232620782dc8fab270c57c87d516211e7e1148549067d0916122879e918b14748c048c18822137a434c0410d4e044416d478788c20dec3c3480d885e1c6633e846308ca0dec08486f58dea1c62404c381085d1e6e2af8cb48a6b1e6c29a8d7d10122c0c59089d9160e2d54529479b8916122229ac2ed0bfe14d46be858510120bb46be879b08e2405c1d4903d0b820b5416b877108c22302404c28b23a51e6e6be82ed10ce0ea481e85c105aa0b5c0f784611182401485146d790d22e8229acd7d16862f045d98765175513c62e584ef09e210a658482d6867b0cf4236848905fd0cf62148b0505d60cf42148493101a202429a85ed8a862eb229acb6122122eb219ec42909260bac4068b870fda220c07d8e91067a17b454c823888530bb421486d7219e16145908f9d05da433c5a18afd0a6a2bfa122c79b048a1e6236bc6d7085123067c488958ad215ac5db46d785da35f45a18585112a1b5c2a1853d174d1b5e7ce86d7116f15a45d348af8a7a1f5a44ac58516b2150c8e28f9c88532c0c5af8d7d16862ecc2148baa911b0b745f6834690d347dc5e04867816a43b2420ccad0fb120360ee880c90732ac44208bba8f4f2c9c60b88390a7a1e9c4048c0e8adb01342b6802502291a0680b8bec8b531a0416d44f789ee16a4229484197722d0c6be85fb0b8240740ea8833975232b45d8428d851a2a3405b47878dea0b5a1cfc833073e1e1a418c12b12d11ede086810714911d962ba8a8882ef1d940bb87b6901b16147cd47d18bae44423afc559239e22da0fbc75f11d503be0f881f681cf04ac86280ef11b502fe05f8be701cd1e3640687d10f1a2b0a1adc3a706b6118a37ac5cd0de91f362f5851e8c33180c56945b98b7218620fbc7cd03ed1bbe06b86ee90470094467481f89d630ca164c44105910a1e302828704ad12d60ba84b4902f0edc520433780320cda14cc13f05311ad667186b4901b20c439c819710cd202617584e903e2475c61d8681809a3252145c2eb21ca0444577829315061a02110c20b051608823f5cfab1c0a0ec47d247ab84ae0a2c11d47078b9a0b3c3834681823a07a411086a7014e1a023d2ce7d16920f5a3d1c4b70a591e461b8836f0f491cee49182228e2f07840f782d3158117d62fa851e8e0f0b2437a45f5836e17d40db848121861dca37ac2b71612070c451467d85d6173422185f188821c622edc1b70bb617c20fbc10f115e11a40fb88168cef0bac32245f3933e0946128902c81e303c409545ed85d6175c577861902390f4e2af83d28bbf16fc2e491948b4716fc16189a28a773b2c09c8dec88af180c22b41eb811207aa29bc7910cf911ee5c884b3173911e614f822b0452161c13a833e870f11e40f781e1070d11e616a82db0216228a1c3c10511460b5a120c2b7104506de1c3853b048206dc5814387870e) (ReplayFast.packedGroup 6 0x2540f483cc812b02342eb82d50b8e17047e385cd03a1023604a808d070e040c13181031686004c18f82391b5e0b5c08e82010d56314c2b2903d0b7e16f41fa879c85af46e4081c2390b0a004c2ed831f020508e604a80130b1602342ed88d7089e0b5408e82d7021e348434a831f13ce0bfc24984531b5e08e2227c08d070e113c2c5808d0026043c17f8493063e08047bc4453863e007404b8fb4889f0234872801b0b8e175c0b1860b234d10ae05a89ba88533eec7d683b71c0d0ab61568aa315bd0f3e288850f1ebd0d8e27788330a510cae53a8c0b21b628aa188c459089e114a16eca6f15920c1451242db814e02a42c642d18bb62ad2100c20114c90ae600d8027101e0f6215bc5e30c21080610083110e3e290a158c939098d0ab65c4899b17090a9e29f854516e109a6001884884bf1bdc110826906e21162122c24504be2dda134c8d708ea0882113c22b04d2089a152c5db03ba305456b88751465097e1b68371169509161b78371166908e629d8f78846f06440c78ac6840b1f4c0c9878e811b0a940464097812e14d2051c51f152227941868b2e811b023404ac2b5023a1ab2046c08d046e0b5c2e085fd046e0b5c046809500260c7c12f80a3040908de046809500260c7c11b8b4303e216a48d68fc30bb6161446b81dd05fe3eda11bc09511b60e3c4f3809511b602340c14205803a0bfc7bc4183949a0a2a084cfa11c020ef47da40bf8bb6235a046c0bf09ba023205fc10905b60b5c2e685c70b82172c10280be8213025405f8b430ada02340848427017e162c31b8b4300260c7c11b82b10306091211bc0bf0b1618dc5a1809500260c7c11b81830f8a1f0411c81d5167d08e64598e9b0f6908de5a18637002614da110ca5d04071c6c2b74109817e162c31b8b430026025418f903d0b820b540ea81ef022a00941d383cf063e14dc3f581830f8214e45ba87b48207235c0ee8f7c817f025424940978a8e15143ed40958bae025408e81e921ca17342e385c1056e044427682210c19025604a88f1012a004c0848111017e118c04b8103071a24b41a985ff0bb60c7c46b82bd1eed051e2ed87c882071cd469040bf8b9a17c204bc37b0de902560468013063e122c04a82d7057204ac2ed88d709361f2204ac08d09ba02342458013063e02542ed88d7012e1aac8a74097802602342ed831f0c6e235c0c1873f0e9e279c21387dd15e21eb204ac08d08c211740888109012a07c405f8fc314920b54451809709ae1c1204bc3c52321025604686370212122c00989e7012e075425282ad0bb60c7c0a38bbf0bda025485986f6812f023424589e70bb62efc2f68afb045502560c187c8811b004c2ed808d023a170415a8095020617f404b4103891e0256046811d0b8e173415a85c10a32268415b90e5161202542e6832a812b0234872811d056e2c24230811d0b8e07a42e682b50b8214644d085cb05ba08aa046c6ad011a025400985db0bfe025e727831f1ef2155c1014095891e02363568013036a02542ff808d05ae171c15382b906c604ac081408d8222025c04680a7046d025e088810905a202542ff8013036a36bc316823903c212944d18943012e10a211ccdaf0bae08e204bc9210252025a214c5db055f1e0c3bc82af06c5025604a84f105ad0d8e2ed801d05f21e0a04ac51d03de0b441b18095085602321b1c4610a3a07840f7842913460b4400981b50bae36bc3168ca5092a221c81e85e7124216f434283c506c602d434e83d88c5b0c7c35586dd0f9e1b940a9870c8a6f007438c867c8a3b0b54278c5c1207a1252168c6ad054a1cbc0f081ef08520b440f081ef13460cae238846285a31cbc0f081ef085200944d181f1002606d419582d1059225a404a851d1ad623e425642d18e5e07c40f081ef0852268c2eb846105a216ec2de84f10c121e742b244f18bce1252168c4610e5e0b4400981f103c207bc195872d0852268c0ea831f036a175c27885370d56060c1ae8e7b1cfa230c65f862d1c063e8c1d88fa88a6f1bdc29b8719203113c62eb84f10c890cae19584288e5f175c16a85cd0b8e17040e84333803a176c3a7873f0fda1f4c3c7819306651cb618f81b5079f0ac40c1879685bb10bc46483cf05b914662eb8519014e183238cc5370a721bda081c2d70b82173448585d712d2146405381028d2b1a5409542a581a61462052c0b1014a0a9237dd10f0601147600e831f036a1474723872d0e5e1cf431e873889db13b4068469da3ca12a233ecdf91e4204d4769467788f62eda322c2070b9d0f3e1e783628be7239c5e145a7950a28ec86d8c1a8a3b1d0c3a2874b0e9226343a8451980821a9c01f82da8937201476544899202150c4864147828e28da240c1690db90fce7b68ec91e96189463743e989be0364652841108650cee230899c85db20fc5758af70f420fa446542eb893e38720dcc6fb027606e2079c5a108561a74079428b925214748c388c4848f2ca423b848110a5075e24d81a791be11dc3a7401380260bac0d3877105b5004e17581a70026042c87885190d4d069e009828b06760bb40d383f3091e06b40af801303ae0a2c19d81a705da0fcc247810b09120b446aa90df04d6091c81e85bb064e0dd4629448985da437c0d682d50b8e314c4e8816087e71e1c42841a780260cec17681a707e6437c0d682db0be6))) (q (q (ReplayFast.packedGroup 6 0x180c0058241135a32d42cf8224801726b4123800b0c75041610e81e681df180c00385d71f8e004c361800701de160c11a80272066023468f909d0bb246bc2b385db05de2f0c0d285db15120b5c30840ef800e175c6b182b500261b0c2968fff01660f9c005c0b10469001e04682ef0bb62efc009808d05de002c0c180130016023417780070bb6077446b90470549001e0038013011a0bbc2ed800b11ae02040c1818901de41a415b88a481df15ac834890880170234177811103d2001c0f8800b056a180c2eb81df01de08bc052810481df001c0f8811103be07c407782b5066e2cca0ffcb2715d60f1c58541e9800e07c407782b50a2e3f0c04091a51665044604682ef0bb607a460c811103ba30540fac4e70aa507a615a8013011a0bbc088830106063b8c1524111800e07c400582b50026145c7e18081009a2674361837f21e6044422f919b0a5a02a43538230835f004c04682ef05a1069e00581ef056a004c51683251ffe02444c441a58bb62eb20cfca830f4506262ed89d321b6293a0c1c5db150e2b940a2cfdf1479047611b886f10d904463688ffe8217042c0a081371b41042e6e081391d6904264138783037e293a081c5bf08d1020e18887dc80632e2c42989fd154a2ba43dc4007811a0bbc009808302060ad42278013010602341778103056a001c2ed81dd0b0a053c001811d09960b4c08581a50df63d1c79e8eef0062389c171821f0d4e398c7b983250c2a09a2052c5e917c5001e04682ef0106000c00985db0b0a040c0ee82b5014a389c171821f043a085c7318f7300163d1c7b586fb007e06f40038eef0d4e07fc1928268814b004c041808d05de040c15a85db030607742c28003014a3f240848333089e11841104109876a130c7e840a58bb607742c283b1078a3f4204acb93035d020e0468083043a02546d78083821207a404a810903d2029404185d7021e0e3c1c480270ac6022c14386088213029404682ef0026175c2ed8111014a175c30181088223235c18f86ab021307d430440a581060234177801303ee02940f4810900160c7c4f385db0289042604181f7011a0bbc00985db0312020c009808d014a176c16781e903ee0bbc2eb8603033e08bc0828493160a0a2c207901f06ba285c2938bdf0529029604181f7023a023417780130bae176c08880a5063e279c46b86ab06f6069c13f8108814b004c2ed808d05de0bfc052427f89ba18240b283f90ac9044604180130bb607dc04682ef0222062618f89e7028b235c21641118106023416780130bb6047417786fb034a044419581890f3e0bfc0a241898bb60dec0d38145803e18946038acf04fe2402088c5db08da029600f890106c613b2041c11103d2020c04ac00b0b720b62041c0a5010631845418144810702540528461011a0b3c08881e9002608bc0418bdf1ffd04460528c270026025408e85d70222062423284dd03ea1f44316860883eb0fd42b24189814a3184046801305a61b0c1c340a58026023417784750306047404a811108c611a426e84d7059e02940c481f5063e235c15341f58bae07d21b1cd57159d06260468637059e0b4c17780130bae103c0fa831f11ae1aac0c484c9052b0a5411241f59ffe18745ef41118b7e17242208a4d0bbe104c29440a5811a0bbc23a80130306029418f88d7054e07d452640a5812a023416782d30026175c30181110c1211742b283ed1ffe1b440528225041213241b18b0885af2fc456e4247816a08d2118c3510026175c301841f09920e8c1188c4b0449060e5958a91165e27948de8b2681470824112409588ea023417780130306114c1c48c2707ea02540f483370f550256051837b048e025418f849305ae3ed2229c01303060c7c04682ef08ea114c05141a7834e11dc5bb8b870c7a2a9216bc2d70911091e123847717162a9452d818f11a10dee04b837a83070ad40c1844f889e002a16bc2d709db301c8348ace8307004c04682ef08ea028c46d82210926060a263c1351bf90b5e2a182d6894b21dc0df8ace88eb023417785f488a70254216c49305fe04221c3c225002214b2041c08312862c221bdc7e90fba441c3ee83710f71028e3cf80a3107e06fc548411d811a0bbc08e849506f50816102873e86f7000c3ac83338bb6233208ec08d023a087410b8daf05b2291465b41e79b5e002a08ec08d05de04741c38332837306e40f38d94866702341778495085e004c1bd831f011a0bbc08e85db11ae1aac4a6871706650dee04682ef092a04741bd842e883f2c2462a437b856a180c04680130e2e2534005811106f62c241048225065702947ff4111811a1c5c00582b50026175c0888209083d047604682ef002610b418f89e70bb60cac46b85a70a860472216c2b5085a113e0f486b6885b02341778013092e10bc2eb86730016236c11081830f3e1f3441f8a91165e279411b90ea883f180c23185bf1ffe02cc368853286670c7c0da85db0666235c38382d90eb218dc5734387892a1dea16bc883037e2b82153c2a70fd50b562168040854f0a9c6fe83b71f3d0a9e1de83af1bfd098e3ca87930f31097e12282a70a7e107a11cc17d0c9d04460888a46820716142ed831f0205088646d838e812b1c34110809504bd07465e783fc823b125c7278fb48207235c134409581f60072046c5d7011a02546b186ac812b) (ReplayFast.packedGroup 6 0x3c3c00b8dd50a8e14dc787851f09ba03240d98cf119e6230c65089208193053c29b8f0f09ba005c6788cf302663be48398f4f1de6032472a80171baa00b405d851f200610dc7ab840d0a7d04ce29b8f0f002e152c6ea40178a6e3c3c0e080171b5e040e26e810314ee125a081c4dd091e040c81e40179eaa14dc787851f1b5e1a9c74480170266049a064c0c907f233c467986088193059c29b8f0f0192056c744851f19e233cc1718dd5027e00bc7aa86871ea210c4217840d082632947a98f5b1eb23d2428786a482cf14dc78780c902b63a246788cf309ba182c3048f55031204fc6ea803d04a6088a064c5371e1e147c1718dd5019206cc26e8f550fc204fc2a88e8881930b8c6ea8053184e3d3c29b8f0f19e6059c0c0817f02fa3be47ab8f4d1d8a01d40988e89197a03247a483df07de030c12e8f53069a100c31c82888aa301140ad86c10026406a2a5ce89026204b476245479eaa1f8409f86571d11049e0938ec48a6f14dc6ea85471d8a04bc6d78e888a8f14dc6ea851f170604aa068c04301a2086c251453f894a3d4a29dc007023114de031818b02763a2431b854a8a6b05a477c4533876e3d62293c3bd1eb1147e06980d9045114766448c870c11018627180608a3316147ce4481830a32fa1afc5e709250bf624087ce82c7150404582fd000e1464012801b06fa285c26e835f228e058a28cc2fd011615842e984210c1222ac47742fd8a320bf4195451980420f3464e4159866a0562037c06f186a409228bd08104f632ec42a45119302182202dc3eb1fe6016c2178a7107122e4c89b8ff089fb176c3b344f18bca178451e44ef843217fa276c03d0993274430444a5869a0f841448acb00fd11d67e38bde88bb104458b445b88c2262a00cc01908b5115e1ca8457042a086c3878f431eb227147ce44579bf6143c6fc44538bb628ea227c499097d10b60c389b8883f114c22b8a8b089e2bf421686d903aa107a216c42d160e2bfc581857103ea2c02227c44f08ae2a2c58085db160a2b54181842d15fe2c1c2ba8d4f0c21115e580842d15fe2c1c2ba8d4f10c62762229c007128910b6229842d160e159c6be8a8b10ea2762216c42d08a7176c582442d960235f45458b07085a2c0c8de89d8885b10b457e8007128a33d4227c967117d10b65838d7d1516179c003894509d214ac4ec81fb1d3d107e6b889d887cf46fc23542f39be637dc24f8db28273001c1794137826e04e46e5436986d20ebc1de8dc487cb071400381f887a3186c1e6c5c314950e3e0ec838e874b0c7c038438f800e2492023c04719863d121c3c0c304b6205a1bdc02f19f1095684f868d080e2044362418984aa062209ec8f51abe0dec348813d1b310dee6af87691b05042e0858ae686d721bc3df43699e560edc6e143638c060c7c10086aa86bb39ec38e4341a28a2d3a199c6990ed604fc0998da0865745145f6400587520e9c0548004862f0b5c1d34305879a1cea17ec29303da215217cc1770eba15c417040938e9e1eb408b8767012620a439f42ef915e1e62176c18f10b10b762b88c0485b307648fd4061a20e01842a841d183a210ba16bc17b01310abe0bd82c883bf077c15742cf86e2254a15bc9c918c20ff2117c22f00510ace88384fd21ea25e40ec8904855f10fc34e42a7809607e2152c87312f10a5605880b30b1d0a4605e8c8c851b447c1934287a1060d0213fc865144109f62dd8cc484e73eac28d8f6284d3012c624811284c71ea43d9836d0f3109463c88262848f119427286a308c509062208942846f18047fc86b08463105c3aa42218ba220da0a6c14f029907de069886a83e3329c73d41ef85220f4419f41e982623ae20f3c5c90f6e11a20f0c1ad21f1077e0c28704837f0a4c43d41af8c12170c4a341a788f615c436b41959786298c4c68a0c831b02141d2418984e6469a0c1c04704a105162ae828c8223172c390410f9e1a3b0c09a8dd28213036421840ef8c06190205fc42709290296122836a812b008c4a5408d860a22b2041cc1f062d002e2b88596800f002c041800719fa0f92005c00b000e2474041c0130106002c04682ef017d020e041801300160c7c00380950aba03ba04ac5db011a0bbc5e1808d05de002c2ed81af0106004c18f8007012a02940a780ef0ab604244f686df137e1b8451588a5146e0cc40c68195065e2a2417c8d0f04fa15e415983c721120bf2084d0db011a002c17781058bb6298a077c5d721423d144458070814b02540d7808d05de176c05281bf1041029604682ef0016176c00983690211025604682ef0bb6002c00982ae81070234177800b0bb606bc04a81af011a0bbc00585db010629b47ef8a22810706bc009808d05de002c2ed88d72072023417785db0106436c3bc4083835e004c04682ef0016176c46b8082812b05145434083a0721e0a018c2dd136a272a005c00b08ae001a005c2b5000e002c01881f10ebd00c600580ef056a180c003808d05de175c2d78031021e07dc05281a68063001c00585d70c06004c04682ef01de260c2ed8c0317fa28ac6058acf0aea21d2005c0ef000e0234082803103e215640e9800a80630234003810501de004c15a860305de175c2d7811103aa0b4c0f081ef1dba0f1401880950dd500c62ed82ed07120a2c122846d0bb600c4041831106c61292088c00701de)) (q (ReplayFast.packedGroup 6 0x445a04cc0671ea601cc7a8834f08021a3c26b80758d36019c7a9851f082210c41ef844f079501ce016841b09ae0e8c63a8099219e1232033c9c900ea3c3c03381bb00e502ee24c83dc80eb00b40338075020502461d78f58811f1b1432a8697192101d603389c9081a0902033c02d01763954033803d012201d47a783f104a501d6047814f01220d6420a8ef900ea3d5c0ba802d1d12037c05d8e551eaa005c622864305be052c24c83ef07a9023e05d8e5500ce00f428f808e812302ec72a8067007a147c048808f87de023a048c0751eae3d547a88067005a3a2477c80df002e053c048823280cf01d47ab8ef9017639547aa83c10a3e33c46798dd500ce030c7a4840d07de27247a883b501da053c0648ca5185103b60168e89002e309c2ed8f4f08a2059c55c407580ea02ec1f78e5480eb01d400d91b280eb2db47a78417005a3a2477c80df017639547aa80170a3e023c0a78c450c860b7c03a8f0f07b2208c24c814b02e2049a03ac02d1d123d5477c80df002e31143238075030a03c205dcef901763c3c0768f57005a3a240ab8f5501be05a4078818500ea191c23f81231e9e19847f99093117101d6331807481773d540168e89002e056c6ea80bb13923d441da86c91df2055414c8173022a3d3a0adcf55005a3a2400b815b1e9e3d6422885ff08d606dc3dc40ed878209b40168e891eaa005c05e816f02ae13340cd815b0cc63d3c8688ab901d909b66ea80bb00cf3d4c7aa802d1d12375400b806707d611ac7a783bb08a21e52033c4b11eaa00b47448dd5005e005c03386210d1a427c0bc8ec5146a3d3c55c8f512002476c2544255876e31847a8425386a60a14800424187d601cc2b98f0e82e700b4744815501be188416f814b0a3e05d40b98f571e9a105c4f541bb87de06ec72a86310c66191c3328ef9017a00b474481570482005c373870a8483005c26584d7033605bc7ab40739ea2062c0168e89002e3be406f815102d201cc6ea802f01820904331866121fe424c034814b022a439a120c18b1ea201cc6ea80c1005a3a2477c816902a2103400b851f120e066a039cef9081a00b428f8a8f08623d5c0398e55007a057c0474123805a3a240a880df002e3d540918c451baa08ce0ad8f4e837700b474483df07de32e472a40758a3e103403a89cd1e9101d60168e8901be05a432d814b0932147c53081bb1eb601d480f8f5080eb05a403a8059081200320ddc01704da09e47a480e91e99056e1a9804306cd048e0168e89018219bc14c8f571e9e31ac7f98f5109320ed413040f182d200b474480df1d8a03c46ea80c10d760a6432d8f4f0296045624c8ff281e300b47628e8901be005c0e08f4f188a190c84f8a1c81db27247a840e9818a1c92071c0dd09721b12039c02d1d1200d4039840700b2132c00b80df02ea05540648f5509ba3c3c05e84051916313c330823d04b2424c0a5864b09320bd411983da819300b474480df080e005c25a84991fe63d3c048cab920d6311201cc07f1ea900b601c8f4f005a3d5420f807f87723d62022c03300d900e60168f550072005c6308f51184e395451a8f530382094c6ea402d808a01fc0168f4f009a11841a88c23132a157c15b402d8a3e032453d8dd500fe395401680bb09ba135c7878f5701223d4c77c8153094902464e4804480ff147c01c8cf119e641447f4826e808b01147a78039184e3954230804d0192135c7ab84dd1e1e005c19d811507d63be40768f5302a6127c39b40458192137478784d71eae147c53d8dd501823d4400b83b1006601a4310825502b500e601c8e5519e233cc30580391caa011428f809119e233cc1278608807f07046ea4039837600e47a7814f01923be4243801702e2136c7ab8c390c9a424c0718499093e3fcc7a94039807202ec05e8dd521e23c3a01cc0c900723d5403f8ec51b5e053c26580171baa1374787803f094101fe01c8f550192053c26580170a3e03a48898f5714f6375426e8f0f02de066c01fc2410cc500e623680391d8a01fc6ea80f1007d01fe77c80c90996005c1dd86c90c4e199420286571e1d00e60648039029e0d2c3498633024601fc7a883df07c2342c7a9434b802e100a091c34b075a00e4265801719e22ae41ce8399153e3d5c28684091ea6136c7ad8f0f09421984317807f07be1622007c68d213e0e640078122890f195c762403f81d200fc29d4241a1fe44d47ac40c9848203242bf8f5484830324247415b8c6e3b12064c51f0192056c1208c5f113a3d5c14d8daf21ce1f52166d1570f790906064851f081a10c20b3cc5b090d056e064851f18be118421884131eb217fc296870f036e2ed2064c0c902b63d446308cf119e6118c2df85cd1a11056e06482411eaa059c0ad8f4e82cf059c78780c91eaa112c00b83eb1ea60d3c29f81c11baa0ed416684811ead14fe1f58f5301923d547628133002e2a7c29bc6930807404c1a4cc391df1059e0648cf302ce0fd465a4253876a062633386c882cf3d5400b8f4f1fea3fe432b8f571df23b143c58ab881930f7c225801719e636bc2308dd51e9e00cc06481671ea2439c4a0868b0c561b240348e55018632f47a44167881e249c5f640c99e9e36bc6ea80c91e1d056e5268f51027f0eb420f413387663d62064c527018200cc00b80690c4619a44a083771ea20d2452640178a6e) (ReplayFast.packedGroup 6 0x2de2036c06d1149024e6b8875a80ef179c0d04041825a43241a1403f9f5e3db47008fa71ec210041c3402d8ab200b42e98f44805b010403b809f007e00b424584de805b1564074894701a2109c01680991e5a03740808093008201dc00380ed083e0edc6c78d850a26039a04cc09f0ab203a44a3803f005a027c0688093084e3cb401f80dd0202107c1db8099059a1f0c2898dda8133034403b80410126109c7968103013203d4358815f000e053442b4099813e03442ac80e9013203d4213838b012601dc2e9813d12d2001c2fb911117190376080842701a23cb404f8093008201dc265803f01e2131406e810301c6107a081d0270255038e0dc82cd0f861f147ea8f371dd60e5c0b7872301c503768138f2d1d5204ac06e403f884e156401f41018ab2027c2138101007f27bc245803e820315641e2809310fa3982078c0d10082109c03b800701db153c26f40e98ba6170c86640e797622e441e38b3c81bf04ec0f440dd83720b32068c559185903261db83bd1f79031e3ab8d710edd03061b6841e813f109c04f82bd01261564213895b1126398205ec3b7083d027e03b804109be124c2ac8093036e1a7c65a409992261412049c2d5038246b2048cbbd10bd010626b85590cd6010401085ff1bc627bc10c80908083109c8ec866b09ae01042ac842700ee174c0c3829500e20fa42d040418892109c3b685590132135c00391d900ee46bc38189ef0bb619ac0c38071027232d408d804105fe2dec04940998ab2074c36c81ed1015024614a85a0811f25e42ba89a680ff0fcc6f340778ab2109c4ad85590ba6182403b832309fe168203bc5d30ab23d1421384250a2101d638787b080e73dbc7b38ee71e6a3eac38a8e1680db0e3c51540618ad60182034c63723b6039a033c17f119e2ce4342405981f603e448b403b82c20a0c066803a80a7031c0b0404785c60582022c027003607e201fc5e7237643da01cc4e7087500be1788b0e805b161c13b8520802f1774278400f883e003c7a780170a4e3752007cc61001d005e01c8f0f005a005c4e08102802f003c630802d1d123d547a784511eb217fc1dc846b036e2bda007c0391e1e04b400780671ea63d4400b864d0d361b3c0178f57093e3be2017c0391e1e147c0c086fd1ea2019c7a9834f08023b14017803f0741005e7628017069100be00b8536801f00b47448ec501ba019c7a98f51080200e478780170a3e33c41ef800f1e9e0f8472a802f21ce023c7ab841109b6269421a9007008e2f42017c039062a3c3a007cf51001e00bc72a403d89b62272017c0391e1e00bc4e08dd4805f019c7a980170a660622007cec507be019c7a98f51080200e4787802d1d12005c6788cf31df205c401e8f490382375401780c3001e3d5426e8ef3085d003e1da8069001e188201ec049099100ee1fc809f1fb900e601d80671ea600f47a7834d007200b47448ef9093e1af432e82f705120f841b68e5504c2014a01dc02d1d1200f47a7803b0072019c7a980171df2037c0a8849f008a0402029c2e31ba9011635786bc807f1c3c7ac403d807a07046ea82551eb100f677c803900ce3d4c0168e89093e098401f403980ce3d4c7ab803908023d4401e8c6b1e9d00f67ab807300ce3d4c01c84011ea200f47aa802d1d1201146ea802f00da188c3348451069a0ddc1e182611df101167ab807300ce3d4c01c84011ea231ac7a78045030a29340128128808b00b47448f5508a2019c7a980171d8a037417180451ca900f67aa8c6b00fe3d3a01cc0731eaa00e47ab803d01323d3a01ec0731eaa01fc01cc0391eb601d47a6816d00e63d540338f5300ee00b474480591baa00bc060806d00a6188c313825d0c5e19947a4803d1caa3be41248151053222847a7405980ea3d340398f5500ce3d4c0168e89017a0164048825d1e92086c79f8ef901be05440e08f591e9e13d41a6847f06f21a2c324405980e63d5c02c8f511eaa00b47448c6b149a3d3c23384510dd102f66788cf3017a031472a84ed1e91024601c8f5b00ea3d340168e890122054477c409182da019c7a980770c7e197c00b8c4f01d2132c01b8f48807b05b40168e89002e055c4fd80e9033208f47a48329002100e603a8f4d02da01cc7aa8f5700ce3d4c03b802d1d12005c2b3826500723d3c01e8e55006a02f40ab80c900a631ac7a88059069e205468184570cbe03a47a4405380a60242064c0391e9e01cc7aa8f57013331ac0998f508123414c036403d80723d3c7ab851f19e233cc20888a1013e182201cc0731eaa00b4744836508a200f401c846b0dd100e60398038808b0f840fe403d80e63d5403f80671ea601dc0398f5500ea3d340b68265008a37540168e8908a20d9404880bd018a39547a4803d13a23d6410d8f3f0a1611ac553409180ce3d4c03b816d04ca01146ea834d005a3a24228803b002e435468186890cbe0ddc1ef83e11caa00f4384814f01d241ec7a4404580a60eec0609053008901d67ab851f030e10444dc407380ea3d5c0398f51013202447a740999eae147c03a80731ea203442998dd480eb3d5c0338f5300e63d441a7840101320e6c26b8075018203147a4803708ad01d620880671ea601cc7a88401069e135c03a86610c9a00b4744805900ee005c28f853521c609640648ec501ba048422e8f4d1df20c2c87e40c9830a)))) (q (q (q (ReplayFast.packedGroup 6 0x79c0288c4083cf0ebc1db8c3c835f31c463383b7183904ee10a821f035e16c42da852f0ba6174409d8d30835f03642c94027847a079c12c841f0ba616d42d885d10baa009c0d78d45077a0ee46208d53042a12342978003084e097a12cc1e71ab2009e1338a4d004e08d2129c4931acd079e20f81e7076e0ec40d78d4c83cf079c10ccc4d03e7087c69841e7883e0ecc1d7839500f2174c2da85b10ba217542eb80d9035e30f46738d49042a123453d84dd0a5e33dc6418165199a144c0ab87f8835f099c2ea8337046904ee00181b7176a167467d412d8a26077a070c12d077a0382096c12d187a04ec6414119823215d42b48c0882df2fe445b8bfa82330b7460041099862310428d8c5081c3309447f8c2a815f178427080af10ea42ec18688d9066244b4070857d0af604bc126410181f20b2a078c2e314f60592073d1890201037e09c822a8197176c5b040839fa63f5c24f8f06802300440168cbf0022061c05980e70ba6020c40f88ef0d05020e01685590862042448a405d867a046201fc1df002b096444840118ba600443008683007e15640f38011005a05bc2474011807e0a7c008831f0ab2079c0168b65091d0046065855901ce0f1402e81d3007e0a3c10681e705420a7c078802d091e1cc4353801103e6005431b90c501ca248200ac083035e19dc13a8ec70432142c23081b9002a037c7e641af9c2a3b9409a8f32819700fc14f82a10ab2079c0658219207a16f40d741f39f5a3ea412c8676835f00b48a2848f1dbe10c2065c02d0ab2142c8a28cc9091d01762ac85d3035e1564354803f0ab2079c10c903d0b7a00b402e8edf091d017601f821b0ab2074c14780e7041a0a7c07885eb005a13cc2c880cb17d20c7c100805c83cf13bc6f14015867a19dc6c98ddd1b9200546d5405d872a079c008842904b219dc02e41e78faa094a074c45b1061020e5b2801c80bb380c1db8fb8807f00fc2ac85a10826318438180e8807f017446e803f00ba00b41f5848f0ab2074c07887311346020c234405d8ab2333c0f985090a0600fc2d080f1005a123c8a081e700ba21aa0f9c5590b42104c01681f3130a163a0f9c03f005a0e04247403f8ab2168401689ef0bf216fc8a0803f10d619e42bf403f8ab216844f7802d228240342ff8de30422104c472821d0bf216f48b98a35098600fc0f9886b06fa28b410042539cb6380c2a68fb8807f00fc7da40f181e2174c6b1416f889a1c7414d40c590ea4554205830d05520cbc1988d71205203140b7825283bf1f0c0ef8aaf000e25dc1308a0683bf001c3e18189140e09944bb900d08da0bc412e8bb304da2e7426a84cf23da2ec42c287810cee2d6c44a81df1da909b60c48007201a1f0c2458b5b12ee03f41638265800e25dc1548a0684c309845ce82a9058e47b407a8b5b0bb613145da4261a1f6107a12ec2f1014109661e7827284ab3ee42668f2883ef001c0c1c5db12f9032e0c180cb2122142a0cdc5590a0a00b410d81f68203066c080400d83360032129c19b20f909360cd87108483066c82c4233a216297a102c3d3005a12520ffc2e906de0b3a0fec47722d907e60ec88e083df076418841ed81f21f220f4c5db172d071e17285d5038d079617282d30df107461f58994838b0ef420f4131800e25e208ccddf1c2e146c71340c9849a0f92048c539083d01f60528c8280f703d46b4404b80960b4c08b8461043a01ec3ac88a880f70b4c048404b80fa0b4c08b80190096268c23180c900f501f6169802d043a01f4048c50101210326169811702f600b482a8211149a14b42098ccb086501f6108807c812332d408b407b85a6045c0f680190096268c08c8447005a05ec10e846d0efa0c5c3d283db02620aec5da80910a7a243460b8be116a2220c1e3807b019235ea048c2d3023211b408b804b03da0aec01680191346111c2c281dd0122398a098cb0305762ed459381ff21dd046616981170032012c4d18679084e36bc108807d05a6012c26e842122d606ec0fc81310046046401d8cb4837719042a0811680fb16ec2e1869f00fa06dc29581dd1351020e1c0855f0e9a207c382808283670fec0b0419b8bb61c4c36980070335068e07a84c483371b34629419981f61d6a050c0a103323c4c18d83191a96035c0d9861917d207bc211848f0712103c8068e4f1f063e3420f83af1f3106660508f13063617ba0c2cdaf038211a2050c0a1030906262ed8bb4830b1b0c18241818c060e920bfc8471536064c5a34175811607420a0c1c504ad047608e8204826f10f409b814082e7068c1a1417198fa31fc304416d894e2f0a0b4c5db11d1059e20d86b882b7029c89041419b5a050475e415588fa29ca02cc75300b2206407e87fc82a30fd4217414d85ae0e8a0a5d0f108d104ce541822482631be469e40eb804603ac599412d9d6e370c0988e7e824f31a427d412381fa387a090cd7d063d040e3a3855d0206046e13e81a0820715742e88fc7084e13cc20f87910712349c41d82e315e90406186912d06620a04080409f86d2027a01ec0d700790406154887522aa35c4814840b02de41f2078c1e5096e33d2076c4dd065503a61d584c309d645ca073c5e7207a1564381866d06a218a2071cc1b06122b82046c8a5011a22ea06ecc4d1ab20ec46a640d1873e1ffa04fcf351e5e0ec46e54099866a) (ReplayFast.packedGroup 6 0x5f40ae4027881e0532005c027001500be30c842e804f04ec0f48027005e0f7c5c78175802210ba09dcb9903d235f412e81df013a2e52013c02703d20bc4609802f07be19c40f0402f805e2cdc0f48027035a471c00081e9004e04ec1219021171d04ee0d682f11aaa0a1c1ba80af84fa17ea01cd16b0b7617ea017c1e9005e000401380390ce62cda01cc1e9004e2cdc3a68d7d05e219c409d817512c22e645c780af17b600e45eb40af9732004c057818d22d2285453382a921b106365cc847b03f232b20bac0270b8a1bc45cc84bf0b0a1a9c45e81a7135104ee2fd85bb110d02be057891a80172aa4003800b12e102be86d892a801702bc3de800b032e132c09d82d903b235c488589f302ea1afc50c4175804e18644d940af8f7a002c0cb8b9921d61ef40058197027607a435f80ae82e314f420f400b82762e640f4817102ea0634508848b083e27bc005418d82ea05c45cc81e9031a06bc0d190ba835f07a45e28bc7002246245e5418d973205d40b881e9031a2f140088bcb237a2f220c6c07703d105d60b881e902ea00445c74175883e06340ba89f2831b1ef45cc91ed16d246f45b341758f7a03f423b8e0a801707a40578a150a7a002a0b8c1710f7a04ec0ec81751d3a0b2c07e89f282eb04ec0ec81e9091617e42df83210ca505c609d81d91ae2284209dc8e102e200040138b9905820ca45c781750ac63fa4121851704fa170c1878181063e04ec1e0901f0d56348c3918217060d05d60f4832902ea32743f9818082eb28045ca80e7173105c61e888e08277009c534851712f1049e0008242821340bc0ba40e183b2049a06ec36f083d033e28680c4819b122c1c0867908e611ac22180190cfd030e1b8841e815f284c0088a18812f02bc06240938326134a03ec0010c3901460f690ba808b0dc40fe4027800e25c45008857217e1ef2000c001008a174c2e885d500a201f401380431846201c10b85db01862ed2013c051000201142e985b50b62174401380930005009e0288045083e009c00085b50b6235341d68d59078a024e10b852a80a3107c01380511a520ecc6984051883e009c0288d25077234c2013c001004e181c2d085d10baa124c00080450ba616d42d885d11ace000c29582171a5901f60498001819a176c04b8045004e17442ea85d7043a0b8c023876700fa085c54b8000819b176c04b80450ba217542eb80cf043a43c435382e30086000486087668003181c01382570ba6174428e8c7718f6320c00084f5047e240204bc5d10baa025c2488bf51a59025e02280970382349204bc5d1012e174c6988003008a034c20f8027075e34a429284a2812f174c2e885d5084e107c69883891a4a06dc1224093804e2fda022c0450ba617442ea8093083e320404b8fc50712109c7278d53076e088204bcc81083e024c630825903cd024e2e885d504c217442ea82fe80a317542e983890c0e014203ec5d50bae045a028caa1056d01162e985d1008a009c115841f190217542eb8c3f00a210bc1c4828b081e10cc06685db09fa045c03e4051808a009c04985d10ba60894001822b187e107c04b8c810baa181c2eb80e108261494028839307ee037412b82ff008213f44798c8f17d9038604985d30ba2000c20f8c81008a009c2da85b10c0e14a40db8bd901c211dc12b8c471542079a070c41f1902024c02280270ba617445ec848908ee33a46238d19047e079c1fb8c6c819b033485740dd990a0edc6104093808a32046268ceb1ace024c20f80270ba617442ea860707760ed46a28d1307120fdc12b8c67047e075a049c40f083e317412c4045808a024c10885b10b6a013c5f9852f0ba2176c5da8585018733ec6884093883e0374022841f0186313412c81e7081e07542da85b10422024c29583a8812734140138d1d0ba217542eb832d1946125c26e8cd9026a024c35940c38212103c022841f077a0ee40618c47065a107c02285d30b6617442ea85d7012e125c26e80e103ca045c0dd818d08650426022841f0ba617442ea8c3d1a9a09640618d49065a325c04b8497026a137466640c38ba616d42d885d1000608442954045808a30dc692804f021234c45f98d29018614342878b6b1a65030e692804f17e634a40138d0d0186174c2ea86070bae04ec1c883531a560dec2aa81708277009c68680c31a4a0fac0d78e4d1a5504260138228808b30dc0e28d30804f17442ea80450276107c0f98109004e107462e82651879042608481f3004e174c2da85b10ba214bc2ce80028213011408441f3808a0862013c045004e042610a8213186d01e619b8226804f01e41e28079004e107c2e985d10212000c67d8297176a151447e410983e6042402281b71899042603c80450ba22ed41e2810880f316d42d8852b100e181c02285d30ba2175410a8c4d036e44cc15b8389014a30f2022c0450c0e083c15b8249008a181c10782b700f2097a107c5d30baa0e2410f41af9a4a0fdc6314045883e17442ea80451ab20ed412940458baa107c2e883bf076e124c6a94027883e174c2da85b10baa175c11e8027008a086c41e820f213a0e9c06e4027847a009c09d81af18c2097c61e841f0ba217546268265877209862498c4684bf06bc630821e84b30efc621421f883e17442ea82ff0926079e6a483bd1acd06be09d841f035e228406ec0dd00a3)) (q (ReplayFast.packedGroup 6 0xe03f8021002a20240014021800e026403f821d063200840f880510485042e0f8836507020f44125904304a5026603f801501320a1a07cc61904c9026603f801501320c641c0880907a20c644c28365033a03e40858256833b0c644c282790217067457140f9804206242f0904303ea2b8c14f856705a6383c3084099800e0ca403f801506320e04404802107a2042c138827f050203e404c410b80fe0c6400a880900420f440858365037e410c44d419d8826163a085c07f2402051a053c007012e1d6a03fc10b002201fc00a81c102a6029c3e08045173648045d7410b802a202408581df01222eaa0c5c325085610da03fc10b00fe282a0a9c2f108f101fe008807e821705c40ef40b982e6119202ec0071275005618d84c501ea001c02e8014814f02440ef405d805a017403fc1df0122281202ec1df012242ec4ba401583be0c6c30b8523000e13140d080f50b82122c21c81710122017400a818b062610ac1808bc1008a01fc46889bc80ff42ec4bd405d87022eaa00ac8c1012205c431b8daf08660b6c192805d002a0bfc28780bd1c4501763ed8c09159a28a4186810a802b292c45086371b5e132c26188c10866029c05c80d905b60c9400a8501044a072c106401582e2378c108805d002a0bd47818f311cbe01fc0a9819c8637062418c8171005a0a2a18cc1890122069218bc49306be40f218ac41109810c4614c8244861f05cc084430b8762107a183c3b5083d0196032841e860b0eec20f42ff8766107a17ec3af083d0bde23b841e85eb0efc20f42e98a86107a173c49907b1002e254800a85cb12ac00542df895a002a16ec4bb00150b6625e800a85af111400542d58c02002a169c98508a907461a981d0840b00441024251805a09420f0c0a503c10b46008802081e7156c07942518022125210ac4f304a1073e05281ce82ff0d8410a406180c2107c3a685430349026613f827304e209e40bf809882b305640a342cf94f611a204fc09f083d0b3642e8168858b29ec234848e857b0764132c2c5047b0aac1548228811b08f4155821b011a0b9a130c26104ca3f7c13342bb8dc603e607c8146857309fc0ec8280856f0f440d28a210ace2a240c7429b89621eec14d42a1824a0a843dd84b105a20a1c04981be85430a6c12282d122aa0a22092c12507a206941228183012e0a22092c1250089064e0c98098831b176c0c6411d8bb604720cac5db032905f62ed817c82db176c0b6417f8bb605fa071c5db01c501b62ed806c811b176c046408f8bb6023a14dc5db0be507762ed81dc8157176c05542998bb62d32147c5db09090a2e2ed8bbe8513176c50642878bb62e8a142c5db15c10a0e2ed89ec8503176c46a427f8bb6257213dc5db168109e62ed8a9a84eb176c5a842738bb62d1a138c5db108d09be2ed886c84db176c441426b8bb61fea133c5db127909962ed893084c3176c492425f8bb625b212ec5db13f9096e2ed88de84b3176c47d42578bb622ea129c5db121d092e2ed8b528493176c54342458bb62f0a121c5db147909062ed8b8a847f176c52b423d8bb622b2115c5db150908a62ed89be8447176c52d421d8bb6269a10dc5db114907d62ed883483e3176c44241bf8bb6217a0dec5db104106a62ed885280a3176c02840b7845a02da0c7c5db1775061e7808fb9093e3ec20b7cd5b0015046608c816e82e710fc00541419ad6002a092c0550ce90426257800a81e31c1400540ad8ab6355486f837504d602b202ac0550526327c42a80f10446180419c895081e30a4c0788343209636bc8c140f180aa0a4c64f8855047a0ca441782071026209402b825b037a03c417e8343181a44341208a7f0a2903c63008329067201c436e83d923b2336c32880f080ab042410d821d068e0cfc33881bf08260152084c2070c02061c0388125052605cc1a180710c02181430180a50282187c49780b514a20f6413f8108830f0ce4125816081e30ffc12040a587a20294149912910ce079460982f10bb605b41818bbf1776402c5e140a5835202941499129035a255c078818f03fa09c43f9904b0016061c358418f92ae10ca052cc13035a0bc44ab85db0712011c052883b03fa05840428433035a0bc424988c082b3063c07c815882ab3e147c0849f1df501de85d8a0a808b2ac40fa8aad008a2acc03b88b503e233d203bc9c703ea2ab40038e9d126d0116003893703ea2ab420f8543008a258c45a4045883e011455581f5155a150c003893704522a542cc84f904f6075442a882d02aa1e22022c78905a2107c003893703ea2ab411581df00ee011454e422b800e24dc1148a9503ea2ab426888b500fa2adc1008ee2845307d4556841f0a860dbc8838ab083eb0b440038937156e08a441681f50102179c4e382a921b2290c04381a1238107d6168801115662ac455b856b03ea077a114c007126e271c85f878880f701ec37141f18ace2a22000c00103e108860008474843f00048ac421980020e1210bc00106b9085600082b8839f00040e7420f8002264a0fec0011f8d07e60008ca083e700045c641ed80023fa20f4c0010a61079e000898683cb00046b141d780021c020e6c001222106ee00081cc836f000465241af800218220d3c0010b9d068e7858a04831b269c1558a8682730004339411d827204740da8f1e82fb25f407c885e8277) (ReplayFast.packedGroup 6 0x2c02a8015000e023c14f80a1053605b40d280b712e609cc13781d9111d02de309830312660d0a050c08f000e00540d2805504f6060c0ec80a1111e06f2050c24521b60412047c00b000e00540d280550306076407c40158016005c274870303362b8c2c08921169e00540a38495218a04da02ac2b702d1005e0478055002e0a7c01c855915c64504435408f831209140c787650349015600b800b040a0c640d282b70312063c2738007059a023a00bc039031e062400b800b062212c418783c10e46091200bc24503ba062400b860e805b02c481f400b83ee002c0658055037e03fc071400b805a00e400580a10482436c12e40a1816e002a038c1710b29002e005810480ab00e4016c02d051607dc02a824301be051a02ac18f008a46f4144402d800e060c02a802d05561b54122402d805a03bc082402d805a032c72881be80ab001c1338a9d014200b6022800700e203bc016822304be231c120402d83ee01c4077802d00aa03ac1b983d1034901560b1805481d7092c463823e805b01c407580ef02120154016823282130d940ea91ad034a07640b440eb82d2132c005836504ca07540ec91ad034901c6038810902220d940b480070216060c07581be8223042401680548217001c4b9826f04b216b475381a503aa46b2084c071000e096c0d4815904bd01c60288105000e060c37180070306231c03840ef8c06453c04240eb81fe064a071ce4f1c1502de37f81468017002c04340ad9f1e3bf424f8f8a80a307940038183001602dc0c78051015a42f40a340b7816e09b206fd1ed048102fe1608283057235c205bc1f1037a039c0fa407180e20902056c5ab055247f412140a581ba43d2047c18f011e154a028c26d00a2114a050c123028d021614481a5010a3a740fb40899e12373409a8ebe810b002c0b44049849e0582005c60303fa02840d2800b031e138c0f68553212e0122005c60300fa0214172800b0b7e173410b4085814a02140b08089035602b2044c301045a17344db82dd001502160528089010a02fc16e82d9016d02fe0b7800b05ae08ba056c0a505ba10b2052c13903ca02b412284a7017e0c0c05288b105c90296056822d031e09141e08d0b16fa1c8c0c480a50b7e172429440bf831e02b412283010b9a0b7c05283c10e460622056c1e5051604e412280a1034a063c2b580ad12d609ca056c18f1ac209ea052c22d05be002c6858b7d082e1fdc15840a388320b9a050c6030c3501be11580e3000e0a14037897a811b476c005404194f6081a01cc039000e010414490bb0305015606181a4808f085413140398c2e35f417880070082011c03f81170ce200e40f0404780aa0bc404681ad014a011c10381af015a159204cc30b012b3c6c3658ece811b185c6be82f1000e0104040c11700ff3a4c03f8e8d09863a3c05e81c11b0d01fe17e83c51d1d015630b8d7d05e2001c020802d0392045c21384791d260e240028e8d05fa3a3a020c04100aa001c27e82f101420154003804109fa35f417082f105f205dc0b8851880e3087407f81f080ab03d453e404181ea29f4020404984ea15ac12540439c4a0bac6de40418c2e001c0be81468007000c00a85e70342010400888088083005402480430006318402080b308262c34862867b0221010600a80490086000c2f381a1008216dc33d809507ee01540258bed02c9015609d81108083005402480430006179c0d085290a5e09dc0e580071afa010402a86db047501b670180bd1f51010623888c3008200a43c281e901da02541fb815c809b28d444b4049802a000c2f385fb0091012e1fa8b730845012600a80030bce06842fc81c118c206d40038461184e012a021c0150006179c0d08383009a31840038049008635f41a0881d00970084401804510c2206c04b885a804335d405e8148802b00841c080150006020455d804b01b2034c11a81e30145012e00a80210702000c0408433081e104c361852c8083180c51a828d00e100860d282e90516005600a8043009e00840f2829702650086001801518c21b0c046401580da001c001836518c2168c010802d034a2e4c53888f9031e067c0f2801505bd00860018c610b4601b40038921130a01041938021172629c415f84d8804326144908327197e008400184e9235e2374084807f12422b8c0cd841305a6051c12890c5068a012c09e407f82da042c10082990c2501060368921197e000c63085a3000e01fc0d2837f09d246bc0408c110536026414f8ae303360b4c0758041028e094409e40998042047203fc00706ca13cc5c98a7111f204240c78015056e0a82036c00700060d941c083eb084e06940c784e318c205b42d18897021201fc27d809901de0a6c036824519aa011204cc195050d01fe1fa82b714363fac6b24021804207ac024810d00063184046820b00fe021c04c8164811b14b42ce8b2280ff0084021800300fe31840b6818f03d6013c00381fb011a16fc2e485290b3a037a03fc1eb009204341c1889f092a0f9a010c0030042082c104807f0b7607f411a408d85a202340d24099884a26da046c4e304c208f4469808c80ff000c0108209000e318403f805506ae14a202ac4130b3628d45b281f30302255419180551142058203fc2d1071a02fc3c2402198c2000c29684130b06166c88c81ae802b138c27d90a90571))) (q (q (ReplayFast.packedGroup 6 0x28bc17e883a806b04ec01980e112aa07e2019c0ed01f100ae0bf88ee804b0114054813f05d9001600290c5016602b409580250756008c058820d03be163c03a402180420222009cfcb1f9e127c782400f843e10ba002c045015a077c00280110056283c5e080050022003c21781710abe074c0ad8013041a2bb2015c005002201c450588750aea2ee2002c00500561dcc3e080a700890016002800f02ea058c2ad827d021100160568033000a36bc0e08035008e3c6417e8f20808f02b401980051b5e00d40e080471d9a0bf47694047806636bc056812f00fd00d67678f1b025e3a3a019c00700c225a42bb8d5d015a0f14047867c8057003c02287cb174a065c030846d09a9003e0c483c500c204140038033009e011c0078bcd000e01840828033022e00ac24d813d02d9003e0308105000e00cc02780590eba011c4d6800f00ca00cc030810509963b3c17180631eea395c09e803502da042c78d812f02ae05ac39980c105210196170851b10ea0112027c00700c204140198080808f001c03081050066045c03f875d00b20c340aa80cd03320462019c03303060624030810500f2060c019804700ca018426e8105009e05f404e404f8066013c0c480610306011c032807f09ba053c2658099003a073428080c8813b062409e81110a92073405084a2813337b476586f31e2d019603080070eb6062408280f5239a3b84113404780c2060c01984dd09ae0624261814f020a132c003896901d219f40e8816f00ca0bca019c18900c2060c0ae814f020a001c0c583c5021216f405a8047006625a48e682a7044d011e72e850713320582019c061013204140198427008d02667c38f7f017a37ba019c4cb013a02ac6fc8033013102d6030810503fa186c0f6809d008e01840828585016a03da04ecd5d0f96077c3e0809d0f8d062e26e80608313018408283168307018417184dd02c1060604880c321e9042e7bf8ac51be1038609e80e081bf037c393810a80f70acc03d417d83c634ea0bbc09b1099034622084628027004c0c540cd8026034202ec01300b9002e066800a80230044005417580260d020b6c013036105a6009849c82cf059c005416580260602076c01301d90486090800a8207040c005405b80b6002a0b1c0130655057600983628063004c0184159802608020aac013073d054e009878c82a3004c386414b80261bda00ec013003905260098634828f0684005414380261bba09fc01310dd04f600983248277004c8a241358d6a002a099c013040504960098ffe823f17e4005411d8bee002a08dc5e7001504660098a9c8223004c18f410f802606d2085c013127d042681e800a820b122c00540f993de002a077c09b109503ae04d881881c70c3448c40e18026330206fc0130ec60f8a046cbd30119035604d8800816b046406182ac8153004c1b54067816602a405a841100cd01260b980f105be105c1e480488197130c1ad40bf9fa23f641838e26802f005c00540458026011205bc4c5001502be4ff800712de0aa43ae82c6813727c43d78007217e257a044c09b023d01060618458807307fc18e40138016004c8068039091d004e00582f1002602240208c2681130224056d0cf001502260058013201a070400184610082185c19480890d02230c862807f163e37e47908ed31056120a055c0ab0fb602443f140ab85d20bba044c00b1afa054a033ca61061d004e00582f101120d1c00585fb0b7e0a74167800b0bf616fc234800b0bf6019c2dd82f11afa010400986170032089c134879b00a9022600580410c2e022406a829f1185022600580410c2e233c2fd85bf1afa0bc40a5868480cf002c6be82f10082185c149901100ce345a042c10f0112071417e8dce8083002c1788040805f04e401740418016010430b8085110e06dc30c89851242435a042c00b219e0f14055903d0b7e11a46d7827d0c2e10bc46183ed197e0c3c0428154808302ac2e284690ce20102055c00b015e002c178800b0c2e433c3388ac508f20542050c16503662a4a04ac0fd028501be03787ca8127024c04a8dff060a3e9a04ac13f06163802049cfa11bfa0c1c7cf408f85fa07146f84065817a019404a408585e60c2c056407b8fbe1f6c43c87d880df12cc3df40618bfe002a02ac1750015005e0088d79048d005600580150ac2046a00ac00b000e0684005848b0b7e16ec32082468017002c00b8015079a229a00ac007002a01140b480550306005c1688159037d015612281830516039c144405185aa07f200bc017002a0804003818318ca041400bc0070306069402a801500a2005c05f80dd01c1015600a805100aa069412980970435005e00a804500c206fc00b806f0622024c143406f800e0054005806f00a2060c0b981a50fe205a2037c245020a00540378309008901be00a8061002e01140df9037050d005e0fb806100de005402881a5002e0152037c00700de051c0c1806104d642fc10d406f8306051c03081a503b2109c4b182cb05d202aa030c1f700f600541608085001606940c7808f024a0184037408f834a02140828cff02d101ee04282c1034a09240c6807b126a094a02ac0150089005e0df82bb0492025c11440158072063c00a828b048a002c0b6856b0c1e12c418880f0802b005400b800b143616940d28055000e0af40c14015848a) (ReplayFast.packedGroup 6 0x2c639800108b2035200bc4270005003e00184270eb600540018011001e083c4ba400f8002000c008800b07121d6c00a80df02223e9469b8fa10086005c4d68f5d001e04b47cf40178002000c08880df0022002c1c480170eb60024792806900a6131c76b40178006109c2ae8425002e073c0fe81cd02360484015401792fe1d6c022891915d2200a009c0110005001600080ae8007000c3e5800500061fbc02280070eb61ddc18687e7211e0312002c00700061d6c02280e70ee5000e00380010006004c07e8b630002004c00180fd16be0004009800301fa046400291bd00022d72009c91912fe004c186804480270004009800301ea257c07d815f1005005600082f712bd004e4bf8919001225ec15280091dc621d402e4003800e000c4bc801312fe47c4805897a802725fc07180448017000401c400380ee000c85d8a09058e16ac8fe4005800227c2001d0bb141d000600080050026046c0a3802908d200f401b8c588003004c00580050236001c01480010c06005400182af038611a40eb89f5034e03cc6c54003800a000c08d81471241000e0008015000a046c0a380070026006c005811f006200a4234802703ca0d940e08003184e005c5c981290042007439c875b22ee1ca200bc00b0052004c2348005000e009c02580158026001408d81470016001c0148001085e056c03e82af038611a40eb80230469004e002811b0002001c0058019028e004c0a68015085e056c03e8234802b000430181af000a046c01481e50b361fdc0f3401380160014003817b000202cc52684130fee0492005c0050002046c0a3802e800b00c40008005020a2304005803b16c9002e0028031020a230400b800b08660364009400b802e00c400281050052118c0e08007016e005431b8003026e0d94005807a802700c400280b70c6e041401484630006070409b801718c2004c05f800709ca044c06d8019118210cc55d813d041a01ac0398307081236b46e58de919ba093200bc005000e041421380168027001400380b7002a00648184005800a00a40c24005878a00040178013006200942308004804b00d401688c3062a000401780310052006c234805b000600940244013805a00a4232844f002500d61e2802d089e00c401a803f022a000c024cf3b1e6e127c77b403f8002186401240358002186401880048027032c016802908c6000c0248012805b00b41878001006a180c033821f007e001c0bd83d680930fac02a8902807f00a451a8468805b019c000803500520b7c158802d00be0ad41518230806b00045b28049010d00c60008031006a04140174035801200a401a4031801200a4018803588c6119426180348063041408740298b7e00a40008603028e230c4938920805317340928000803b118400181b88037039402a4005804a027a000c1110062132c000800902b204ec1e483a9000a006c25980f0803700fc7d48fb913820bf47d140058062056402290390f95000601884cb022200140008daf0382034c353814100362934014801d00de3ee47d182fd1f5100a6018805708da35040224001800a015c088800108c2000c01481b9011a04540ac8186805300040018c6100ae118400280070062132c088801d0efe1d6c01f8f291d32381402287cb00de0d5417d4001800a015c0218111005200740008d3f001e00fa000c031099601bc000403f80da3ee2014c057005200fc01840298086001c04f87cf00c9003e00380648003001c16a8067061e000409a800e800b015c02180070062132c240844f0cb22274801841105aa05cc0088219112e01340008469058a027c01480df003a052c0c88151020e07b4002814903b20212014c0310996113c0b9804d00ae010c00382d50822086432c82c5013e11a444b8001005232fa01fc197008900a60188111027e041c086802903760b0c14a803e80af047c2df84630062132c088804d0006056412a8fb48063015c0188061016e36bc31b8105023e16fc231800300b10186004805700620414065811f016e16fc01a846280af044402b806100e2004403a40618012112c08282390196035c26d8061017211ac08a8079158a0ccc03140799f5e3ecc24f8efe80c70a3c350909f00c60c1c7d48ed902f23a52031ce031b4205e46c440618012032c01a806280af044402b8071020a137c05b806100f1015e0038045002201fc07c8105174a015c4b9407f82220f1403a8105016e01e60318daf000638147da83071f5501d6003804514062e944b98097173501c65d28a0303b62e848058b9e80cb103c10c40639b5e024a030c10518c203440b34059826e007202bc11b01f2015c0a3846d19ea159c43a87731a82280a02bc0f908da00440678a050ee6068c88589b1003e040440d404f8136213a023c0c102450036006857514110036006857502610036022830d065e15ec74f805711b20aa485d830d066205ac3c086c7001900160e3800480870474002403d8426001201ac043070243c4023803d022a00d2023c14301e1010e02190f108be0fac001814300260b7a021d0f108be240c16f803d006b000c009c08300860c1c009403381361fd2015c5c700560592004c0f902d203e426e817501f2123c09d811b027200cc2ad83c9006a03c4023808b05c606bc0048236808f001c1fe83c101760b240008daf0d3e)) (q (ReplayFast.packedGroup 4 0x47c2368003041e044400c801b19ea109c0fe85810055006e04b8016803307648858020802b0114005800d018a0062008c015001a004400d80450016025c00e40158016003400a87d723da289a00ac00b001a030c00a81230ee9005600a8045012e002a00ac00b001a2ffc00a87e4800300045b1402380022d5a010c00114b1007600089f8803700045b84019800227da00bc001113100460008b7e801f00044d740058002004400580050136030c72840058006004400780450016001400b8741012e1caa00bc0c30246002a002c001000a210c02780eb01ba21d4376856703b233d401940118002003c00580ef0022211402387388023000400c400f8002006c0078017001a21c4004800b01de00443b08739022e054c04a8e87038a116200dc001001e0066077800b01fe0034705801188da0bdc07c87d6801f000c000800d001e05dc0618001001a05dc00582e11c3d003e2138001091e03e2006c00d00220004007811880230044005801500220244005800d01863a74001810309ee00042bf401581fa0bdc020400f801e2d8a008c00d002601140078bae801b00340098a04801b0604000809113fe00342f080eb0c220294099812713d1003e006887480170004022875b001625cc2378d40801700043ad80030022005400780d5002e) (ReplayFast.packedGroup 3 0x70026002c02280050022000407c846d001a0024001808723861f7c463877e8007000c2138001001a2cec060800b02461f02004c003000a0144008800919ea1504051816503f90036008800301f211b40008009000a002c061800d00a233d42a085810b06028c0b2822123d205140ea916d018d0036022800f002203e423680010186002c0f7916d001600340628742801f004407c846d000a007c000800b0186116407e875119fe1dfa000c011000a0004001811b023e11b40058045001a005400c80230036007c00b80c503b2442c007401ba352014200bc00b001a031400b40198236))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28895 : (runProg 6 (evenMask 217) (s28895,get4 s28895 0) p28895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h85 h91 h94 h100 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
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
  have u191 := (R Z3882 u208 208)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28895 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4942,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5473 u43 43) u91 91) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5857 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6852,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z270,(R Z5052 u117 117),Z270,Z270⟩,⟨Z1202,(R Z5582 u117 117),Z1202,Z1202⟩,⟨Z2262,Z6136,Z2262,Z2262⟩,⟨Z3609,Z7075,Z3609,Z3609⟩⟩,⟨⟨Z462,Z5301,Z462,Z462⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2605,Z6436,Z2605,Z2605⟩,⟨(R (R Z4554 u43 43) u107 107),(R (R Z7368 u77 77) u116 116),(R (R Z4554 u43 43) u107 107),(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z740 71),Z5390,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5783 u117 117),Z1755,Z1755⟩,⟨Z2857,(R Z6732 u77 77),Z2857,Z2857⟩,⟨(R (R Z4822 u76 76) u117 117),(R Z7742 u28 28),(R (R Z4822 u76 76) u117 117),(R (R Z4822 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4964 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R (R Z5490 u91 91) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z2058 104),Z5958,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3351,(R Z6879 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5218 u91 91) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1227 84),Z5611,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2313,Z6224,Z2313,Z2313⟩,⟨Z3725,Z7152,Z3725,Z3725⟩⟩,⟨⟨Z514,(R (R Z5323 u91 91) u117 117),Z514,Z514⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5700 u100 100),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2655,Z6532,Z2655,Z2655⟩,⟨Z4686,(R (R Z7451 u28 28) u116 116),Z4686,Z4686⟩⟩,⟨⟨Z784,(R Z5413 u117 117),Z784,Z784⟩,⟨(R Z1791 u43 43),(R (R Z5799 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6755,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4847 u76 76) u100 100),Z7772,(R (R Z4847 u76 76) u100 100),(R (R Z4847 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5001 u100 100) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),Z5511,(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3390,Z6898,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z339 7),(R Z5251 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,(R Z5631 u127 127),Z1288,Z1288⟩,⟨(R Z2449 u107 107),(R (R Z6288 u77 77) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),Z7211,(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z564,(R Z5352 u100 100),Z564,Z564⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5723 u43 43) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2677,(R Z6596 u116 116),Z2677,Z2677⟩,⟨(R (R Z4750 u76 76) u127 127),(R Z7527 u28 28),(R (R Z4750 u76 76) u127 127),(R (R Z4750 u76 76) u127 127)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5430 u91 91) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,(R (R (R Z5815 u43 43) u107 107) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6784,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4870 u43 43) u76 76) u107 107),Z7800,(R (R (R Z4870 u43 43) u76 76) u107 107),(R (R (R Z4870 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5028 u43 43) u107 107) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6060,Z2177,Z2177⟩,⟨Z3470,(R Z7020 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5277 u43 43) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,Z5650,Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z6360,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4363 u91 91),(R Z7270 u116 116),(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5374,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5759 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z6664,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4793 u76 76),Z7601,(R Z4793 u76 76),(R Z4793 u76 76)⟩⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,Z5835,Z1931,Z1931⟩,⟨(R u57 Z3029 57),Z6817,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4894 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4947,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),(R Z5861 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6856,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z290,Z5200,Z290,Z290⟩,⟨(R Z1207 u20 20),(R Z5588 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2268,(R Z6164 u116 116),Z2268,Z2268⟩,⟨Z3635,(R Z7097 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z476,(R Z5308 u117 117),Z476,Z476⟩,⟨Z1557,(R Z5682 u100 100),Z1557,Z1557⟩,⟨Z2611,Z6446,Z2611,Z2611⟩,⟨(R (R Z4598 u43 43) u107 107),Z7403,(R (R Z4598 u43 43) u107 107),(R (R Z4598 u43 43) u107 107)⟩⟩,⟨⟨(R Z754 u77 77),Z5394,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R Z1759 u100 100),(R Z5787 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2874 u117 117),Z6739,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R (R (R Z4829 u43 43) u76 76) u107 107),(R Z7747 u28 28),(R (R (R Z4829 u43 43) u76 76) u107 107),(R (R (R Z4829 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4978 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5496 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2071 104),(R Z5968 u77 77),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3357,Z6884,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z322 71),Z5222,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R (R Z5617 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6236 u77 77),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3752,(R Z7161 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5327,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1606,Z1606⟩,⟨(R Z2660 u116 116),(R Z6542 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4734 u76 76),(R Z7459 u116 116),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩,⟨⟨Z798,(R Z5418 u91 91),Z798,Z798⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5803 u43 43) u107 107) u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2945 57),Z6760,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4853 u76 76),Z7779,(R Z4853 u76 76),(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5013,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1105 85),Z5515,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z2131 u107 107),Z6016,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3420,(R Z6925 u77 77),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z362 71),(R Z5255 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5637 u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6312 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4042 u76 76),Z7244,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z620,(R Z5357 u100 100),Z620,Z620⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨(R Z2688 u20 20),Z6614,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4776 u76 76),(R Z7578 u28 28),(R Z4776 u76 76),(R Z4776 u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5435 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5819 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z6790,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4874 u43 43) u76 76) u107 107),(R Z7817 u116 116),(R (R (R Z4874 u43 43) u76 76) u107 107),(R (R (R Z4874 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z163,Z5037,Z163,Z163⟩,⟨(R u71 Z1161 71),(R Z5562 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u110 110),Z6076,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3489,(R Z7043 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5283 u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5658 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2535 121),Z6386,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4473 u100 100),Z7277,(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5378 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,Z5765,Z1718,Z1718⟩,⟨Z2826,Z6700,Z2826,Z2826⟩,⟨(R (R Z4798 u76 76) u127 127),(R Z7628 u116 116),(R (R Z4798 u76 76) u127 127),(R (R Z4798 u76 76) u127 127)⟩⟩,⟨⟨(R u84 Z901 84),(R Z5454 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z5839 u117 117),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6837 u116 116),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R (R Z4899 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4951 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R Z5481 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5866,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6863,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z296 u69 69),(R Z5208 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1217,(R Z5596 u100 100),Z1217,Z1217⟩,⟨(R (R Z2291 u76 76) u107 107),Z6192,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3645,(R Z7133 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z486,(R Z5313 u91 91),Z486,Z486⟩,⟨Z1566,(R (R Z5692 u100 100) u127 127),Z1566,Z1566⟩,⟨Z2620,Z6504,Z2620,Z2620⟩,⟨(R (R Z4614 u43 43) u107 107),Z7416,(R (R Z4614 u43 43) u107 107),(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨Z771,Z5398,Z771,Z771⟩,⟨Z1763,(R (R Z5791 u43 43) u107 107),Z1763,Z1763⟩,⟨Z2878,Z6744,Z2878,Z2878⟩,⟨(R (R Z4837 u76 76) u127 127),(R (R Z7752 u28 28) u116 116),(R (R Z4837 u76 76) u127 127),(R (R Z4837 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4985,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1060 85),(R Z5500 u91 91),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5978,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z330 71),(R Z5235 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,(R (R Z6256 u28 28) u77 77),Z2401,Z2401⟩,⟨Z3799,(R (R Z7186 u77 77) u116 116),Z3799,Z3799⟩⟩,⟨⟨Z548,Z5338,Z548,Z548⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5712,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2664 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4740 u76 76),Z7470,(R Z4740 u76 76),(R Z4740 u76 76)⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5422 u43 43) u91 91) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1822,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2949 121),(R Z6765 u77 77),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4860 u76 76),(R Z7785 u116 116),(R Z4860 u76 76),(R Z4860 u76 76)⟩⟩⟩,⟨⟨⟨Z88,Z5018,Z88,Z88⟩,⟨Z1114,(R Z5520 u127 127),Z1114,Z1114⟩,⟨Z2151,Z6026,Z2151,Z2151⟩,⟨Z3427,Z6943,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),Z5262,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,(R Z5642 u127 127),Z1322,Z1322⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6324,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4266 u100 100),(R Z7253 u28 28),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨Z653,(R (R Z5362 u100 100) u127 127),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5750,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6632,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4783 u76 76) u127 127),(R Z7590 u28 28),(R (R Z4783 u76 76) u127 127),(R (R Z4783 u76 76) u127 127)⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z5439 u91 91) u117 117),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1899,Z5826,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6802,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4883 u76 76),(R Z7832 u116 116),(R Z4883 u76 76),(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5042,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5573 u117 117),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2254,(R Z6094 u116 116),Z2254,Z2254⟩,⟨Z3503,(R Z7051 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z428 65),Z5289,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1438 84),(R Z5666 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2548 121),(R Z6410 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4506 u100 100),(R Z7298 u77 77),(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5382 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,Z5774,Z1726,Z1726⟩,⟨Z2830,(R Z6712 u116 116),Z2830,Z2830⟩,⟨(R (R Z4803 u76 76) u91 91),(R Z7728 u116 116),(R (R Z4803 u76 76) u91 91),(R (R Z4803 u76 76) u91 91)⟩⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1957,(R Z5848 u117 117),Z1957,Z1957⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6841 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4903 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4956 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R Z5485 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2019 71),(R (R Z5871 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z6868,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z306 7),(R Z5212 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1223,Z5602,Z1223,Z1223⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨Z3661,(R Z7143 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5318 u43 43) u91 91) u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1581,(R Z5696 u100 100),Z1581,Z1581⟩,⟨Z2631,Z6518,Z2631,Z2631⟩,⟨Z4666,(R Z7445 u28 28),Z4666,Z4666⟩⟩,⟨⟨Z779,(R Z5404 u117 117),Z779,Z779⟩,⟨(R Z1787 u43 43),(R (R (R Z5795 u43 43) u107 107) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6749,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R Z4843 u76 76) u100 100),(R (R Z7764 u28 28) u116 116),(R (R Z4843 u76 76) u100 100),(R (R Z4843 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4993 u43 43) u100 100) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R (R Z5505 u91 91) u117 117) u127 127),(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5992 u28 28),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3384,Z6893,Z3384,Z3384⟩⟩,⟨⟨Z334,(R Z5243 u117 117),Z334,Z334⟩,⟨(R u121 Z1271 121),Z5626,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2426 u43 43),(R Z6268 u77 77),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3854,Z7195,Z3854,Z3854⟩⟩,⟨⟨Z555,Z5344,Z555,Z555⟩,⟨Z1638,(R (R Z5718 u43 43) u107 107),Z1638,Z1638⟩,⟨Z2669,Z6576,Z2669,Z2669⟩,⟨(R Z4745 u76 76),(R Z7484 u116 116),(R Z4745 u76 76),(R Z4745 u76 76)⟩⟩,⟨⟨(R Z810 u76 76),(R Z5426 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1832,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1832,Z1832⟩,⟨(R u121 Z2953 121),(R Z6775 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4866 u76 76),(R Z7794 u116 116),(R Z4866 u76 76),(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5022 u43 43) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R Z5542 u43 43) u107 107),Z1129,Z1129⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6036,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3443,(R (R Z6999 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5268 u43 43) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1339 u94 94),(R Z5646 u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2487,(R Z6342 u116 116),Z2487,Z2487⟩,⟨Z4306,Z7258,Z4306,Z4306⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5368,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),(R (R Z5755 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),(R Z6646 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4789 u76 76),(R (R Z7595 u28 28) u116 116),(R Z4789 u76 76),(R Z4789 u76 76)⟩⟩,⟨⟨Z882,(R (R (R (R Z5445 u43 43) u91 91) u100 100) u107 107),Z882,Z882⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5831 u127 127),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z3018,Z6811,Z3018,Z3018⟩,⟨(R (R Z4890 u76 76) u117 117),(R Z7851 u116 116),(R (R Z4890 u76 76) u117 117),(R (R Z4890 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨Z247,(R Z5046 u127 127),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5577 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2258,Z6120,Z2258,Z2258⟩,⟨Z3546,(R (R Z7066 u77 77) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z452,(R Z5294 u117 117),Z452,Z452⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R Z5672 u43 43) u100 100) u107 107),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6420,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4531,(R (R Z7322 u28 28) u77 77),Z4531,Z4531⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,(R Z5778 u127 127),Z1736,Z1736⟩,⟨Z2839,Z6724,Z2839,Z2839⟩,⟨(R (R Z4811 u76 76) u91 91),(R Z7737 u28 28),(R (R Z4811 u76 76) u91 91),(R (R Z4811 u76 76) u91 91)⟩⟩,⟨⟨Z915,(R Z5468 u91 91),Z915,Z915⟩,⟨(R u104 Z1966 104),(R Z5853 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6846 u28 28) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4943 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5474 u43 43) u91 91) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5858 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6853,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z271,Z5054,Z271,Z271⟩,⟨(R Z1203 u20 20),(R (R Z5583 u117 117) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2264 u43 43),Z6138,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3610,Z7078,Z3610,Z3610⟩⟩,⟨⟨Z465,(R Z5302 u127 127),Z465,Z465⟩,⟨Z1553,(R (R (R Z5677 u43 43) u100 100) u107 107),Z1553,Z1553⟩,⟨(R Z2607 u116 116),Z6440,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4566,(R Z7379 u77 77),Z4566,Z4566⟩⟩,⟨⟨(R u71 Z748 71),Z5391,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R Z5784 u117 117),Z1756,Z1756⟩,⟨Z2858,Z6733,Z2858,Z2858⟩,⟨(R Z4824 u76 76),(R Z7744 u28 28),(R Z4824 u76 76),(R Z4824 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4965 u91 91) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5492 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2059 104),Z5960,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3352,Z6880,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z319 71),(R Z5219 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,(R Z5613 u117 117),Z1228,Z1228⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6226 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3727,Z7154,Z3727,Z3727⟩⟩,⟨⟨(R Z515 u43 43),(R Z5324 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1603 u127 127),(R (R Z5701 u100 100) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2657,(R Z6536 u28 28),Z2657,Z2657⟩,⟨(R Z4691 u127 127),(R Z7452 u28 28),(R Z4691 u127 127),(R Z4691 u127 127)⟩⟩,⟨⟨Z787,(R (R Z5414 u117 117) u127 127),Z787,Z787⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5800 u43 43) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2939 57),Z6756,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4848 u76 76) u100 100) u127 127),Z7773,(R (R (R Z4848 u76 76) u100 100) u127 127),(R (R (R Z4848 u76 76) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R Z5512 u43 43) u107 107),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6004,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3412,(R Z6899 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z340 7),(R Z5252 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1296,Z5632,Z1296,Z1296⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6292 u77 77),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R Z4026 u76 76),(R Z7213 u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5353 u100 100),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R (R Z5724 u43 43) u107 107) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2678,Z6600,Z2678,Z2678⟩,⟨(R (R Z4769 u76 76) u91 91),(R (R Z7529 u28 28) u116 116),(R (R Z4769 u76 76) u91 91),(R (R Z4769 u76 76) u91 91)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5431 u91 91) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,(R (R (R Z5816 u43 43) u107 107) u127 127),Z1873,Z1873⟩,⟨(R u121 Z2958 121),Z6785,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4871 u43 43) u76 76) u107 107),(R Z7801 u116 116),(R (R (R Z4871 u43 43) u76 76) u107 107),(R (R (R Z4871 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z5032 u117 117),Z141,Z141⟩,⟨(R u7 Z1148 7),(R (R Z5557 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),(R Z6062 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3471,(R Z7036 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5278 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,(R Z5651 u127 127),Z1359,Z1359⟩,⟨(R u57 Z2512 57),(R Z6364 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4406 u117 117),Z7274,(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5375,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1706,(R (R (R Z5760 u43 43) u107 107) u127 127),Z1706,Z1706⟩,⟨(R u126 Z2818 126),(R Z6668 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4794 u76 76),(R Z7603 u116 116),(R Z4794 u76 76),(R Z4794 u76 76)⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5451 u91 91) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5836 u127 127),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3031 57),Z6830,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4948 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1997 7),(R Z5862 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3229,Z6859,Z3229,Z3229⟩⟩,⟨⟨Z293,Z5202,Z293,Z293⟩,⟨(R u84 Z1209 84),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2280,(R Z6172 u77 77),Z2280,Z2280⟩,⟨Z3641,(R Z7128 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z483,(R (R Z5309 u117 117) u127 127),Z483,Z483⟩,⟨Z1558,(R Z5685 u100 100),Z1558,Z1558⟩,⟨(R Z2612 u116 116),Z6448,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R (R Z4602 u43 43) u107 107),Z7404,(R (R Z4602 u43 43) u107 107),(R (R Z4602 u43 43) u107 107)⟩⟩,⟨⟨Z758,Z5395,Z758,Z758⟩,⟨(R Z1760 u100 100),(R Z5788 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6740,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4830 u76 76),(R Z7748 u28 28),(R Z4830 u76 76),(R Z4830 u76 76)⟩⟩⟩,⟨⟨⟨Z35,Z4981,Z35,Z35⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5497 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2072 104),Z5970,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3359,(R Z6885 u77 77),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z327 71),(R Z5231 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R (R Z5618 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6240 u77 77),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3754,(R Z7168 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5332,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1614,(R Z5705 u100 100),Z1614,Z1614⟩,⟨(R Z2661 u116 116),(R Z6546 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4736 u76 76) u91 91),Z7461,(R (R Z4736 u76 76) u91 91),(R (R Z4736 u76 76) u91 91)⟩⟩,⟨⟨Z799,(R (R Z5419 u91 91) u100 100),Z799,Z799⟩,⟨(R Z1817 u107 107),(R (R Z5804 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2946 57),Z6761,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4854 u76 76),(R Z7780 u116 116),(R Z4854 u76 76),(R Z4854 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5015,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1108 85),Z5516,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨Z3422,(R (R Z6930 u77 77) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R Z5256 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5639 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2454,Z6316,Z2454,Z2454⟩,⟨Z4098,(R Z7248 u28 28),Z4098,Z4098⟩⟩,⟨⟨Z621,(R Z5358 u100 100),Z621,Z621⟩,⟨(R u1 Z1663 1),Z5741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2689 u20 20),Z6620,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4777 u76 76),Z7584,(R Z4777 u76 76),(R Z4777 u76 76)⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5436 u91 91),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1893,Z5820,Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R Z6791 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R (R Z4875 u43 43) u76 76) u107 107) u127 127),(R Z7821 u116 116),(R (R (R (R Z4875 u43 43) u76 76) u107 107) u127 127),(R (R (R (R Z4875 u43 43) u76 76) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5038 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1163 71),(R Z5565 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u110 110),Z6080,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3498,Z7044,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5284 u43 43) u107 107) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1431 84),(R Z5661 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),(R Z6394 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R (R Z4478 u43 43) u100 100) u107 107),(R Z7281 u116 116),(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R (R Z4478 u43 43) u100 100) u107 107)⟩⟩,⟨⟨(R u7 Z710 7),Z5379,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,(R Z5767 u127 127),Z1720,Z1720⟩,⟨Z2827,(R Z6704 u116 116),Z2827,Z2827⟩,⟨(R (R Z4799 u76 76) u91 91),(R Z7632 u116 116),(R (R Z4799 u76 76) u91 91),(R (R Z4799 u76 76) u91 91)⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 Z1951 104),Z5841,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3071,Z6838,Z3071,Z3071⟩,(R (R (R Z4900 u76 76) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4952 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1001 84),(R Z5482 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5867 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6865,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z297 u69 69),(R Z5209 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1219 84),(R (R Z5597 u100 100) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6194 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3647,(R (R Z7135 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z487 u76 76),(R Z5314 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1577,(R Z5693 u100 100),Z1577,Z1577⟩,⟨Z2623,Z6506,Z2623,Z2623⟩,⟨(R (R Z4615 u43 43) u107 107),Z7437,(R (R Z4615 u43 43) u107 107),(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨Z774,(R Z5399 u117 117),Z774,Z774⟩,⟨(R Z1764 u100 100),(R (R (R Z5792 u43 43) u107 107) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2885,Z6745,Z2885,Z2885⟩,⟨(R (R Z4838 u76 76) u100 100),(R Z7753 u28 28),(R (R Z4838 u76 76) u100 100),(R (R Z4838 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4987 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5501 u91 91),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5980,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3376,Z6890,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z331 71),Z5237,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1254 57),(R (R Z5622 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2404,(R Z6260 u77 77),Z2404,Z2404⟩,⟨Z3800,(R Z7192 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z550,(R Z5339 u127 127),Z550,Z550⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5713 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2665,(R Z6566 u28 28),Z2665,Z2665⟩,⟨(R Z4741 u76 76),Z7471,(R Z4741 u76 76),(R Z4741 u76 76)⟩⟩,⟨⟨(R Z806 u76 76),(R Z5423 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1826,(R (R Z5808 u43 43) u107 107),Z1826,Z1826⟩,⟨(R u121 Z2950 121),(R (R Z6769 u28 28) u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4862 u76 76),Z7791,(R Z4862 u76 76),(R Z4862 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R (R Z5523 u43 43) u100 100) u107 107),Z1118,Z1118⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6028,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3428,(R Z6944 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5263,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1328,(R Z5643 u117 117),Z1328,Z1328⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6328,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4279 u43 43) u107 107),(R (R Z7255 u28 28) u116 116),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨Z654,Z5363,Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5752 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),Z6638,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,⟨(R (R Z4784 u76 76) u91 91),(R Z7591 u28 28),(R (R Z4784 u76 76) u91 91),(R (R Z4784 u76 76) u91 91)⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5441 u91 91),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1902,(R Z5827 u127 127),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4887 u76 76),(R Z7838 u116 116),(R Z4887 u76 76),(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5574,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2255,Z6100,Z2255,Z2255⟩,⟨Z3505,(R Z7059 u77 77),Z3505,Z3505⟩⟩,⟨⟨(R Z436 u77 77),Z5290,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5667 u100 100),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2560,(R Z6412 u28 28),Z2560,Z2560⟩,⟨Z4514,(R Z7300 u77 77),Z4514,Z4514⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5383 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5775 u117 117),Z1729,Z1729⟩,⟨Z2831,Z6713,Z2831,Z2831⟩,⟨(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R Z7732 u116 116),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107)⟩⟩,⟨⟨(R u84 Z906 84),(R Z5465 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1960,(R (R Z5849 u117 117) u127 127),Z1960,Z1960⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6842 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4957 u43 43) u91 91) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R Z5486 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),(R Z5872 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3321,Z6871,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1224,Z5606,Z1224,Z1224⟩,⟨Z2306,Z6208,Z2306,Z2306⟩,⟨Z3663,Z7145,Z3663,Z3663⟩⟩,⟨⟨Z491,(R Z5319 u91 91),Z491,Z491⟩,⟨Z1582,(R (R Z5697 u100 100) u127 127),Z1582,Z1582⟩,⟨Z2632,Z6524,Z2632,Z2632⟩,⟨(R Z4669 u127 127),(R Z7446 u28 28),(R Z4669 u127 127),(R Z4669 u127 127)⟩⟩,⟨⟨Z780,Z5405,Z780,Z780⟩,⟨Z1788,(R (R Z5796 u43 43) u107 107),Z1788,Z1788⟩,⟨(R u104 Z2907 104),Z6750,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4844 u76 76) u100 100),(R Z7765 u28 28),(R (R Z4844 u76 76) u100 100),(R (R Z4844 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4994 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R Z5506 u91 91),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨Z3385,Z6894,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z335 7),Z5245,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5628 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2429,(R Z6272 u77 77),Z2429,Z2429⟩,⟨Z3866,Z7198,Z3866,Z3866⟩⟩,⟨⟨Z557,Z5347,Z557,Z557⟩,⟨Z1640,(R (R Z5719 u43 43) u107 107),Z1640,Z1640⟩,⟨Z2671,Z6580,Z2671,Z2671⟩,⟨(R Z4746 u76 76),(R Z7486 u116 116),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩,⟨⟨Z811,(R (R Z5427 u91 91) u117 117),Z811,Z811⟩,⟨Z1833,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1833,Z1833⟩,⟨(R u121 Z2954 121),(R Z6776 u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4867 u76 76) u127 127),(R Z7796 u116 116),(R (R Z4867 u76 76) u127 127),(R (R Z4867 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5023 u43 43) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),Z5549,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z6040 u77 77),Z2164,Z2164⟩,⟨Z3445,Z7006,Z3445,Z3445⟩⟩,⟨⟨Z387,Z5270,Z387,Z387⟩,⟨(R Z1340 u94 94),(R Z5647 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2489 104),(R Z6344 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R (R Z4322 u91 91) u100 100),Z7261,(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨Z689,(R Z5369 u117 117),Z689,Z689⟩,⟨(R u65 Z1700 65),(R (R Z5756 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2812 126),(R Z6648 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R (R Z4790 u43 43) u76 76) u107 107),(R Z7596 u28 28),(R (R (R Z4790 u43 43) u76 76) u107 107),(R (R (R Z4790 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z883,(R (R Z5446 u91 91) u100 100),Z883,Z883⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5832 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),Z6812,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4891 u76 76)⟩⟩,⟨⟨⟨Z267,Z5048,Z267,Z267⟩,⟨Z1182,Z5578,Z1182,Z1182⟩,⟨Z2259,Z6126,Z2259,Z2259⟩,⟨Z3547,(R Z7072 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z453,Z5296,Z453,Z453⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5673 u43 43) u100 100) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6422,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4539 u117 117),(R (R Z7354 u28 28) u77 77),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5387 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5779 u117 117),Z1743,Z1743⟩,⟨Z2842,Z6725,Z2842,Z2842⟩,⟨(R (R (R Z4812 u76 76) u91 91) u127 127),(R (R Z7739 u28 28) u116 116),(R (R (R Z4812 u76 76) u91 91) u127 127),(R (R (R Z4812 u76 76) u91 91) u127 127)⟩⟩,⟨⟨Z917,(R (R Z5469 u91 91) u117 117),Z917,Z917⟩,⟨Z1969,Z5854,Z1969,Z1969⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6847 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4944,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5475 u43 43) u91 91) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),(R Z6854 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z287,(R Z5056 u127 127),Z287,Z287⟩,⟨(R Z1205 u20 20),Z5584,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2265 u43 43),Z6142,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3613,Z7079,Z3613,Z3613⟩⟩,⟨⟨Z472,(R Z5303 u117 117),Z472,Z472⟩,⟨Z1554,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1554,Z1554⟩,⟨(R Z2608 u116 116),(R Z6442 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R Z4590 u43 43) u107 107),(R (R Z7381 u77 77) u116 116),(R (R Z4590 u43 43) u107 107),(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z749 71),Z5392,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R (R Z5785 u117 117) u127 127),Z1757,Z1757⟩,⟨(R (R Z2872 u117 117) u127 127),Z6735,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4825 u76 76) u127 127),(R Z7745 u28 28),(R (R Z4825 u76 76) u127 127),(R (R Z4825 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4966,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5493 u91 91) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2064 104),Z5962,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3353,(R Z6881 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z320 71),(R Z5220 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1232,Z5615,Z1232,Z1232⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6228 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3729,Z7155,Z3729,Z3729⟩⟩,⟨⟨(R Z519 u43 43),(R Z5325 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5702 u100 100) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2658,(R Z6538 u28 28),Z2658,Z2658⟩,⟨(R Z4706 u127 127),Z7453,(R Z4706 u127 127),(R Z4706 u127 127)⟩⟩,⟨⟨Z788,Z5415,Z788,Z788⟩,⟨(R Z1814 u100 100),(R (R (R Z5801 u43 43) u107 107) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2940 57),Z6757,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4849 u76 76),(R Z7774 u116 116),(R Z4849 u76 76),(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5513,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),Z6008,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z342 7),(R Z5253 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5634 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2451 u127 127),Z6300,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4030 u76 76),(R Z7217 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z606,(R (R (R Z5354 u43 43) u100 100) u107 107),Z606,Z606⟩,⟨(R Z1657 u128 128),Z5733,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2680,Z6602,Z2680,Z2680⟩,⟨(R Z4770 u76 76),Z7549,(R Z4770 u76 76),(R Z4770 u76 76)⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5433 u91 91),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1876,Z5817,Z1876,Z1876⟩,⟨(R u121 Z2959 121),Z6786,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R Z7813 u116 116),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨Z156,Z5034,Z156,Z156⟩,⟨(R u7 Z1149 7),(R (R (R Z5558 u43 43) u107 107) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u110 110),Z6068,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3472,(R Z7037 u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1360,(R Z5652 u127 127),Z1360,Z1360⟩,⟨(R u57 Z2515 57),Z6368,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R Z4465 u127 127),Z7275,(R Z4465 u127 127),(R Z4465 u127 127)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5376,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1712,Z5762,Z1712,Z1712⟩,⟨(R Z2821 u117 117),Z6672,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4796 u76 76),Z7604,(R Z4796 u76 76),(R Z4796 u76 76)⟩⟩,⟨⟨Z897,(R (R Z5452 u91 91) u100 100),Z897,Z897⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5837 u127 127),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4897 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4949,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5479 u43 43) u91 91) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5863 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3231,Z6860,Z3231,Z3231⟩⟩,⟨⟨(R Z294 u69 69),Z5203,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1212,(R Z5590 u100 100),Z1212,Z1212⟩,⟨(R (R Z2289 u100 100) u107 107),Z6176,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3642,(R Z7129 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z484,Z5310,Z484,Z484⟩,⟨Z1560,(R Z5687 u100 100),Z1560,Z1560⟩,⟨Z2613,(R Z6494 u28 28),Z2613,Z2613⟩,⟨(R (R Z4603 u43 43) u107 107),(R Z7409 u116 116),(R (R Z4603 u43 43) u107 107),(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨Z764,(R Z5396 u127 127),Z764,Z764⟩,⟨(R Z1761 u100 100),(R (R Z5789 u43 43) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2876 u127 127),Z6741,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4832 u76 76),(R Z7750 u28 28),(R Z4832 u76 76),(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4982 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1051 85),(R (R Z5498 u91 91) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u104 Z2076 104),Z5972,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3372,Z6886,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z328 71),Z5233,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R (R Z5619 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6244 u77 77),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3756,(R Z7170 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5334,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z5706 u100 100) u127 127),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R Z2662 u116 116),(R Z6554 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4738 u76 76),Z7465,(R Z4738 u76 76),(R Z4738 u76 76)⟩⟩,⟨⟨Z800,(R Z5420 u91 91),Z800,Z800⟩,⟨Z1820,(R (R Z5805 u43 43) u107 107),Z1820,Z1820⟩,⟨(R u57 Z2947 57),(R Z6762 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4857 u76 76),Z7781,(R Z4857 u76 76),(R Z4857 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5016,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1109 85),(R Z5517 u117 117),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z2140,(R Z6022 u116 116),Z2140,Z2140⟩,⟨Z3424,Z6937,Z3424,Z3424⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5257 u100 100) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1316,Z5640,Z1316,Z1316⟩,⟨Z2461,Z6318,Z2461,Z2461⟩,⟨(R Z4239 u117 117),(R Z7249 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z625,(R (R Z5359 u100 100) u117 117),Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5742 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2692 u20 20),(R Z6622 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4779 u76 76),(R Z7588 u28 28),(R Z4779 u76 76),(R Z4779 u76 76)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5437 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5824 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z6798,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4881 u76 76),(R Z7828 u116 116),(R Z4881 u76 76),(R Z4881 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5040,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u71 Z1165 71),Z5570,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨Z3500,Z7046,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z422 65),Z5285,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1433,(R (R Z5662 u100 100) u127 127),Z1433,Z1433⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4490 u100 100),(R Z7288 u116 116),(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩,⟨⟨(R u7 Z713 7),Z5380,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5768,Z1723,Z1723⟩,⟨Z2828,Z6708,Z2828,Z2828⟩,⟨(R (R Z4800 u76 76) u91 91),Z7701,(R (R Z4800 u76 76) u91 91),(R (R Z4800 u76 76) u91 91)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5462 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1953 104),Z5844,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3079,(R Z6839 u28 28),Z3079,Z3079⟩,(R Z4901 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4953 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),(R Z5483 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2016 71),(R Z5868 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z6866,Z3317,Z3317⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z5210 u91 91) u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1220 84),(R (R Z5599 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6200,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3649,Z7138,Z3649,Z3649⟩⟩,⟨⟨(R Z488 u76 76),(R Z5316 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1578,(R (R Z5694 u100 100) u117 117),Z1578,Z1578⟩,⟨Z2626,Z6508,Z2626,Z2626⟩,⟨Z4630,Z7440,Z4630,Z4630⟩⟩,⟨⟨Z775,Z5401,Z775,Z775⟩,⟨Z1765,(R (R Z5793 u43 43) u107 107),Z1765,Z1765⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6746 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R Z4839 u76 76) u100 100),(R Z7755 u28 28),(R (R Z4839 u76 76) u100 100),(R (R Z4839 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4989,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R Z5502 u91 91) u127 127),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R u104 Z2080 104),Z5988,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3378,(R Z6891 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5238 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1268 121),(R (R Z5623 u43 43) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2423 u43 43),(R Z6264 u77 77),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3823,Z7193,Z3823,Z3823⟩⟩,⟨⟨Z551,(R Z5340 u100 100),Z551,Z551⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5715,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2667,(R Z6568 u28 28),Z2667,Z2667⟩,⟨(R (R (R Z4742 u43 43) u76 76) u107 107),(R Z7472 u116 116),(R (R (R Z4742 u43 43) u76 76) u107 107),(R (R (R Z4742 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R Z807 u76 76),(R Z5424 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1827,(R (R Z5809 u43 43) u107 107),Z1827,Z1827⟩,⟨(R u121 Z2951 121),(R Z6772 u77 77),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4863 u76 76),(R Z7792 u116 116),(R Z4863 u76 76),(R Z4863 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5020 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,(R (R Z5531 u100 100) u127 127),Z1121,Z1121⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6030,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3430,(R Z6961 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z368 71),Z5266,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1336 u94 94),Z5644,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6336,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4290,(R Z7256 u28 28),Z4290,Z4290⟩⟩,⟨⟨Z657,(R (R Z5364 u43 43) u107 107),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R Z5753 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z6640,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,⟨(R (R Z4787 u76 76) u100 100),(R Z7593 u28 28),(R (R Z4787 u76 76) u100 100),(R (R Z4787 u76 76) u100 100)⟩⟩,⟨⟨Z864,(R (R Z5442 u91 91) u127 127),Z864,Z864⟩,⟨(R Z1919 u69 69),(R Z5828 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4888 u76 76) u127 127),(R Z7840 u116 116),(R (R Z4888 u76 76) u127 127),(R (R Z4888 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5044,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z5575,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,(R Z6108 u77 77),Z2256,Z2256⟩,⟨Z3506,(R Z7061 u77 77),Z3506,Z3506⟩⟩,⟨⟨Z440,(R Z5291 u127 127),Z440,Z440⟩,⟨Z1447,(R (R Z5668 u100 100) u117 117),Z1447,Z1447⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,⟨(R (R Z4518 u43 43) u107 107),(R Z7304 u77 77),(R (R Z4518 u43 43) u107 107),(R (R Z4518 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5384 u43 43) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,Z5776,Z1732,Z1732⟩,⟨Z2836,(R Z6715 u77 77),Z2836,Z2836⟩,⟨(R (R Z4808 u76 76) u91 91),(R Z7734 u28 28),(R (R Z4808 u76 76) u91 91),(R (R Z4808 u76 76) u91 91)⟩⟩,⟨⟨Z907,(R Z5466 u91 91),Z907,Z907⟩,⟨(R u104 Z1962 104),(R Z5851 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6844 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4960 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),(R (R Z5487 u91 91) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2022 71),Z5954,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3322,(R Z6872 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z315 7),(R Z5214 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1225 84),(R (R Z5608 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2308,Z6212,Z2308,Z2308⟩,⟨Z3668,Z7149,Z3668,Z3668⟩⟩,⟨⟨(R Z492 u76 76),(R Z5320 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1600 u91 91),(R (R Z5698 u100 100) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2633,(R Z6526 u116 116),Z2633,Z2633⟩,⟨(R Z4679 u117 117),(R Z7449 u28 28),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩,⟨⟨Z782,(R Z5407 u127 127),Z782,Z782⟩,⟨(R Z1789 u43 43),(R (R Z5797 u43 43) u107 107),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u104 Z2914 104),Z6753,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R (R Z4845 u76 76) u100 100) u117 117),(R (R Z7768 u28 28) u116 116),(R (R (R Z4845 u76 76) u100 100) u117 117),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4998 u100 100) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R (R Z5508 u91 91) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z5998,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z6895,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z336 7),(R Z5246 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5629,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2431,(R Z6280 u77 77),Z2431,Z2431⟩,⟨Z3868,(R Z7200 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z559,Z5350,Z559,Z559⟩,⟨Z1649,(R (R Z5720 u43 43) u107 107),Z1649,Z1649⟩,⟨Z2672,Z6588,Z2672,Z2672⟩,⟨(R Z4748 u76 76),(R Z7488 u116 116),(R Z4748 u76 76),(R Z4748 u76 76)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5428 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R (R (R (R Z5813 u43 43) u107 107) u117 117) u127 127),Z1834,Z1834⟩,⟨(R u121 Z2955 121),(R (R Z6777 u77 77) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4868 u43 43) u76 76) u107 107),Z7797,(R (R (R Z4868 u43 43) u76 76) u107 107),(R (R (R Z4868 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5550 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,Z6044,Z2166,Z2166⟩,⟨Z3449,Z7009,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z389 1),(R Z5273 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R Z5648 u117 117),Z1352,Z1352⟩,⟨(R u104 Z2498 104),Z6348,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z4354 u91 91) u117 117),Z7265,(R (R Z4354 u91 91) u117 117),(R (R Z4354 u91 91) u117 117)⟩⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5371,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u65 Z1701 65),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),Z6650,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4791 u76 76),Z7597,(R Z4791 u76 76),(R Z4791 u76 76)⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5448 u91 91) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5833 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),Z6815,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4892 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z5050 u127 127),Z268,Z268⟩,⟨Z1184,(R Z5580 u127 127),Z1184,Z1184⟩,⟨Z2260,(R Z6130 u28 28),Z2260,Z2260⟩,⟨Z3548,Z7073,Z3548,Z3548⟩⟩,⟨⟨Z456,Z5298,Z456,Z456⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R Z5674 u43 43) u100 100) u107 107),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6424,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4543,(R (R Z7355 u28 28) u77 77),Z4543,Z4543⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5388 u43 43) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z5780,Z1744,Z1744⟩,⟨Z2843,(R Z6729 u116 116),Z2843,Z2843⟩,⟨(R Z4813 u76 76),(R Z7740 u28 28),(R Z4813 u76 76),(R Z4813 u76 76)⟩⟩,⟨⟨Z932,(R Z5471 u91 91),Z932,Z932⟩,⟨(R Z1975 u110 110),Z5855,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3120 u128 128),Z6848,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4937 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4946,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R (R (R Z5476 u43 43) u91 91) u107 107),Z943,Z943⟩,⟨(R u7 Z1995 7),Z5860,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),Z6855,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z288,Z5198,Z288,Z288⟩,⟨Z1206,(R Z5586 u127 127),Z1206,Z1206⟩,⟨(R Z2266 u43 43),(R Z6162 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3633,(R Z7080 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z473,(R Z5307 u117 117),Z473,Z473⟩,⟨Z1555,(R (R (R (R Z5679 u43 43) u100 100) u107 107) u127 127),Z1555,Z1555⟩,⟨(R Z2610 u116 116),(R Z6444 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z4594 u43 43) u107 107),(R (R Z7393 u77 77) u116 116),(R (R Z4594 u43 43) u107 107),(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5393 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z5786,Z1758,Z1758⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6738 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4828 u76 76),(R (R Z7746 u28 28) u116 116),(R Z4828 u76 76),(R Z4828 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4977,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5494 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2070 104),Z5964,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3355,(R Z6883 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5221 u91 91) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5616 u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6232,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3750,(R Z7156 u116 116),Z3750,Z3750⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5326 u91 91) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5703 u100 100) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2659,(R Z6540 u28 28),Z2659,Z2659⟩,⟨(R (R Z4718 u117 117) u127 127),Z7457,(R (R Z4718 u117 117) u127 127),(R (R Z4718 u117 117) u127 127)⟩⟩,⟨⟨Z794,(R Z5417 u127 127),Z794,Z794⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5802 u43 43) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2941 57),Z6758,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z4850 u43 43) u76 76) u107 107),Z7778,(R (R (R Z4850 u43 43) u76 76) u107 107),(R (R (R Z4850 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1103 85),Z5514,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u121 Z2128 121),Z6014,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,(R Z6923 u77 77),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5254 u100 100) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5636,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6308,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R Z4038 u76 76),Z7220,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨Z609,(R Z5356 u100 100),Z609,Z609⟩,⟨(R (R Z1658 u94 94) u128 128),Z5736,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2683,Z6604,Z2683,Z2683⟩,⟨(R (R (R Z4775 u43 43) u76 76) u107 107),(R Z7566 u116 116),(R (R (R Z4775 u43 43) u76 76) u107 107),(R (R (R Z4775 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5818,Z1879,Z1879⟩,⟨(R u121 Z2960 121),Z6789,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4873 u43 43) u76 76) u107 107),(R Z7815 u116 116),(R (R (R Z4873 u43 43) u76 76) u107 107),(R (R (R Z4873 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5036,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5561,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2186,Z6074,Z2186,Z2186⟩,⟨Z3488,Z7038,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5282 u43 43) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5657 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2518 57),Z6370,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4470 u100 100),(R Z7276 u116 116),(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩,⟨⟨Z705,Z5377,Z705,Z705⟩,⟨Z1713,(R Z5764 u117 117),Z1713,Z1713⟩,⟨Z2825,(R Z6694 u116 116),Z2825,Z2825⟩,⟨(R Z4797 u76 76),(R Z7616 u116 116),(R Z4797 u76 76),(R Z4797 u76 76)⟩⟩,⟨⟨Z899,(R (R (R Z5453 u91 91) u100 100) u127 127),Z899,Z899⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5838,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),Z6835,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4898 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4950,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R (R (R (R Z5480 u43 43) u91 91) u107 107) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5864 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z6861 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z295 u69 69),(R Z5204 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1215 84),(R (R Z5594 u100 100) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6184,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3644,(R Z7130 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z485,(R Z5312 u127 127),Z485,Z485⟩,⟨Z1564,(R (R Z5689 u100 100) u117 117),Z1564,Z1564⟩,⟨Z2619,Z6500,Z2619,Z2619⟩,⟨(R (R Z4610 u43 43) u107 107),(R Z7413 u28 28),(R (R Z4610 u43 43) u107 107),(R (R Z4610 u43 43) u107 107)⟩⟩,⟨⟨Z770,Z5397,Z770,Z770⟩,⟨(R Z1762 u100 100),(R (R Z5790 u43 43) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6742,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4836 u76 76),(R Z7751 u28 28),(R Z4836 u76 76),(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4983,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1054 85),(R (R Z5499 u91 91) u117 117),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5976,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z329 71),(R Z5234 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5620 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2347 u77 77),(R Z6252 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3757,(R Z7184 u77 77),Z3757,Z3757⟩⟩,⟨⟨Z547,(R Z5336 u117 117),Z547,Z547⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5707 u100 100) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2663 u116 116),(R Z6560 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R Z4739 u76 76) u100 100),(R Z7466 u116 116),(R (R Z4739 u76 76) u100 100),(R (R Z4739 u76 76) u100 100)⟩⟩,⟨⟨Z804,(R Z5421 u91 91),Z804,Z804⟩,⟨Z1821,(R (R (R Z5806 u43 43) u107 107) u127 127),Z1821,Z1821⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6764 u77 77),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R (R (R Z4859 u43 43) u76 76) u107 107),Z7783,(R (R (R Z4859 u43 43) u76 76) u107 107),(R (R (R Z4859 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5017 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1112 85),Z5519,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z2145,(R Z6024 u116 116),Z2145,Z2145⟩,⟨Z3425,Z6939,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5259 u43 43) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1317,Z5641,Z1317,Z1317⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6322,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4246,(R Z7250 u28 28),Z4246,Z4246⟩⟩,⟨⟨Z652,(R Z5360 u100 100),Z652,Z652⟩,⟨(R u1 Z1672 1),Z5744,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2731,Z6628,Z2731,Z2731⟩,⟨(R Z4782 u76 76),(R Z7589 u28 28),(R Z4782 u76 76),(R Z4782 u76 76)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5438 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z5825,Z1898,Z1898⟩,⟨(R u121 Z2964 121),Z6799,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4882 u76 76) u127 127),(R Z7830 u116 116),(R (R Z4882 u76 76) u127 127),(R (R Z4882 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5041 u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5571 u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2253,Z6092,Z2253,Z2253⟩,⟨Z3501,Z7049,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z427 65),(R Z5288 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1435 84),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4494 u100 100),(R Z7292 u116 116),(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5381 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z5770 u117 117),Z1724,Z1724⟩,⟨Z2829,(R Z6710 u116 116),Z2829,Z2829⟩,⟨(R (R Z4802 u76 76) u91 91),(R Z7716 u116 116),(R (R Z4802 u76 76) u91 91),(R (R Z4802 u76 76) u91 91)⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5463 u91 91) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1954 104),(R Z5846 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6840 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R (R Z4902 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4954 u91 91) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R (R Z5484 u91 91) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2018 71),(R Z5869 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z6867 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z305 7),(R Z5211 u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1221 84),Z5600,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6202,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3651,Z7141,Z3651,Z3651⟩⟩,⟨⟨(R Z489 u76 76),(R Z5317 u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1579,(R Z5695 u100 100),Z1579,Z1579⟩,⟨Z2629,Z6512,Z2629,Z2629⟩,⟨(R Z4646 u127 127),(R Z7444 u28 28),(R Z4646 u127 127),(R Z4646 u127 127)⟩⟩,⟨⟨Z777,Z5403,Z777,Z777⟩,⟨Z1771,(R (R Z5794 u43 43) u107 107),Z1771,Z1771⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6748 u77 77),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R (R (R (R Z4840 u43 43) u76 76) u100 100) u107 107),(R Z7763 u28 28),(R (R (R (R Z4840 u43 43) u76 76) u100 100) u107 107),(R (R (R (R Z4840 u43 43) u76 76) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4990 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R Z5504 u91 91) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5990 u28 28),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3382,Z6892,Z3382,Z3382⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5239,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1270 121),(R (R (R Z5624 u43 43) u107 107) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2425,(R Z6266 u77 77),Z2425,Z2425⟩,⟨Z3824,Z7194,Z3824,Z3824⟩⟩,⟨⟨Z553,(R (R Z5343 u43 43) u107 107),Z553,Z553⟩,⟨Z1637,(R (R Z5717 u43 43) u107 107),Z1637,Z1637⟩,⟨Z2668,Z6572,Z2668,Z2668⟩,⟨(R Z4743 u76 76),(R Z7477 u116 116),(R Z4743 u76 76),(R Z4743 u76 76)⟩⟩,⟨⟨(R Z809 u76 76),(R Z5425 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1828,(R (R (R Z5810 u43 43) u107 107) u127 127),Z1828,Z1828⟩,⟨(R u121 Z2952 121),(R Z6773 u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4865 u76 76),Z7793,(R Z4865 u76 76),(R Z4865 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5021 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z5540,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6032,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3441,(R Z6994 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5267 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1337 u94 94),Z5645,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u104 Z2485 104),Z6340,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R Z4298 u117 117),Z7257,(R Z4298 u117 117),(R Z4298 u117 117)⟩⟩,⟨⟨Z663,Z5367,Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R Z5754 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6644,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,⟨(R Z4788 u76 76),(R Z7594 u28 28),(R Z4788 u76 76),(R Z4788 u76 76)⟩⟩,⟨⟨Z869,(R (R Z5443 u91 91) u100 100),Z869,Z869⟩,⟨(R (R Z1920 u69 69) u117 117),Z5829,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6810,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4889 u76 76),(R Z7849 u116 116),(R Z4889 u76 76),(R Z4889 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5045,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5576 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,Z6114,Z2257,Z2257⟩,⟨Z3545,(R Z7064 u77 77),Z3545,Z3545⟩⟩,⟨⟨Z446,Z5293,Z446,Z446⟩,⟨Z1459,(R Z5670 u100 100),Z1459,Z1459⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6418,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4530,(R (R Z7305 u77 77) u116 116),Z4530,Z4530⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5385 u43 43) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1734,Z5777,Z1734,Z1734⟩,⟨Z2837,Z6716,Z2837,Z2837⟩,⟨(R (R Z4810 u76 76) u91 91),(R Z7735 u28 28),(R (R Z4810 u76 76) u91 91),(R (R Z4810 u76 76) u91 91)⟩⟩,⟨⟨Z910,(R Z5467 u91 91),Z910,Z910⟩,⟨(R u104 Z1963 104),(R Z5852 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3107,(R Z6845 u28 28),Z3107,Z3107⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4961 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1013 84),(R Z5489 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2023 71),Z5956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z316 7),(R Z5215 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1226 84),Z5609,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,Z6220,Z2310,Z2310⟩,⟨Z3670,(R Z7150 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z493,(R Z5322 u91 91),Z493,Z493⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5699 u100 100),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2652,(R Z6528 u116 116),Z2652,Z2652⟩,⟨Z4683,(R Z7450 u28 28),Z4683,Z4683⟩⟩,⟨⟨Z783,Z5409,Z783,Z783⟩,⟨(R Z1790 u43 43),(R (R (R Z5798 u43 43) u107 107) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u104 Z2920 104),(R Z6754 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z4846 u76 76) u100 100),Z7769,(R (R Z4846 u76 76) u100 100),(R (R Z4846 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5000 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5509 u100 100),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6000,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3388,Z6897,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u91 91),Z5630,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6284 u77 77),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z3974 u76 76),Z7207,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z561,(R Z5351 u127 127),Z561,Z561⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5721 u43 43) u107 107) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2674,Z6592,Z2674,Z2674⟩,⟨(R Z4749 u76 76),(R Z7491 u28 28),(R Z4749 u76 76),(R Z4749 u76 76)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5429 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1838,(R (R Z5814 u43 43) u107 107),Z1838,Z1838⟩,⟨(R u121 Z2956 121),(R Z6783 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4869 u43 43) u76 76) u107 107),Z7799,(R (R (R Z4869 u43 43) u76 76) u107 107),(R (R (R Z4869 u43 43) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5027 u43 43) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5552 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨Z3469,Z7018,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z392 1),Z5275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,(R (R Z5649 u117 117) u127 127),Z1353,Z1353⟩,⟨(R (R Z2503 u110 110) u128 128),Z6352,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4361 u91 91),Z7269,(R Z4361 u91 91),(R Z4361 u91 91)⟩⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z5373 u43 43) u107 107),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5758 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),Z6652,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4792 u76 76),Z7598,(R Z4792 u76 76),(R Z4792 u76 76)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5449 u91 91) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,(R (R Z5834 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z6816 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4893 u76 76) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5051 u117 117),Z269,Z269⟩,⟨Z1197,(R Z5581 u117 117),Z1197,Z1197⟩,⟨Z2261,(R Z6132 u28 28),Z2261,Z2261⟩,⟨Z3550,Z7074,Z3550,Z3550⟩⟩,⟨⟨Z459,(R Z5299 u117 117),Z459,Z459⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R Z5675 u43 43) u100 100) u107 107),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2596,Z6428,Z2596,Z2596⟩,⟨(R Z4551 u127 127),(R Z7366 u77 77),(R Z4551 u127 127),(R Z4551 u127 127)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5389 u43 43) u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R Z5782 u127 127),Z1746,Z1746⟩,⟨Z2850,Z6731,Z2850,Z2850⟩,⟨(R (R (R Z4817 u43 43) u76 76) u107 107),(R Z7741 u28 28),(R (R (R Z4817 u43 43) u76 76) u107 107),(R (R (R Z4817 u43 43) u76 76) u107 107)⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5472 u91 91) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1977,(R Z5856 u127 127),Z1977,Z1977⟩,⟨(R (R Z3123 u116 116) u128 128),Z6849,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28895 ok28895)
