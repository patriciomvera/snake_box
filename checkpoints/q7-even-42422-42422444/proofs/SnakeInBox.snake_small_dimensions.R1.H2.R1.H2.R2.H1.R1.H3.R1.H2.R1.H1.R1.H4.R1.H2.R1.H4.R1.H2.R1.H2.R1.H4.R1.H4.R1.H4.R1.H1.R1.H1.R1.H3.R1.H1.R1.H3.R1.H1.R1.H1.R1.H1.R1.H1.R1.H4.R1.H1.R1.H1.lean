import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890277923356683) (lf 1071978769453793374) (lf 57349)) (node (lf 18143888220177) (lf 1035922479140896812) (lf 18143888220177) (lf 18143888220177)) (node (lf 125908377182403) (lf 9150621005030519259220) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974385) (lf 828755799320117260) (lf 1974385) (lf 1974385))) (node (node (lf 221195) (lf 8486204919017992585240) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 8486511179185817124916) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 1103489670912180246) (lf 7449747535) (lf 7449747535)) (node (lf 69826907979838) (lf 909808495569223700) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 936845489248239752) (lf 1080947480969412632) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416605713) (lf 1117018059967332406) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716375) (lf 8191020976244990836744) (lf 16577716375) (lf 16577716375)) (node (lf 3162411) (lf 7231979445490303877146) (lf 3162411) (lf 3162411))) (node (node (lf 101715094462601) (lf 8043645193033766928412) (lf 101715094462601) (lf 101715094462601)) (node (lf 32438948806682) (lf 8486529200181396406336) (lf 32438948806682) (lf 32438948806682)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 1035911486239457304) (lf 999889283538534436) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1204359) (lf 136348502523976) (lf 8191291225207982391364) (lf 1204359)) (node (lf 11208532131) (lf 1008900882987483180) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 8855473106447699329120) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1153054011731607728) (lf 7453340366678639755276) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 112711552835717) (lf 6862999526919656341528) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 981886979388424246) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192783) (lf 134701181108260) (lf 62128917192783) (lf 62128917192783)) (node (lf 3318163) (lf 1071939182068498454) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 8412697165899917639704) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 1026922976333332538) (lf 132504104607917) (lf 132504104607917)) (node (lf 51683154083866) (lf 7674539163777948139528) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227975) (lf 1071947978161569824) (lf 3227975) (lf 3227975))) (node (node (lf 120407194837147) (lf 9150539909450900865052) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705591) (lf 1008922871206674504) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808365607) (lf 5682263784414951669772) (lf 61029808365607) (lf 61029808365607)) (node (lf 1008892084880637963) (lf 882796791127900198) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 4630683653) (lf 1080983764853276683) (lf 4630683653) (lf 4630683653)) (node (lf 11611185315) (lf 864790089333997620) (lf 11611185315) (lf 11611185315)) (node (lf 113813212455107) (lf 1103463281693196296) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 6124994653782087483412) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 954846689523843096) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 116553870278710) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 1103489673596534846) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260687) (lf 882787995034877974) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283283) (lf 9150666008041444212760) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 9150620990736868098106) (lf 12550824083) (lf 12550824083)) (node (lf 12913153249393756454942) (lf 7231862342004387381256) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3318163) (lf 130854232637472) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1035913684658733084) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1080990361923141704) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129454243913) (lf 828744804203675660) (lf 62129454243913) (lf 62129454243913)) (node (lf 1116987273641295883) (lf 93465468256298) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 319495) (lf 125352782102539) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 9150503893848021368884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43985633099788) (lf 1103472078054785036) (lf 43985633099788) (lf 43985633099788)) (node (lf 2040055) (lf 747678906701889556) (lf 2040055) (lf 2040055))) (node (node (lf 1140957193) (lf 837753102030815256) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1026937269984591926) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 6493884492663606050824) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 84667093221402) (lf 3277083) (lf 3277083))) (node (node (lf 10256524826167014998022) (lf 837755296490635292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 531458844581576742) (lf 8265096213702441074752) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 17248821471) (lf 7674638242969750470664) (lf 17248821471) (lf 17248821471)) (node (lf 126452897726475) (lf 1071967769371164704) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 6375612447) (lf 1008900880973873196) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 130857051963562) (lf 8781343810401557757964) (lf 130857051963562) (lf 130857051963562)) (node (lf 123151745204235) (lf 1071961177267748926) (lf 123151745204235) (lf 123151745204235))))) (node (node (node (node (lf 548869) (lf 1080969471201902603) (lf 882809987549134910) (lf 548869)) (node (lf 35736342700049) (lf 8265060173910305767468) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182341) (lf 1117009264277127252) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454063665) (lf 765688909446594572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217805837) (lf 6641602569237720039448) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275492) (lf 8855464075059188760628) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989319) (lf 1103475377529241626) (lf 6375989319) (lf 6375989319)) (node (lf 17249018049) (lf 1071938082557460500) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570207763) (lf 8265060162915189489688) (lf 5570207763) (lf 5570207763)) (node (lf 11216124826914795126800) (lf 1117024657037197366) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1745049) (lf 6124994647185017716744) (lf 1745049) (lf 1745049)) (node (lf 3178801) (lf 84669375234074) (lf 3178801) (lf 3178801))) (node (node (lf 10268876937) (lf 9150449837458353291292) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 8855473088855513284672) (lf 102816351084699) (lf 102816351084699)) (node (lf 57181383442468) (lf 909801896486158344) (lf 57181383442468) (lf 57181383442468)) (node (lf 1116976278524854283) (lf 828759099599880230) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 1597587) (lf 1008918473160097803) (lf 111057654333510) (lf 1597587)) (node (lf 11476983971) (lf 1116987274044571692) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 1117015861346893920) (lf 57729796874311) (lf 57729796874311)) (node (lf 974899) (lf 882782499758440460) (lf 974899) (lf 974899))) (node (node (lf 918828891648401540) (lf 7822230218754297856024) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550758563) (lf 1116994970222805046) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 134701583761450) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260681) (lf 747680008495218710) (lf 3260681) (lf 3260681))) (node (node (lf 46732801122323) (lf 8412724187497681911832) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 7822338323837052616762) (lf 16174686353) (lf 16174686353)) (node (lf 122610245001371) (lf 765686706262507528) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162443) (lf 101166881308704) (lf 3162443) (lf 3162443))) (node (node (lf 102815008776339) (lf 8486484144393913319452) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405471) (lf 1117009263874179144) (lf 106115691405471) (lf 106115691405471)) (node (lf 4353927054535982596134) (lf 6272559594774731063308) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 1035913683047514123) (lf 91266445000742) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 11074084997) (lf 1026943869403299936) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 8486367063997741006900) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980291) (lf 1103473177297993736) (lf 13758980291) (lf 13758980291)) (node (lf 2040053) (lf 675621314945531924) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 1035911484024471576) (lf 1187975) (lf 1187975)) (node (lf 96768634470564) (lf 126450682888246) (lf 96768634470564) (lf 96768634470564)) (node (lf 8855446076609906966672) (lf 134703328591940) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195157) (lf 936831191234428950) (lf 3195157) (lf 3195157))) (node (node (lf 117110136316053) (lf 7822194192156302082076) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557179412) (lf 918839882200711232) (lf 3557179412) (lf 3557179412)) (node (lf 15101321435) (lf 6494001586253917896712) (lf 15101321435) (lf 15101321435)) (node (lf 3342697) (lf 936853181466918944) (lf 3342697) (lf 3342697))) (node (node (lf 15944663597068) (lf 7527082324569524437036) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115624272048) (lf 131949851967560) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500738633) (lf 8781325796003048243212) (lf 66527500738633) (lf 66527500738633)) (node (lf 864790088797028363) (lf 855780690921766960) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 1368199) (lf 126452293746699) (lf 1368199) (lf 1368199)) (node (lf 10847144912193109417990) (lf 8412670159695316156468) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 134699570216972) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121139304) (lf 792714905257377812) (lf 8121139304) (lf 8121139304))) (node (node (lf 2214731785) (lf 8265006119719660945432) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 116556688949302) (lf 11879702695) (lf 11879702695)) (node (lf 5704925252) (lf 7453115184498247565320) (lf 5704925252) (lf 5704925252)) (node (lf 3211553) (lf 828753601236353050) (lf 3211553) (lf 3211553))) (node (node (lf 10671562903) (lf 954848888547098652) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 9150539929242110165056) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 101164197134344) (lf 6913040483) (lf 6913040483)) (node (lf 864774700399067160) (lf 130849266532384) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 4228112407) (lf 837764093523214380) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181763) (lf 9150666036628746534988) (lf 42336097181763) (lf 42336097181763)) (node (lf 69826572574799) (lf 882782497342226444) (lf 69826572574799) (lf 69826572574799)) (node (lf 864793387331960843) (lf 999906881764573252) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 286739) (lf 116557292929096) (lf 1071961172301365310) (lf 286739)) (node (lf 87045020344130017658339344) (lf 9150503889449974857772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276495052932) (lf 8486529214475047567450) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129386946608) (lf 855785093665898508) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 81000834017453136398098442) (lf 7527046284777389129752) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882259080) (lf 9150620987438333214772) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966989007) (lf 16442245152) (lf 14966989007) (lf 14966989007)) (node (lf 1157561459784024256) (lf 7010456384819777716246) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10134659219) (lf 8043735262827291246616) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 7822284280641524072506) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950549) (lf 7674521149379438624776) (lf 16711950549) (lf 16711950549)) (node (lf 3309873) (lf 8781587012478017601562) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 1026906483658915868) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 1080969472141819968) (lf 102816283967642) (lf 102816283967642)) (node (lf 134155788370116) (lf 1071931485487415304) (lf 134155788370116) (lf 134155788370116)) (node (lf 810733698323546123) (lf 909828290939273254) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 872488965) (lf 1117004865827602443) (lf 130849266532422) (lf 872488965)) (node (lf 15235113123) (lf 981883680853508148) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 9150666049822886068324) (lf 44535120437257) (lf 44535120437257)) (node (lf 64877763379250) (lf 1071933684510670860) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 253969) (lf 8486313005409049673752) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 954868679756480566) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 134701986414640) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195149) (lf 909828289865531414) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 1008889887871205400) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 954865384040333370) (lf 3691421747) (lf 3691421747)) (node (lf 122060489179290) (lf 882780298318970888) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211601) (lf 1071953475719790624) (lf 3211601) (lf 3211601))) (node (node (lf 837756402579759250) (lf 8486511165991677591580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864796144299262110) (lf 119855223881800) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720846502) (lf 7231790286609372577804) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85770362912779) (lf 792726997603581994) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 13221601413) (lf 1080987063388209163) (lf 13221601413) (lf 13221601413)) (node (lf 15369347237) (lf 1008905279020531764) (lf 15369347237) (lf 15369347237)) (node (lf 14698504387) (lf 1103489669972656136) (lf 14698504387) (lf 14698504387)) (node (lf 2023543) (lf 693635711173345300) (lf 2023543) (lf 2023543))) (node (node (lf 1302663) (lf 7084387477402337886232) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 954875276826345526) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 134703731245130) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 936831192845123606) (lf 3211543) (lf 3211543))) (node (node (lf 117110136283269) (lf 810733699665920028) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 1116998268757803072) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008928926708908190) (lf 747672309632122888) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342703) (lf 107756837699616) (lf 3342703) (lf 3342703))) (node (node (lf 10537353364) (lf 9150395803058917769260) (lf 10537353364) (lf 10537353364)) (node (lf 140750441873584) (lf 8855392030659290234956) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040878283) (lf 828747003226963980) (lf 16040878283) (lf 16040878283)) (node (lf 1116991672695062580) (lf 936845484885590064) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 9740205138888510980100) (lf 6346382606463792283672) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 954862085505450036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936861435992506508) (lf 1103473178103300116) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130745) (lf 101165002719252) (lf 16712130745) (lf 16712130745))) (node (node (lf 5436088337) (lf 9150449835259330035736) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 1117012562409111606) (lf 12819226795) (lf 12819226795)) (node (lf 14295916741) (lf 5682263782215928414216) (lf 14295916741) (lf 14295916741)) (node (lf 3195173) (lf 7674611231267590848538) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768341) (lf 1116978477548355612) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184537) (lf 8855419045659984740416) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876195) (lf 101164197412872) (lf 1876195) (lf 1876195)) (node (lf 918817891967762443) (lf 792723701350400036) (lf 918817891967762443) (lf 918817891967762443))) (node (node (lf 12819095707) (lf 7527136367765052981292) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 981901275455766612) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503521126143398363182) (lf 999876089398689804) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 981886979388424203) (lf 12348883014) (lf 981886979388424203) (lf 981886979388424203))))) (node (node (node (node (lf 1106053) (lf 125351037042699) (lf 936856480001867844) (lf 1106053)) (node (lf 2617548835) (lf 954857687458938924) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 9150666044325327929434) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 141303419117745) (lf 101164465848332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 112710479126669) (lf 8412490000317058220056) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994466657705893576714) (lf 1116991672091082804) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040845519) (lf 1103478676735262756) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 82468069965846) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 8855392002071987912728) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 8486367067296275890234) (lf 12953460909) (lf 12953460909)) (node (lf 136354475966616) (lf 6125012661583527231496) (lf 136354475966616) (lf 136354475966616)) (node (lf 3195205) (lf 90166933094432) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957988797898440714) (lf 8043735265026314502172) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738356211759) (lf 1035940071326974024) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 936823496263729160) (lf 1892455) (lf 1892455)) (node (lf 85766739034123) (lf 1071957877524906022) (lf 85766739034123) (lf 85766739034123)))) (node (node (node (lf 1409392645) (lf 1117009263874179083) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 1116991671687888948) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 1080990362862747750) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 8781559983183671934988) (lf 2007219) (lf 2007219))) (node (node (lf 253963) (lf 837753097467379736) (lf 253963) (lf 253963)) (node (lf 26391299309580) (lf 1035933474257109046) (lf 26391299309580) (lf 26391299309580)) (node (lf 132506252353743) (lf 134704134553680) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326221) (lf 1071957876451164182) (lf 3326221) (lf 3326221))) (node (node (lf 86321931657363) (lf 1026904286380720152) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550840499) (lf 9150593969139103825978) (lf 12550840499) (lf 12550840499)) (node (lf 69825498701915) (lf 74773770272776) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162463) (lf 111063023042592) (lf 3162463) (lf 3162463))) (node (node (lf 981886983952621714) (lf 8855464061865049227292) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356162593) (lf 1035953265466703944) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243941) (lf 8191020978444014092300) (lf 62129454243941) (lf 62129454243941)) (node (lf 1008900880973791243) (lf 7453340383171314171946) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 7231862348606289805445) (lf 123153758814219) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 1116991671688036404) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 134699302060040) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 81368558338068) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695903) (lf 8412553050711841521688) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1117004865827602486) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 5534653800828964536328) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 765696601867157530) (lf 3326231) (lf 3326231))) (node (node (lf 7822230218758660702340) (lf 8486313007608072929308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 8855355995265201438784) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510329888) (lf 8781397851398063046664) (lf 6510329888) (lf 6510329888)) (node (lf 83571943604235) (lf 114354578571296) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 1302559) (lf 94562832269356) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 8412724216084984234060) (lf 5033746499) (lf 5033746499)) (node (lf 15973761226) (lf 7453178237092054122508) (lf 15973761226) (lf 15973761226)) (node (lf 105557411676171) (lf 909831590682116158) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 10268778629) (lf 702645109585575960) (lf 10268778629) (lf 10268778629)) (node (lf 12416589991) (lf 8855419039062914973748) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 134700107087892) (lf 1695823) (lf 1695823)) (node (lf 2097396) (lf 909808493555925012) (lf 2097396) (lf 2097396))) (node (node (lf 14026940557) (lf 981868287690866712) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 1117015860944044086) (lf 16040583343) (lf 16040583343)) (node (lf 1728663) (lf 7231790284410349322248) (lf 1728663) (lf 1728663)) (node (lf 3227943) (lf 855785094605422618) (lf 3227943) (lf 3227943))) (node (node (lf 17593863946260) (lf 9150422815860589019164) (lf 17593863946260) (lf 17593863946260)) (node (lf 34638576050203) (lf 8486511185782886891584) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 7674701293364533772296) (lf 15504007363) (lf 15504007363)) (node (lf 981868287690473483) (lf 101166076461092) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 14966841503) (lf 864785694911365164) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115941660810297348) (lf 8486529211176512684116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194287) (lf 828753600296828940) (lf 16175194287) (lf 16175194287)) (node (lf 102263037575179) (lf 1071967774337515594) (lf 102263037575179) (lf 102263037575179)))))) (node (node (node (node (node (lf 90117) (lf 1008911876090232843) (lf 130854232637544) (lf 90117)) (node (lf 35736342732825) (lf 1116987273641525292) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 1035944470984310868) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856913489) (lf 7010528436916257636364) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352267) (lf 8855139800492854706200) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 8855446060660679245876) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 134700241305622) (lf 5302214727) (lf 5302214727)) (node (lf 69826371108926) (lf 8191291198819703324692) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1204243) (lf 1116976278525247512) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 125352782102582) (lf 62126769446957) (lf 62126769446957)) (node (lf 135254830104726) (lf 666607518621007880) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195179) (lf 7674701303260138422298) (lf 3195179) (lf 3195179))) (node (node (lf 10268893321) (lf 8412580074508629049372) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276715) (lf 8855464081656258527296) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139264581) (lf 8191237149027105013768) (lf 57731139264581) (lf 57731139264581)) (node (lf 1035911484024225803) (lf 90166933372964) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 1335431) (lf 9060728904) (lf 936856481612562500) (lf 1335431)) (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 9150621011627589025888) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753663295664) (lf 7674701295563557027852) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 112711552966797) (lf 7084360455804573614104) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611234467) (lf 1008908577555300406) (lf 11611234467) (lf 11611234467)) (node (lf 53331750395977) (lf 134702523793446) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178761) (lf 828753600967917590) (lf 3178761) (lf 3178761))) (node (node (lf 7748434236364146507923) (lf 8486484142194890063896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1080966172667084858) (lf 132503030833297) (lf 132503030833297)) (node (lf 51683154018330) (lf 693629116385280008) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260743) (lf 855777391849848864) (lf 3260743) (lf 3260743))) (node (node (lf 102814874558611) (lf 954848891365916700) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216672815) (lf 1026937269984591944) (lf 69823216672815) (lf 69823216672815)) (node (lf 56631493189671) (lf 666609712812425228) (lf 56631493189671) (lf 56631493189671)) (node (lf 1026906486007955484) (lf 882796793409601574) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 4630814725) (lf 1117012562409111563) (lf 4630814725) (lf 4630814725)) (node (lf 12148056227) (lf 7822284277342989189172) (lf 12148056227) (lf 12148056227)) (node (lf 120410416455883) (lf 1103464381204840456) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 828744804740546580) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 981868287690719256) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 119852807815222) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670284) (lf 1103496270666399806) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293455) (lf 7674728322658879438870) (lf 3293455) (lf 3293455))) (node (node (lf 86321931657349) (lf 1080947481909264408) (lf 86321931657349) (lf 86321931657349)) (node (lf 837768498751226002) (lf 1035930177333149754) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 105785658228184424664121374) (lf 738665110377365512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342687) (lf 882809985133166624) (lf 3342687) (lf 3342687))) (node (node (lf 18143888187405) (lf 9150666010240467468316) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744825) (lf 1117019159478976584) (lf 141300197744825) (lf 141300197744825)) (node (lf 66527500755017) (lf 7010438364923710062604) (lf 66527500755017) (lf 66527500755017)) (node (lf 94566456066059) (lf 101166881488944) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 581639) (lf 1080990361923141643) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 918833288486420532) (lf 30239724199971) (lf 30239724199971)) (node (lf 42336164282380) (lf 1103475376589717516) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023655) (lf 747678908983590932) (lf 2023655) (lf 2023655))) (node (node (lf 2214731789) (lf 864774696171208728) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 1035944469373550646) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 828739306377019400) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 909811792090497050) (lf 3293467) (lf 3293467))) (node (node (lf 10256632915856673923078) (lf 864776894657511452) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 531458844581576726) (lf 8412670166292385923136) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 17248821457) (lf 792708308187611144) (lf 17248821457) (lf 17248821457)) (node (lf 136348502523915) (lf 999913472794427424) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 2080595991) (lf 1116987273641377836) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1026932873683042380) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 792710503452639244) (lf 1957999) (lf 1957999)) (node (lf 131948911968267) (lf 107764488126532) (lf 131948911968267) (lf 131948911968267))))) (node (node (node (node (lf 155659) (lf 1116998268757737483) (lf 909831583300108350) (lf 155659)) (node (lf 53328528744465) (lf 8412634126500250615852) (lf 53328528744465) (lf 53328528744465)) (node (lf 1026937276964839618) (lf 8412724223781565628506) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129789796432) (lf 792710504929165324) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 80999653353768227677749252) (lf 774702702415675416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 9150611980239078457396) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 134700509741082) (lf 7449731143) (lf 7449731143)) (node (lf 17248952545) (lf 693636808134836246) (lf 17248952545) (lf 17248952545))) (node (node (lf 1812127763) (lf 8412634115505134338072) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 131949851967542) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2040033) (lf 828744803935240200) (lf 2040033) (lf 2040033)) (node (lf 3211569) (lf 7674755346455666966554) (lf 3211569) (lf 3211569))) (node (node (lf 12416393365) (lf 864776898818342940) (lf 12416393365) (lf 12416393365)) (node (lf 104466155454634) (lf 9150620994035402981440) (lf 104466155454634) (lf 104466155454634)) (node (lf 55531914428452) (lf 936823494653034504) (lf 55531914428452) (lf 55531914428452)) (node (lf 83571944439832) (lf 855785095410728998) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 1597603) (lf 1026932874287022156) (lf 114356189265990) (lf 1597603)) (node (lf 12013854883) (lf 98960878780468) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 8855473108646722584676) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 909804095509413900) (lf 811091) (lf 811091))) (node (node (lf 918828892453732493) (lf 8043591147639215128600) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837765199746654370) (lf 102263037575222) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750363153) (lf 134702523875376) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293449) (lf 7010528442413815775254) (lf 3293449) (lf 3293449))) (node (node (lf 29139004497941) (lf 8486511163792654336024) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607889) (lf 9150503897146556252218) (lf 132504104607889) (lf 132504104607889)) (node (lf 120410684874907) (lf 792708304429383688) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 96761721258016) (lf 3195211) (lf 3195211))) (node (node (lf 120407194820755) (lf 8855419025868775440412) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144299262110) (lf 116556688949320) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526567) (lf 6493920523659648335884) (lf 131407143526567) (lf 131407143526567)) (node (lf 1080949679992307723) (lf 8781587019075087368230) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 13221568645) (lf 1026943867054456843) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436579) (lf 8855301945472603127860) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698520779) (lf 1103478674856214536) (lf 14698520779) (lf 14698520779)) (node (lf 2007269) (lf 828747003763834900) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 1080947480969265176) (lf 1302673) (lf 1302673)) (node (lf 96768634470540) (lf 131948912115766) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080987069898670224) (lf 134704133701702) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227925) (lf 999881586957139990) (lf 3227925) (lf 3227925))) (node (node (lf 99516339626117) (lf 9150359765465805717532) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140413874196) (lf 954868679756546112) (lf 29140413874196) (lf 29140413874196)) (node (lf 123710025195679) (lf 828753600028393480) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244399) (lf 999903577189629984) (lf 3244399) (lf 3244399))) (node (node (lf 17594132365324) (lf 7822230229749414133804) (lf 17594132365324) (lf 17594132365324)) (node (lf 1153027620231119024) (lf 136347898544200) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642313) (lf 6125012663782550487052) (lf 66528037642313) (lf 66528037642313)) (node (lf 98965106786356) (lf 7453340386469849055280) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 1122313) (lf 1117024657037197323) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 8486457135990288580660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1103496267310956556) (lf 112713566560397) (lf 112713566560397)) (node (lf 991350) (lf 855785094202769428) (lf 991350) (lf 991350))) (node (node (lf 3288473609) (lf 8412580072309605793816) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1008926169741606966) (lf 12819243183) (lf 12819243183)) (node (lf 5704925204) (lf 7674476113383164837896) (lf 5704925204) (lf 5704925204)) (node (lf 3244321) (lf 828755800259641370) (lf 3244321) (lf 3244321))) (node (node (lf 10671546515) (lf 981870486713974812) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 954868682575216704) (lf 16711622837) (lf 16711622837)) (node (lf 6778806339) (lf 909828288926007304) (lf 6778806339) (lf 6778806339)) (node (lf 864774695634010123) (lf 828753601907441700) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 6375596055) (lf 9150422824656682041388) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 1080976069211586636) (lf 55530505150531) (lf 55530505150531)) (node (lf 69826572574767) (lf 76970511826956) (lf 69826572574767) (lf 69826572574767)) (node (lf 102263641669690) (lf 107764488405060) (lf 102263641669690) (lf 102263641669690))))) (node (node (node (node (lf 548883) (lf 123154362794056) (lf 936853183077679166) (lf 548883)) (node (lf 87046200935750735069642768) (lf 918828890439909420) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 8855464095949909688410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141303419363537) (lf 909828289194442764) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 95117487743109) (lf 7822194189957278826520) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 1035926878798266420) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 134704133701664) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 7453178242589612261398) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 8265096191712208519192) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 8043645209526441345082) (lf 12953460911) (lf 12953460911)) (node (lf 15101239449) (lf 675614717875765256) (lf 15101239449) (lf 15101239449)) (node (lf 3162431) (lf 8781650062872800903194) (lf 3162431) (lf 3162431))) (node (node (lf 50031738724379) (lf 1116978477548503068) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1116998269160849472) (lf 1564735) (lf 1564735)) (node (lf 134155788370084) (lf 7674755336560062316552) (lf 134155788370084) (lf 134155788370084)) (node (lf 85765531074571) (lf 936849888703545382) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 1409359877) (lf 112158642372619) (lf 999913473465630800) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1008905279020384308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 1080989263351119972) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023669) (lf 7674755338759085572108) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 8855247886883911794712) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 981890277923356726) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461298454544) (lf 134703329247300) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244301) (lf 936849887629803542) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122309) (lf 8486529178191163850776) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 8855419042361449857082) (lf 3959857203) (lf 3959857203)) (node (lf 120410617757850) (lf 74771488571400) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244369) (lf 104465953177632) (lf 3244369) (lf 3244369))) (node (node (lf 981871590655615122) (lf 8855446047466539712540) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105565935485086) (lf 1026943867054456904) (lf 105565935485086) (lf 105565935485086)) (node (lf 130857387704486) (lf 666609715362562060) (lf 130857387704486) (lf 130857387704486)) (node (lf 837764092583575563) (lf 792726999885283370) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 1026919677798449204) (lf 12148056197) (lf 12148056197)) (node (lf 981897982156300482) (lf 134699301781512) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523817079) (lf 101165002129428) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 837753098406936600) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1008918473160097846) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 134704133898320) (lf 1745107) (lf 1745107)) (node (lf 3227927) (lf 8781587010278994346006) (lf 3227927) (lf 3227927))) (node (node (lf 6641530511650192507012) (lf 8043591149838238384156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 105561572573248) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843297) (lf 7453232278088559411208) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 936856480001851424) (lf 3252619) (lf 3252619))) (node (node (lf 10537353356) (lf 810742499382820908) (lf 10537353356) (lf 10537353356)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (node (lf 16040878251) (lf 7010456379322219577356) (lf 16040878251) (lf 16040878251)) (node (lf 1116991671687872523) (lf 96764003139632) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 9740205143286557491204) (lf 6641530511643681980440) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 8265123228703135580212) (lf 11879637157) (lf 11879637157)) (node (lf 114362968260748) (lf 1103478675661520916) (lf 114362968260748) (lf 114362968260748)) (node (lf 17249018041) (lf 855765300040679444) (lf 17249018041) (lf 17249018041))) (node (node (lf 5436219409) (lf 864774699795087384) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 119855223881782) (lf 16040452267) (lf 16040452267)) (node (lf 14295802005) (lf 666607513789169672) (lf 14295802005) (lf 14295802005)) (node (lf 3227941) (lf 8191120065332397817882) (lf 3227941) (lf 3227941))) (node (node (lf 13745439023113) (lf 85770363125788) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 9150566950839874437184) (lf 16711622809) (lf 16711622809)) (node (lf 15369789635) (lf 1071957875511640072) (lf 15369789635) (lf 15369789635)) (node (lf 954846692946640920) (lf 855785095276511268) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 14966579355) (lf 7822284272944942678060) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 8412724220483030745172) (lf 55531042086981) (lf 55531042086981)) (node (lf 110621361578709332299202606) (lf 76972793528332) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1035930175722176523) (lf 130854232637510) (lf 1035930175722176523) (lf 1035930175722176523))))) (node (node (node (node (lf 1204357) (lf 126452897726536) (lf 999906875724578884) (lf 1204357)) (node (lf 2885984291) (lf 8265123224305089069100) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1117012562812010586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140753663541456) (lf 1071957875780075532) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 112711552868493) (lf 9150359763266782461976) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994520702000933650442) (lf 102259413696566) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1712209) (lf 134702523777060) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 909809593067241494) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 9150539907251877609496) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 9150449853951027707962) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 828747002958528520) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 101166210138144) (lf 3227973) (lf 3227973))) (node (node (lf 85232590957989897410068490) (lf 8412670146501176623132) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1080976068271767624) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029942616135) (lf 999873891047030792) (lf 61029942616135) (lf 61029942616135)) (node (lf 918820090991050763) (lf 855775193363628070) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 2483134469) (lf 116556688949259) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 98964502659124) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175202411205714526218) (lf 1117019159881777254) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023651) (lf 936825695286984716) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 864774695634255896) (lf 385035) (lf 385035)) (node (lf 24741830492172) (lf 1116998268757737526) (lf 24741830492172) (lf 24741830492172)) (node (lf 132506252353741) (lf 134705074077790) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162383) (lf 7453340372176197894166) (lf 3162383) (lf 3162383))) (node (node (lf 99516071190675) (lf 8855473066865280729112) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 1008908579568877626) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701903) (lf 6125057697579801018376) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211615) (lf 114361557975072) (lf 3211615) (lf 3211615))) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 1080989262411497544) (lf 4362584112) (lf 4362584112)) (node (lf 66527500755045) (lf 666609717644263436) (lf 66527500755045) (lf 66527500755045)) (node (lf 1035922479140667403) (lf 855777394668585002) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 1105927) (lf 1035953267681312868) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 98964502806580) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 1103512759717183496) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 936830091722489876) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 8486340027006813945880) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 112158642372662) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 5682227753418909384712) (lf 1794259) (lf 1794259)) (node (lf 3162395) (lf 101165404782618) (lf 3162395) (lf 3162395))) (node (node (lf 7822230220957683957892) (lf 8855247889082935050268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 9150503900445091135552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332622835744) (lf 765686708141637640) (lf 53332622835744) (lf 53332622835744)) (node (lf 112159246352395) (lf 122052099489824) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 2214846491) (lf 918828887084285996) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 15973761194) (lf 7674539165976971395084) (lf 15973761194) (lf 15973761194)) (node (lf 9060286518) (lf 936853188446388286) (lf 9060286518) (lf 9060286518)))) (node (node (node (lf 10268844169) (lf 8043483061248158040088) (lf 10268844169) (lf 10268844169)) (node (lf 11879637129) (lf 9150566944242804670516) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 1103496267847827476) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 936830091722801172) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456905) (lf 1008889885857742872) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 123153758814262) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 666607516339306504) (lf 2023647) (lf 2023647)) (node (lf 3260711) (lf 882806692369694746) (lf 3260711) (lf 3260711))) (node (node (lf 17593863929864) (lf 837755301054070812) (lf 17593863929864) (lf 17593863929864)) (node (lf 34088820293674) (lf 8855446067257749012544) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504007331) (lf 855758702970912776) (lf 15504007331) (lf 15504007331)) (node (lf 1008889888475185176) (lf 855774096133701668) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 999903581552459926) (lf 918828887084433452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681115943860034904068) (lf 8855464092651374805076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911055) (lf 7010510422517748121612) (lf 16040911055) (lf 16040911055)) (node (lf 105562176553024) (lf 999913478834339920) (lf 105562176553024) (lf 105562176553024)))))) (node (node (node (node (node (lf 155653) (lf 1035933476472012864) (lf 882809985267433534) (lf 155653)) (node (lf 53328528777241) (lf 94566456295468) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 9150666041026793046100) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856913457) (lf 765688907164893196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 614411) (lf 9150287705672744402968) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 9150593965840568942644) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 1103496267982045206) (lf 6375989323) (lf 6375989323)) (node (lf 17249018097) (lf 936830093333495828) (lf 17249018097) (lf 17249018097))) (node (node (lf 1543675923) (lf 83571340017688) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446929) (lf 1117019159478976566) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843413) (lf 675614713043927048) (lf 1843413) (lf 1843413)) (node (lf 3244331) (lf 855768598575562778) (lf 3244331) (lf 3244331))) (node (node (lf 12416393367) (lf 8486367050803601473564) (lf 12416393367) (lf 12416393367)) (node (lf 105015911276699) (lf 9150611986836148224064) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 882780300735184904) (lf 57731139018789) (lf 57731139018789)) (node (lf 1116976278524854279) (lf 936838889426518052) (lf 1116976278524854279) (lf 1116976278524854279)))) (node (node (node (lf 1597575) (lf 8456306699) (lf 999906876395864132) (lf 1597575)) (node (lf 12013838499) (lf 9150620983040286703660) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 9150666047623862812768) (lf 57729259987013) (lf 57729259987013)) (node (lf 974947) (lf 855760901994168332) (lf 974947) (lf 974947))) (node (node (lf 774704907479523460) (lf 810731500642664472) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550774955) (lf 1026922976333217846) (lf 12550774955) (lf 12550774955)) (node (lf 62127843418185) (lf 134701315325990) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 747680006213517334) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 9150566928849641881624) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 1116994970222919738) (lf 12953460881) (lf 12953460881)) (node (lf 50033282596890) (lf 738665108095631368) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293511) (lf 93463186325536) (lf 3293511) (lf 3293511))) (node (node (lf 120407060603027) (lf 8265123215508996046876) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 1035944469373550664) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808136231) (lf 6051198665889813790732) (lf 61029808136231) (lf 61029808136231)) (node (lf 1026906483658555403) (lf 936839987327451174) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 9463472261) (lf 119855223881735) (lf 9463472261) (lf 9463472261)) (node (lf 15369281699) (lf 8043645206227906461748) (lf 15369281699) (lf 15369281699)) (node (lf 13893214411) (lf 134699301470216) (lf 13893214411) (lf 13893214411)) (node (lf 1728691) (lf 675621312663830548) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1008889885857595416) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 123151745351734) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 134702925938750) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 8191237156723686408214) (lf 3326223) (lf 3326223))) (node (node (lf 99516339658901) (lf 1116976278928293912) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 9150666026733141884986) (lf 1482805) (lf 1482805)) (node (lf 12913288357932668928030) (lf 7674584199774221926408) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178857) (lf 104458302767136) (lf 3178857) (lf 3178857))) (node (node (lf 144131132739452940) (lf 1116978477951549468) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 141300197744817) (lf 126452293746760) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642341) (lf 675616914617319436) (lf 66528037642341) (lf 66528037642341)) (node (lf 98959670804491) (lf 936849889374634032) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 1122439) (lf 1117019160485757030) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 8043735278220454035508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43985633050636) (lf 1103478675124649996) (lf 43985633050636) (lf 43985633050636)) (node (lf 2039929) (lf 7010528441314304147476) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 7822284261949826400280) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 1080980466318344246) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 3326235) (lf 84669374922778) (lf 3326235) (lf 3326235))) (node (node (lf 10256632915856606773254) (lf 85766739247132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526453) (lf 8486457142587358347328) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668560) (lf 855785093397463048) (lf 140752589668560) (lf 140752589668560)) (node (lf 702645113813434392) (lf 114356189265952) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 4228112411) (lf 94566456148012) (lf 4228112411) (lf 4228112411)) (node (lf 1017928978064244931) (lf 8855473095452583051340) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 69826572574823) (lf 101164465258508) (lf 69826572574823) (lf 69826572574823)) (node (lf 136347495350283) (lf 909834889216999492) (lf 136347495350283) (lf 136347495350283))))) (node (node (node (node (lf 286731) (lf 105561572507659) (lf 936853181466984510) (lf 286731)) (node (lf 53330676293657) (lf 8486421102795223040044) (lf 53330676293657) (lf 53330676293657)) (node (lf 954875284410613892) (lf 9150593986731289870426) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129789796400) (lf 7674638245168773726220) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 81000833945388945089052676) (lf 6862963498122637312024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166211170440) (lf 1026919679543509044) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 1103492969715548186) (lf 7449862223) (lf 7449862223)) (node (lf 17248952513) (lf 6272586621870053474326) (lf 17248952513) (lf 17248952513))) (node (node (lf 3422740499) (lf 8855355973274968883224) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 136347898544182) (lf 11879702701) (lf 11879702701)) (node (lf 1843353) (lf 7231799291609604079624) (lf 1843353) (lf 1843353)) (node (lf 3244337) (lf 8191291202118238208026) (lf 3244337) (lf 3244337))) (node (node (lf 12416393353) (lf 981870486714122268) (lf 12416393353) (lf 12416393353)) (node (lf 104466155454618) (lf 1035933475868033088) (lf 104466155454618) (lf 104466155454618)) (node (lf 57181383196708) (lf 999873890375745544) (lf 57181383196708) (lf 57181383196708)) (node (lf 83571339624459) (lf 882806693175001126) (lf 83571339624459) (lf 83571339624459)))) (node (node (node (lf 873787397950718084) (lf 1035940071326973963) (lf 122052770775110) (lf 873787397950718084)) (node (lf 15235080355) (lf 918833285130797108) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 9150621013826612281444) (lf 57729259986953) (lf 57729259986953)) (node (lf 811059) (lf 936825693676290060) (lf 811059) (lf 811059))) (node (node (lf 918828892453707908) (lf 8264952076524132401176) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 105557948629046) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 134701986136112) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 855785094336987158) (lf 3326217) (lf 3326217))) (node (node (lf 46731190542357) (lf 8855446045267516456984) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 918836587021303866) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122060489244874) (lf 101164196823048) (lf 122060489244874) (lf 122060489244874)) (node (lf 3342667) (lf 936845484885409824) (lf 3342667) (lf 3342667))) (node (node (lf 120409073901723) (lf 9150566931048665137180) (lf 120409073901723) (lf 120409073901723)) (node (lf 105565935583406) (lf 1026940568519524424) (lf 105565935583406) (lf 105565935583406)) (node (lf 135805726941351) (lf 828743704692031500) (lf 135805726941351) (lf 135805726941351)) (node (lf 1116978477548142599) (lf 999890383721447462) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 10000375941) (lf 1035951068658057312) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 9150449850652492824628) (lf 12148121765) (lf 12148121765)) (node (lf 13893198019) (lf 134702523547656) (lf 13893198019) (lf 13893198019)) (node (lf 2007253) (lf 7010456383720266088468) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 1116976278525100056) (lf 1433745) (lf 1433745)) (node (lf 95119165653132) (lf 136347495497782) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080987069898653840) (lf 16442523718) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3277077) (lf 82470351978518) (lf 3277077) (lf 3277077))) (node (node (lf 117108525670533) (lf 810733698457960476) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557064724) (lf 1026926274868215872) (lf 3557064724) (lf 3557064724)) (node (lf 14967070927) (lf 7010510420318724866056) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 104460584468512) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 8043591158634331406380) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441922744) (lf 8265096220299510841420) (lf 140750441922744) (lf 140750441922744)) (node (lf 13282160193960349040712) (lf 6272586616372495335436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 981883680853491719) (lf 855780693203468336) (lf 981883680853491719) (lf 981883680853491719)))) (node (node (node (lf 9739988966106397196292) (lf 131949851967499) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 8855392017465150701620) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 134699570495500) (lf 114912724033677) (lf 114912724033677)) (node (lf 991336) (lf 936849887495585812) (lf 991336) (lf 991336))) (node (node (lf 5435957257) (lf 8486367048604578218008) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1026940568519524406) (lf 16040468655) (lf 16040468655)) (node (lf 46734747664404) (lf 8190984947447971807240) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277089) (lf 7231889373497756303386) (lf 3277089) (lf 3277089))) (node (node (lf 711652314142883974) (lf 1008892084880850972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526425) (lf 8265123235300205346880) (lf 12953526425) (lf 12953526425)) (node (lf 6778806307) (lf 936849886690279432) (lf 6778806307) (lf 6778806307)) (node (lf 83571943997464) (lf 747687702794911780) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 6375858207) (lf 837764097147093036) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 1117004866230616140) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438291535) (lf 909804095509102604) (lf 69826438291535) (lf 69826438291535)) (node (lf 918836583665713163) (lf 114361557975110) (lf 918836583665713163) (lf 918836583665713163))))) (node (node (node (node (lf 548899) (lf 125351037042695) (lf 1071961172301643838) (lf 548899)) (node (lf 87046201075363972919820304) (lf 8265096202707324796972) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839556) (lf 9150612001129799385178) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 141303419363505) (lf 936849886958714892) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 112709673787525) (lf 8043555118842196099096) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841543503907) (lf 9150666023434607001652) (lf 25841543503907) (lf 25841543503907)) (node (lf 14966972619) (lf 16442523680) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 101165136347158) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 8412670144302153367576) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 8265006138411358617658) (lf 16174686383) (lf 16174686383)) (node (lf 16711852185) (lf 693629111553441800) (lf 16711852185) (lf 16711852185)) (node (lf 3350935) (lf 101166075904032) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 85770363273244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 954875276826345544) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 909801898499457032) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 837755296490422283) (lf 999900283486847014) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 2483101701) (lf 1026937272333533268) (lf 1071978764487688286) (lf 2483101701)) (node (lf 1351717) (lf 1026919677798301748) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1117018060370149476) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007267) (lf 8191264172823892541452) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 9150395792063801491480) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 1008911876090232886) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 16443179078) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260685) (lf 999900282413105174) (lf 3260685) (lf 3260685))) (node (node (lf 83417800140907063963435012) (lf 8855464059666025971736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 9150566947541339553850) (lf 3557187603) (lf 3557187603)) (node (lf 999919527894007962) (lf 909801896485847048) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260753) (lf 107764488110112) (lf 3260753) (lf 3260753))) (node (node (lf 981886983952629915) (lf 9150593952646429409308) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015844126878) (lf 1117015860944044104) (lf 105015844126878) (lf 105015844126878)) (node (lf 135255434215590) (lf 7453151215494289850380) (lf 135255434215590) (lf 135255434215590)) (node (lf 918828887084204043) (lf 936849888971980842) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 13221666949) (lf 1117015860944044043) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 1035926877187407924) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 1103492968507588616) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 855765297221861396) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 7822257240352062128152) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1026932871938015286) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 134706147213416) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 999881587628425238) (lf 3277079) (lf 3277079))) (node (node (lf 7822122132367603810436) (lf 8264952078723155656732) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 7822338327135587500096) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689952801) (lf 7674593206973476683784) (lf 53332689952801) (lf 53332689952801)) (node (lf 3187075) (lf 999906875724562464) (lf 3187075) (lf 3187075))) (node (node (lf 86321998758028) (lf 837764092583657516) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 954875279644983372) (lf 4765294659) (lf 4765294659)) (node (lf 16040681643) (lf 7231817308207136849932) (lf 16040681643) (lf 16040681643)) (node (lf 98964502642699) (lf 882809992917844030) (lf 98964502642699) (lf 98964502642699)))) (node (node (node (lf 9740205143287027277830) (lf 702645108377616408) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508069) (lf 8412697181293080428596) (lf 12416508069) (lf 12416508069)) (node (lf 112713499443340) (lf 134702523645972) (lf 112713499443340) (lf 112713499443340)) (node (lf 1153058410315284664) (lf 882786895523250196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731940489) (lf 918817891968155672) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 1026943867054456886) (lf 12819226791) (lf 12819226791)) (node (lf 1098995421161226388) (lf 6124985639985762959368) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162407) (lf 7674638252865355120666) (lf 3162407) (lf 3162407))) (node (node (lf 18143619768329) (lf 7084387479601361141788) (lf 18143619768329) (lf 18143619768329)) (node (lf 1116998273120764056) (lf 981890280339488832) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15369789603) (lf 7231979435594699227144) (lf 15369789603) (lf 15369789603)) (node (lf 954846689523597323) (lf 101166076182564) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 12819095703) (lf 8855301941074556616748) (lf 12819095703) (lf 12819095703)) (node (lf 97926090784102505085681668) (lf 9150593983432754987092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175194343) (lf 1071933684510359564) (lf 16175194343) (lf 16175194343)) (node (lf 1080966172666970123) (lf 936859785516154954) (lf 1080966172666970123) (lf 1080966172666970123))))) (node (node (node (node (lf 1335429) (lf 131950455947336) (lf 107759119417412) (lf 1335429)) (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 12027736542807803314182) (lf 9150612004428334268512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 140753663541424) (lf 7231979437793722482700) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 95118293049477) (lf 774702707247513624) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 918836583665713206) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412361) (lf 134701180829732) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260675) (lf 936831191234117654) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 954846692342661144) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 918836583665827898) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 7010456377123196321800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 91264163037216) (lf 3162439) (lf 3162439))) (node (node (lf 87421711769747) (lf 8486457122796149047324) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956063) (lf 1117004865827602504) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029942616103) (lf 1071931485487693832) (lf 61029942616103) (lf 61029942616103)) (node (lf 981870486713761803) (lf 855775195645329446) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 4630618117) (lf 1008926169741606923) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 8264979113515059462196) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12175256455500821782538) (lf 1117024657439916144) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2023635) (lf 8781587004781436207116) (lf 2023635) (lf 2023635))) (node (node (lf 647179) (lf 83567715991576) (lf 647179) (lf 647179)) (node (lf 26391299260428) (lf 105561572507702) (lf 26391299260428) (lf 26391299260428)) (node (lf 123709085556881) (lf 16443179112) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211535) (lf 7674701301061115166742) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626131) (lf 9150620972045170425880) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 9150611983537613340730) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701855) (lf 828752500516749320) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244383) (lf 122058139484192) (lf 3244383) (lf 3244383))) (node (node (lf 18143888236565) (lf 1026906485403975708) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362584096) (lf 1117018059967332424) (lf 4362584096) (lf 4362584096)) (node (lf 57731273498697) (lf 8781316788803793485836) (lf 57731273498697) (lf 57731273498697)) (node (lf 1080958476085461003) (lf 909820588183830570) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 73735) (lf 1117018060974129252) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 8265060178308352278580) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1103463281961631756) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 81370840039444) (lf 7986798647) (lf 7986798647))) (node (node (lf 927837191354318982) (lf 8855274908481676066840) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 981901273039798326) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 630578716770140168) (lf 1728707) (lf 1728707)) (node (lf 3195163) (lf 855768595756744730) (lf 3195163) (lf 3195163))) (node (node (lf 7822230220957885309060) (lf 9150395794262824747036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296204436) (lf 918839885556187200) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510215200) (lf 7231916385199915925512) (lf 6510215200) (lf 6510215200)) (node (lf 116557292929035) (lf 6979895328) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 2214846487) (lf 954857684640120876) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 15973564586) (lf 8191048000041778364428) (lf 15973564586) (lf 15973564586)) (node (lf 116553870131211) (lf 999903583229689918) (lf 116553870131211) (lf 116553870131211)))) (node (node (node (lf 684626317392527492) (lf 8264843990133075312664) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416508041) (lf 981883683269722164) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 134700107366420) (lf 5436465223) (lf 5436465223)) (node (lf 69826908110942) (lf 999880487445512212) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 14026940553) (lf 1026904284635660312) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622125) (lf 1035953265466703926) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826967) (lf 7453151213295266594824) (lf 1826967) (lf 1826967)) (node (lf 3309863) (lf 909828290133966874) (lf 3309863) (lf 3309863))) (node (node (lf 101715094462613) (lf 864776895194464284) (lf 101715094462613) (lf 101715094462613)) (node (lf 34088820293658) (lf 9150593972437638709312) (lf 34088820293658) (lf 34088820293658)) (node (lf 1859779) (lf 882780298453483528) (lf 1859779) (lf 1859779)) (node (lf 1008889885857349643) (lf 882795693897973796) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 35736342749209) (lf 981879282807144492) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911023) (lf 747674508655378444) (lf 16040911023) (lf 16040911023)) (node (lf 918839882200645643) (lf 114361558171728) (lf 918839882200645643) (lf 918839882200645643)))))) (node (node (node (node (node (lf 286725) (lf 1035933474257109003) (lf 7674728344649111994430) (lf 286725)) (node (lf 53330676293661) (lf 7822338316140471222316) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 1080980467258097748) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856716849) (lf 7453250294686092181516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 702645113209454616) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 1008905281033994292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731147) (lf 134700241584150) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 999880488116797460) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812111379) (lf 7822338305145354944536) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 126452293746742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040021) (lf 6051207670890045292552) (lf 2040021) (lf 2040021)) (node (lf 3309867) (lf 936833390257684506) (lf 3309867) (lf 3309867))) (node (node (lf 101715094446217) (lf 8855301932278463594524) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911211163) (lf 1026926276613275712) (lf 105015911211163) (lf 105015911211163)) (node (lf 57181383442500) (lf 8781532959386884407304) (lf 57181383442500) (lf 57181383442500)) (node (lf 1116976279532273688) (lf 828755801064947750) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1335443) (lf 954875280248963148) (lf 1071964470836527172) (lf 1335443)) (node (lf 15235063971) (lf 9150666019036560490540) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1080987064327864416) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 882782497476739084) (lf 974931) (lf 974931))) (node (node (lf 918820095555379332) (lf 7527082313574408159256) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550791339) (lf 1035930175722176566) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 1103478677137915946) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 981868290106933272) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 102263037689914) (lf 16174817457) (lf 16174817457)) (node (lf 122610245066907) (lf 747672307484590088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342663) (lf 93465468026912) (lf 3342663) (lf 3342663))) (node (node (lf 120409073885339) (lf 8412697168098940895260) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 1080980466318344264) (lf 106115691405487) (lf 106115691405487)) (node (lf 65427854647335) (lf 6124985642184786214924) (lf 65427854647335) (lf 65427854647335)) (node (lf 1035913685262712860) (lf 999890383050162214) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 10000343173) (lf 119855223881739) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499043) (lf 8265006135112823734324) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 1103472077786349576) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108019663920054450) (lf 7674521155976508391444) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 1026904284635512856) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 125351037042742) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823360118928) (lf 134703328313412) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3178773) (lf 882787997316579350) (lf 3178773) (lf 3178773))) (node (node (lf 99516071190661) (lf 6641602571436743295004) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557179428) (lf 1116994970625966138) (lf 3557179428) (lf 3557179428)) (node (lf 12913288357382577569822) (lf 738665112659066888) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3309929) (lf 909831583300042784) (lf 3309929) (lf 3309929))) (node (node (lf 17594132414476) (lf 810742495758942252) (lf 17594132414476) (lf 17594132414476)) (node (lf 141300197695665) (lf 1117024657037197384) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454227529) (lf 675616916899020812) (lf 62129454227529) (lf 62129454227529)) (node (lf 837768490630152203) (lf 101166881767472) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 1237127) (lf 1117019159478976523) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 8265096207105371308084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 134702523580428) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121139304) (lf 792714902975676436) (lf 8121139304) (lf 8121139304))) (node (node (lf 5435957261) (lf 8043645190834743672856) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 1117009263874179126) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 630578719320277000) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178785) (lf 7231862351899992031258) (lf 3178785) (lf 3178785))) (node (node (lf 10268893331) (lf 918820090991263772) (lf 10268893331) (lf 10268893331)) (node (lf 106115288703129) (lf 8855392024062220468288) (lf 106115288703129) (lf 106115288703129)) (node (lf 1859683) (lf 882806691161735176) (lf 1859683) (lf 1859683)) (node (lf 83571943850008) (lf 1071971067906097184) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 6375596059) (lf 7084387488397454164012) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 9150621000632472748108) (lf 1613893) (lf 1613893)) (node (lf 62129856897071) (lf 855760899175350284) (lf 62129856897071) (lf 62129856897071)) (node (lf 8456159243) (lf 936856486981271620) (lf 8456159243) (lf 8456159243))))) (node (node (node (node (lf 548875) (lf 112159246352456) (lf 104460584534078) (lf 548875)) (node (lf 53330676293649) (lf 8855355984270085161004) (lf 53330676293649) (lf 53330676293649)) (node (lf 1026932878448541828) (lf 1008926171754922074) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129789599792) (lf 792710507210866700) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 81000834017446539126980612) (lf 774702703623634968) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882275464) (lf 8855473082258443518004) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027448523) (lf 16443179040) (lf 14027448523) (lf 14027448523)) (node (lf 17248821441) (lf 828747003898052630) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570224147) (lf 9150503878454858579992) (lf 5570224147) (lf 5570224147)) (node (lf 106114751783085) (lf 864793387868880954) (lf 106114751783085) (lf 106114751783085)) (node (lf 2039961) (lf 675614715594063880) (lf 2039961) (lf 2039961)) (node (lf 3260721) (lf 936833391868379162) (lf 3260721) (lf 3260721))) (node (node (lf 828746454143238280) (lf 1008892084880998428) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104466155389082) (lf 9150666030031676768320) (lf 104466155389082) (lf 104466155389082)) (node (lf 125909316706469) (lf 74773770584072) (lf 125909316706469) (lf 125909316706469)) (node (lf 774704900767711243) (lf 101166210400294) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1089541) (lf 1080976068271767563) (lf 1071978764487606342) (lf 1089541)) (node (lf 12013887651) (lf 954862082686631988) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 1035953267077333092) (lf 57729796874309) (lf 57729796874309)) (node (lf 679987) (lf 76972793839628) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 8412526029114077249560) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 918839882200645686) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 1103496269726875696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178765) (lf 101165136658454) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 9150593950447406153752) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 9150539925943575281722) (lf 1466419) (lf 1466419)) (node (lf 122060489244826) (lf 855758700152094728) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178833) (lf 96764002959392) (lf 3178833) (lf 3178833))) (node (node (lf 120409073868947) (lf 8412724189696705167388) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935583390) (lf 1117012562409111624) (lf 105565935583390) (lf 105565935583390)) (node (lf 135255904018658) (lf 7010429357724455305228) (lf 135255904018658) (lf 135255904018658)) (node (lf 1116978477548142603) (lf 8781650069469870669862) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 11074117765) (lf 1035951066443415563) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 918833285130944564) (lf 11611185285) (lf 11611185285)) (node (lf 14698537163) (lf 1103486371437723656) (lf 14698537163) (lf 14698537163)) (node (lf 2007221) (lf 7231817312605183361044) (lf 2007221) (lf 2007221))) (node (node (lf 1695889) (lf 83571339870232) (lf 1695889) (lf 1695889)) (node (lf 96768634421388) (lf 8456306742) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728595) (lf 1103496271471706186) (lf 1728595) (lf 1728595)) (node (lf 3162391) (lf 8191291199919214952470) (lf 3162391) (lf 3162391))) (node (node (lf 117110136348821) (lf 7084360458003596869660) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 1035933474257174592) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967070879) (lf 7231871349203642138632) (lf 14967070879) (lf 14967070879)) (node (lf 3309935) (lf 1071961172301299744) (lf 3309935) (lf 3309935))) (node (node (lf 86321998758028) (lf 8264952087519248678956) (lf 86321998758028) (lf 86321998758028)) (node (lf 140750441922736) (lf 8486457149184428113996) (lf 140750441922736) (lf 140750441922736)) (node (lf 13282196226605860044872) (lf 6493947545257412608012) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1116991671687872519) (lf 882802290967740464) (lf 1116991671687872519) (lf 1116991671687872519)))) (node (node (node (lf 79791760533807327459983364) (lf 136347898544139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 9150539922645040398388) (lf 15503581351) (lf 15503581351)) (node (lf 114362968260804) (lf 1103472078591655956) (lf 114362968260804) (lf 114362968260804)) (node (lf 141303956299961) (lf 999900282278887444) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288604689) (lf 8855301930079440338968) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 1080983764853276726) (lf 11745452199) (lf 11745452199)) (node (lf 5704810516) (lf 630578721601978376) (lf 5704810516) (lf 5704810516)) (node (lf 3326241) (lf 7453250302382673575962) (lf 3326241) (lf 3326241))) (node (node (lf 1253401) (lf 1026906483658768412) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 8412697187890150195264) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 999900281473581064) (lf 15504023779) (lf 15504023779)) (node (lf 918817895927611416) (lf 765702103586127908) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 10671579287) (lf 864785691287486508) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 9150566961834990714964) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291503) (lf 936825693675978764) (lf 69826438291503) (lf 69826438291503)) (node (lf 954865381221548043) (lf 122058139484230) (lf 954865381221548043) (lf 954865381221548043))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082376) (lf 909834881834991684) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 9150539918246993887276) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56629748359235) (lf 9150621008329054142554) (lf 56629748359235) (lf 56629748359235)) (node (lf 132507191877809) (lf 999900281742016524) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 95118293082253) (lf 8264916047727113371672) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 1080962875072053300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1103475378200330276) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 855766396733489174) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 8486457120597125791768) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 8412580091001303466042) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950489) (lf 6051225685288554807304) (lf 16711950489) (lf 16711950489)) (node (lf 3178821) (lf 90164651393056) (lf 3178821) (lf 3178821))) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 981896874993221704) (lf 69823350956091) (lf 69823350956091)) (node (lf 134155788124324) (lf 8191291192222633558024) (lf 134155788124324) (lf 134155788124324)) (node (lf 864776894657298443) (lf 101166210678822) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 4630585349) (lf 1035944469373550603) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 1035926877187260468) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 9150666050922397696102) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 909804097522712588) (lf 2007251) (lf 2007251))) (node (node (lf 90119) (lf 810731504266543128) (lf 90119) (lf 90119)) (node (lf 26391299309604) (lf 1026926274868150326) (lf 26391299309604) (lf 26391299309604)) (node (lf 132505178595533) (lf 134703731900490) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293453) (lf 101165136936982) (lf 3293453) (lf 3293453))) (node (node (lf 83418980732527781374738436) (lf 9150611964845915668504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 8412724206189379584058) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 936823494652723208) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 12348604448) (lf 3342673) (lf 3342673))) (node (node (lf 981886983818403986) (lf 1008892086894460956) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581121) (lf 123153758814280) (lf 1581121) (lf 1581121)) (node (lf 135255904018598) (lf 7674512144379207122956) (lf 135255904018598) (lf 135255904018598)) (node (lf 981879282806915083) (lf 101166479114282) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 13221798021) (lf 123154363039840) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 1080962874132201524) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 1103496267042521096) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 882786895388737556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 8264979098121896673304) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 1080976068271767606) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 5460866824533992112136) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 1071939182069088278) (lf 3293463) (lf 3293463))) (node (node (lf 7822230220957885309074) (lf 8412526031313100505116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 8412634137495366893632) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510329936) (lf 747672311913824264) (lf 6510329936) (lf 6510329936)) (node (lf 3219847) (lf 107759119400992) (lf 3219847) (lf 3219847))) (node (node (lf 10537304204) (lf 864785690750533676) (lf 10537304204) (lf 10537304204)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 15235375275) (lf 693631313126834188) (lf 15235375275) (lf 15235375275)) (node (lf 102258474139659) (lf 104465953243198) (lf 102258474139659) (lf 102258474139659)))) (node (node (node (lf 9731907717) (lf 7084252369413516525592) (lf 9731907717) (lf 9731907717)) (node (lf 11208532105) (lf 8486484157588052852788) (lf 11208532105) (lf 11208532105)) (node (lf 114362968211596) (lf 1103489670777962516) (lf 114362968211596) (lf 114362968211596)) (node (lf 2105589) (lf 882786897804951572) (lf 2105589) (lf 2105589))) (node (node (lf 11879456909) (lf 954846689523990552) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 1080987063388209206) (lf 16040452263) (lf 16040452263)) (node (lf 1827027) (lf 828743704423596040) (lf 1827027) (lf 1827027)) (node (lf 3211559) (lf 8191147086930162090010) (lf 3211559) (lf 3211559))) (node (node (lf 18143619751945) (lf 837755297430192156) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 8412724209487914467392) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 855758700689211400) (lf 1892579) (lf 1892579)) (node (lf 981868290710913048) (lf 936849888569327652) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 14966579351) (lf 9150449846254446313516) (lf 14966579351) (lf 14966579351)) (node (lf 97926681079912863791333380) (lf 1008922873220038740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194319) (lf 738667311682322444) (lf 16175194319) (lf 16175194319)) (node (lf 1116994970222805003) (lf 111063023288394) (lf 1116994970222805003) (lf 1116994970222805003))))) (node (node (node (node (lf 1597573) (lf 136347495497735) (lf 1071964470836248644) (lf 1597573)) (node (lf 3422904355) (lf 9150593961442522431532) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106405347334) (lf 1026943868799320160) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 132507124760752) (lf 855760899712466956) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 112710479093893) (lf 810731499434704920) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745468587) (lf 954865381221548086) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434569) (lf 1103496268921569316) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293443) (lf 82470351667222) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 8265123213309972791320) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 1008908577555415098) (lf 106114751766673) (lf 106114751766673)) (node (lf 51683154083914) (lf 693629114103578632) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211591) (lf 91266444738592) (lf 3211591) (lf 3211591))) (node (node (lf 102815008792731) (lf 8855392004271011168284) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 112158642372680) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 5534689831825006821388) (lf 57731273252903) (lf 57731273252903)) (node (lf 1008892087498440732) (lf 8781505954281794551846) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 2483200005) (lf 1035947767908483083) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 9150422829054728552500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175256455500754599946) (lf 1103458883646619656) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 1071933684510949388) (lf 2023603) (lf 2023603))) (node (node (lf 385031) (lf 918817891968008216) (lf 385031) (lf 385031)) (node (lf 97318390292645) (lf 112155286896694) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 134706147819630) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244303) (lf 855766399552307222) (lf 3244303) (lf 3244303))) (node (node (lf 117108525670547) (lf 1035911485635477528) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 1026922978078392378) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451407) (lf 7010501413119470108680) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277151) (lf 12348882976) (lf 3277151) (lf 3277151))) (node (node (lf 18143888236557) (lf 9150620974244193681436) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362469408) (lf 125352782102600) (lf 4362469408) (lf 4362469408)) (node (lf 66528037642343) (lf 675616912067182604) (lf 66528037642343) (lf 66528037642343)) (node (lf 1116987274648551468) (lf 936842186350706730) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 188423) (lf 1117018059967332363) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 8855355988668131672116) (lf 125906229436549) (lf 125906229436549)) (node (lf 43985633099844) (lf 1103466580496564236) (lf 43985633099844) (lf 43985633099844)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 9150422813661565763608) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1008922871206674486) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 6124949611188743929864) (lf 1728659) (lf 1728659)) (node (lf 3244315) (lf 882790193923620890) (lf 3244315) (lf 3244315))) (node (node (lf 84022336846697872777953286) (lf 810733703289798684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 8043735284817523802176) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321425) (lf 792708305905909768) (lf 15101321425) (lf 15101321425)) (node (lf 123154362793995) (lf 936859778536783904) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 4228128799) (lf 981879282806997036) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 8855464088253328293964) (lf 15235326147) (lf 15235326147)) (node (lf 15168258218) (lf 693631315408535564) (lf 15168258218) (lf 15168258218)) (node (lf 119852807667723) (lf 104465953521726) (lf 119852807667723) (lf 119852807667723)))) (node (node (node (lf 106507) (lf 8412417942723020161048) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 8412724202890844700724) (lf 12416589989) (lf 12416589989)) (node (lf 6376005711) (lf 134702523662358) (lf 6376005711) (lf 6376005711)) (node (lf 69826908110910) (lf 81370840350740) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 14027202705) (lf 1035911484024619032) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 1080989262411497526) (lf 62126769446959) (lf 62126769446959)) (node (lf 2023575) (lf 7674512142180183867400) (lf 2023575) (lf 2023575)) (node (lf 3326247) (lf 936849887898239002) (lf 3326247) (lf 3326247))) (node (node (lf 10268893333) (lf 7822284264148849655836) (lf 10268893333) (lf 10268893333)) (node (lf 34088820228122) (lf 1008911878103760960) (lf 34088820228122) (lf 34088820228122)) (node (lf 1859747) (lf 7453367386077380771848) (lf 1859747) (lf 1859747)) (node (lf 1026904286984699928) (lf 936838887815823396) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 53330676293663) (lf 1026915279751938092) (lf 53330676293663) (lf 53330676293663)) (node (lf 125907840311491) (lf 8855473099850629562452) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080995317645164718) (lf 8781397853597086302220) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 954868679756480523) (lf 1071971072872398928) (lf 954868679756480523) (lf 954868679756480523)))))))
set_option maxRecDepth 524288 in
private def p35521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb63a686ec8d2f1d5c34b46f18eae1c6234ec7570de1005e34e80168d331a6400b46978d2e005a349c693002d44be074805d225d42a603090a8a18b042c02f90c48b27192c2c9435b8c9e0d6a138c06904e105b6033816c8b23192c2c845978c96165a2cac64b0b2913d632684f486b3193c1ac435d8c9e0d721abc64f06ad19d63248674a0db193c836503b80d240ea8ccc2f922111c063808298a25f44bc03651978afa00b28cac6910cf143ce07590f28e170b5c07783b9060d1c0e3858702a24707948949123042144a60f2806106be44a203ec04500ca03d403e46cf8eaa1b3c8a851938aa2464626d85328e5b1c5439646db8eaa1b6a37ec07f01ca0ad401d808a8d3f005c34f86fca31f04140b8815ea203440414d50538096414a133c06104cd4636032807c8d8301948c640c78d82031a8c6c50d00f9462e07f8975892203724b0c961073625d28c4c31301b9461e18a80dca30b03ec06e46cd8e9a1b328c1c0830d35460638e86a2a2ff1b7438f517d81f202aa8bdc0f9014945e61ec843ea1a7434c06350a985b642a28bbc0ff0e4145d638f872b8eae1caa390c2e701b90c8e19180dc8d7f014405346bb818e1aec35f87550ea61a8c390806f001210628b9c06905d203728b8c431095945be25d8622a2d70794040916aa2db013c05650b786be42da8b5c10b22d30d7c34d51678062023a382c6a70e09459607584832299458623d805d07b245828b1c05d22c310ac20d515f81d612242cf914ca2bb1cbc257515b81ee188a8acc4bf01b91b1636280c6a2af19ec2a35155818e1aec3aa86a300e1454e02880a4a2a301740ba8160a0bb155482e514f8d4e1cca8a6c42d21cf017487349e78d76031a4ebc9e713f20e844eb514b864e0f3a855d0ab04cd451602e9144a2931a9c386514781d201d602e8074a28b00d4036514382ea03a416a90b6a2830174851513f80ba00dc219806ea27b0ee418550dd8aaa12ca85bc05d21ba1d0437e82650022001c85b50dd80ba1aac36b90dca1a7434c134513b80ba05d40b150bd818e42f410b5139a1aa1b7a860c017018e430434b47078e821c1a89bc0db09951c6e3a9871aa26b088c165513382224412393c7150e4d1af635e80c6a0bb031c259905d0d7544c6176861aa25f43f4108512d80ba0384045806f22571a9c35951298216057a14bc379052d449e0418296a24b0e5c1dd5123a1aa1baa890c7370e2a1ae235bc7070e821ada88fc653213143c607b82c521e11a7e3a0869ea23b134427546c38d86031a88dc171069141d619983488e031c0483a8306a2330ccc1c0511787360eea88ac4bb0c41444e0f883b4a22316ec334510f866e0e841be510d86660df2885c4d10c61442624980dca20f12642a846a181ea1a82850c0cb2141441603381f502d9440e14c9101818e430438150ff8eaa1c0237cc7530df143f637586a78ea61a9a879c06121e543ee0ba82108d37017c34d50f986660d1a87bc0d907691b4e0fc85028d37031c35f869b0da6059287ac7030e160c22879c03300d91ac63ab86b0a1e3013c05250e18106018410e90e105321bdc877c7570e05434e86986f8a1db018487050eb81f211b4867c05101511bd607282b506111a8602280a48d2b1bd437e86950d421a8c39290cea1d31afc06350e7818e1aec35f86950d361a8c39090cfa19e01c2872c7530e41438e37e87410e49438610e8266a1bf0f6421050dd80da00140af50db81160c1c86cc6b10e171d5c38550d7891e0372868d0d1018d43563a986d2a1a71d4c35f50d18d8241bc0af47118d421c42867c009083543363aa86cea177017c85d50cb80be00d40748175214701b406390a30d451b863a686e0a1930edc1d650c785ea0ed2862c1e302bd430e3aa86f48dbb1d5c36e471d8eaa1c72860c7570d7942fe3738212a17b428c37350bb821642e606386bf0d361b4c0b046d58daa1d3437d50b782be01b485ac6cf0eaa1a8a859c211026a42c637486c98eae1b22857c6a10df942b60788210a1571bf406386a10d8542a610e8264a14f04640dc50a5860e031c38490a38eaa1aea850c04d0149427e06580cd0769427632c867ea13709545f243af8ca619a21d6c3af01ae0eb284cc5cb0ccd08b6115822d0c8d425e2548556a12b18bc2905093813211da848c655211f170c333508d8ca61a02845c2fb0775422632486850ce9421e113802ca10b134429050838cb61a02840c20d07790cae10383bc8293193419c814906b10c5e195831701b941fe04c81d2a0fb0bc415544cd889611ba261c4c3019e133283dc65b07360d8283cc01b005210325f2c64f06ca0d5a5efcbdf17ca16e42e28be697cb2fa42dd8be497bf2f845ef85bf17b941de37a90758eaa1c22839c0cb019e1542389c7550e2541c6391906f8e9a1b52836c33906ad41ae06a802c844f08941138646a0d3126406e506788f612c239cc7550e7141960888154a0c712442655061895a417e38e905d8eaa1cba82dc2ed0bfd416624884cb0196154282bc64f04aa165a82ac68f0cf141461ed9050a0a7019407e807ca0a3119c827c48f08a5097e12f824b0059413611482aaa09701540eb5049822e04840e850478cae19aa822c4d709b200b2821c66b208318a41a3503f8606184281ec337072a0dea81dc22905de09c281cc303056d40de25284a917b5) (ReplayFast.packedGroup 6 0x6e285cc05f21711c163829126a5930ac4963c21d224d4b160f191a70dbe065295ec31f01360b2a381c2d3060e1c0c89352998916166c20d52898c0e0c2a933c1f1070e49fa434c38720f9219e044846490c70e4c149838a909f1414206483f81ee02a241bc0a303ad20b624c905a900f15a42c447bb828a0d623d4c24d06ad057608981b082af057400d81568f0701fc3dd87a90102071c0e4929910ce1e0c4278205100d1e0e3dd87a92532219c2888517106e04b43c147bb8f7620fc94c88672512142c42748078a1e1e0a3ddd29910ce192433c8689100e4b14431807f01061eec93347f387ce13ba3ddd29910ce192433c8689100e21a404080830fe6069c94c88670c9219e4343884f0f76020403f8083105a0a946e6525785e20eca3ddd29910ce19243dd92bd10c51eee94c88670c9221a404080830cf21a243dd880703aa069c3f9d2a70fe51eee94c88670d0e213c96387bb0146495a963d29910ce1a249528806905b073441652c5a532219c777c649257920b694c88670c924af40408085010620b422585330a623bbc32085d905e612642ff52c38c924b063438678a57f08ec15d44158c5a162a205c40b003e105295ec6850cf14aee23484c2a57311ac20a52b781f202a295ac05108d64ace1ed840ca5630cc41a352af8c861652956c5390ab14aae2259226a553135427a52a7872e0dfa952c07f01064992951c40309e94a8634683270c3920b6416925510c54a7e12a835ca53b1a2c33c529b86620e6c1b15299a50621a21eec6410b26164402b83dd08194a5e2018594a52b0a941c852938ae21762948c68f07994a3e225852ca51b069c297528b8aea00b2944c869250f020404285238a72148a942c081010a492a1c0c62f07014a0e329866aa5031a3419383d0a4ff0bc41d8527d8c9619e293dc68d0cf149e627586270cd549de126835aa4eb08342ae52738c4a161a938c14d09e9463e2ba918ea4df1354296526d834e49ae26d852e86470c441915269829e0d6a933c7bb24cb0c0c15c526382620722930c2a50bb5497e0c581d0a4bb15c42c9525b8c9a19e292cc2a50715495e4169255810a01fc929c4a708c14946040807f249f081c0e3524d8922130406e524b89a21492889c2f1070e444a924c0610e4a439485790e9001a099a923c085090e1d22922c6b10e3d490e1ec842d2483106c91fd18100e148f602f90df20e2059291dd0cd0d5d48e60e1808aa46f15dc2ec5235a30201ba919c045014d15362a6923189b614b2917c1ef023206c2916c6030b3617c20bec17d02d948ae1dc81df225d48a60f4835f02bd489e26d85490a594896073803d08ba023a0dac1b1036a04842964299855e086c14c52238ac619e2910c0a303a5487e01881bf011948768f085fea32f15fc8cb510181060b741bc9100a2530d7c89486d504c942a61af810521521b540af521ba346103290cc4d10a3d485e23f8748a42b019c0fa80dca42700c4218845d00de4846895808ca41f07dc0b650bfa19a42fa906c5710b21482e30c8678a41315a42c5520781c200c4036520581b61312901c37903ca0652900c3a901b947fe17581f9231547f60fc9068a3f705540ae811506ad47e62ff85770bbd47de1ea8418a3eb17dc06e47158e2a1bfa8f9c057081946660fa8067233147c6109808d0d621ba28f7d1a3082147b61338015083547ae24c91caa3d30b542ce86050be141a617c9068a3cf15c42ef51e5811604d48f1c6cb0d6547862bb85b4a3bf43f410951dd88ba02328edc16120de005a8ecc33306f5475e35190f2a3ab0f0c33c51d38056103a8e8c33706f9473e3248678a39b1d2485f515d8e9245728e5c2f90bfd47260b09139032d471e1bb83aaa38b089c13051c38d4e01c28e0c64f0c920dd28dfc049231946f61ea841aa37704440b650f583c6042c0b0429985a643d414c51b985f20ec28dbd06f02c146d60f18160a367009c08d835904c146c6353806ca35f076c0de8033225d46b603691ab8d4643343ab51a98e0a01b28d3d0d502c1469685a806ca3470f7c1ee8646a343079c3a4519f80da42d4862519d85f20eca86dc0e500760ad486d519b894a117a8c7c573005945e61f684e8a2e31bec8378164a1c7438c20d516b821605928b3c1e721751c061698700a1b701fc86d50ab80c242aa869c06121a54596023918ca2c702148b2515f85aa457a34ac0630d29432e0ee90ca852f020c14b515781da45c286ec47f21b944f616b913ca2a302148bc5143891a455a896c2e122d5437e24290dea1c301fc89649e783ba463a3abc1dd22a11d560ee91428ea711f48b1475180fe459a3a7c2db21c101c602e807080db0174036407380ba01ca037c05d00dd0656040819484cb0184132408f80fe023a14cc0830531065e0408196833702040cd441d80c6107220dc0630835022e03f808a8877021421d441980c61062210c0630841107e031841e84d70184135426980c209a20b2c05f02c9058602f816082c7017c0b1415f80be057a21cc085087110f6042843c811b01fc046409180fe02423a6c4a708bd0a6e041829a887f021421f41998102066234cc7530d311bce3a986f28d971d4c36547498eaa279a349c7550d251ca63aa87288e2b1c543a847478e2a1d223a1c7150e851cde38a87368e831d043a7473f8e821d1a38cc74d0e7d)) (q (ReplayFast.packedGroup 6 0x42da2dbc5b70ece019c9cf818b279a109c9e493cb1ead4f363b380671d9a3d749e5c175274d16de3b38067086610b49e5939f0316406c76084fb02ea4dbc2db53cb8ece4e7c7a853c9a73e3b1a720c05b1c820774851517587b2120c06a80d10b32154428d917508414f1e30986788b6f1e1c2e4877e8b6716dc31d85b2a78b009400c864d0c96104463b53c38062428a9e0d3c10866109c7f853c19fc610b47f553bf9fda4ef62138fe6a777003c21053b99fda035406484cb00d232d40328d23a4160a3a255c0651a4612ac9d9cd6923c710d47f84ee18386478a3b7c76f1dc207046f5476f838606f46eb44ab8ede10c4691876700ce12ac9d9939f276f3b049dac1751ea14ece255876f086a348c03393b302e63b329d9cd230ede4ec621a8e7ea753019c74c81731cb112ae3b78d2309564ea421a80671d9a39fc0198105235a3d72951c4d325454ebe331936ea75b194c33e53ab889617629d4c76f086a1d9c0c593a78cda1e1a3b7cd2300ca36349d3849d09561dbc0b7818b19f634cc03280671a1e077408280691aa2035406980d121720b6c17082d51ab635dc6af83c10aa20ec428d83872392347a9d3c06501aa034404280811b12347c9d2c5290aa11dbe69180651a661d9c69180650a32019c68784a31b1e10bc6be939f19f605c43c3876f0b92100c3bf53a3814611da9c5c21926d1348e2158429093a128c0328d71085210ac0328767084636149cf8d0327164e6406a80d10aa24e4c0b88d22a743316433c4d23885210ac0328767084636149cf8d0327324e2c6919392a73f062c9cec4f30a31348e0ee851b020a47240b08d230da214a439590bb1b2945d68ba8438a1770f6421c485d83c642ea3e8c4d109d11efe3df87d1047621729cbc35f21a133ce66d8cf319ae06fc6784cdb99b633740e08d1499b7070c0de8cdaa6f308ec2c651e3811a478c09b4813a71e35a23b3d3891f5e1d9c0b78507272e204c9bc8558a72f05bc0108019272e4e4c9cc8171248205641b5939b80ca35a42148d70a4830194681842919f5001e00a800724814e6603380651a2610a4687539780ce10d421593959d9a05d47ae539380ca34e42148d32a7234e4421584311ce94e460328cfb084633e29b8c06700ca4dc29c7c42b08623f8a9c6c6a30e3a10629c5c065271640b421a8d8ca71710ac2148d9aa71319849a45387825e13ba9c2d14906114e0e32c93818bca19f29b8ce4326e233dc033806526ff05c4685537180ce390c0328d2c9c874dc40ba81771c854dc672981731d2945c68b8826aa06b34440b88cfea05f05d479e4faf8ece19847d780d5019219d434284cb26e13ebe3248fad8ce619e27d3d02f1f5a3e9c2cd8faea05f40d4816859d205d40d62cf85a520691d9e287937f265e1d9c3c5937d0ed14dfe3c5867126921da43b3937d8736420a9bdc1a703a13906034806702ea05dc7208e450b3e39229bcc8130eda08343fd5377820a42e2723c17502ee391a9bac42d1da14dce9b7877e9d5f3abc6b481751e6d4abe12d92af06ad4dc603380651d6635b40ba8f3aa6df01a42b785b4a6db1aa4391842b08320024037536b8baa175c2d7536985aa42aa34ac69504cd4d9e320864504654d9608f811503a14d8e10c936185c6099a8e1c4ad23861cca383c5fb0aee16ba371c46b0d6f0f6c229452787a60f54229846b1b010a5e29381b8832b0de41588297032a001400886b6852f1b8c37087070d6a0a5c003808aa6bf14740cd46b785a61ada8b5c1e322d54d7626e83e30c8d4d6e06483db00aa00b29acc2db04d54d5e0f48164a6ab110c2a651c983c6042c0de8171239129a620480530b29266e10183bc92af06441be491592ae245443f812f1335245609581311229255e4578957025a29a29a9c08903954d46316834aa69f136c281534d87de17242c3534b8b121894334534986de4c829a3c1d303a201340545345889611d29a1c56f0b214d062de933f8ad2161a959c5930b22015c959533d888a11ca99dc33d02820d6a99cc5390a3d4cde05182caa66b0e6c1de533380a202b2998cd4b1f1a3f1e2138f8e9f6f09341ae4e199f6e38641588fc6a65f1a24996c6610ce94cae252860aa65315a431853278cbe19d2992c4a90c154c8e2538556a6431a2433a531f84760d2a98ec3f30b0d4c6e1f984e8a633178c33f53178bea187298ace531c9606fc6d6531382620d22988c6570cd14c3e198930d82560d22985c33106914c2609281d4a60f134409784eaa5ff00c4921c483248539562b786469c9b393497f8e550382379a726ce4d1db94c163278678a60714e4290530185f6183a726ce4d0386374a97fc1bd037e36ba97ec22f0462191a97dc48307b2108497cd175087d4bde07f84c8a5eb018410c86929e87121c1ec85a508413c067a181bf1e014bce04284850e914bc607280ef19b94bbe1b392ed828e0d72975c0f7058202a2974c1f1070e06c2973c2e7057e4b9611182aa978317242e28bc0a5c719543344bbb8b7e170c2dd8bbaa5c317945e352df8a06133c274482b80ae47ba407d2df101e0fc441552df87e60fb440b52dd86060eea91ad23508314b6e23e842b247e107a96cc03125af116404646b785621ada96ac05302b11ade04586b7224d4b4e0f1810b03294b468d886b2a59f0bc406e52cd820a042c6d052cb823e) (q (ReplayFast.packedGroup 6 0x19433c85630a4e043403380651a1a108c688452788524f3a086c5b70a6e398430c85a3109219e42b18e410042062c00c850502b20d542ca8f55101e16dc29b86190b4621243b286790ac63904010818b003214140ac835502aa1a2c34786730912078406a80d30192019423b876308de4e8c0e6832d24d639e46c085271a8a358410c8043021939e62118d849c8301949c88cfe9093019401080190c9e1934620818b02b1209e68684251a251d962d1861900d201946a88d4f084a355a2d1ce410866212473c85a30ac6333433c45a39c8210cc4248f5d1cf2390421988490c324f0473f80d50192132c033818b1d9a05d43b286730a0e168a3b2c18b0ef6209c28c927b0ed2081c3b2814f06e939e6720843308622124815475586be1d5273bc1751ceb477c0364e69856a023a733d019086a4072720c61910923f8c73a80671d824ed480e818b198e33c47d6878699e3170c2e4878126861dfa424c849085a109c30c80671eae05d476348498c324f0430c8427085a21240c58e76909316dc30c8427085610b467881eb09123904811875900d2016c7d18f811f9e185c2d98849204d390630c8427085610b406a80c91c82132c8114e418a164e9a678c0671d8d186606a80c9004a006430c8cf1081a13cc720842b085a348c7424e4180ca009400c840d09e60354064924119fe348e42784c499e3348c7338cf08ec719b43b14cf18b6e186441a8e791c8233c421692231d09390673c85b70c3233c42168e409cc70f1c33c4e4199e2115424480d5019201a40338e851cc63924233846d09963a046dd808507b200c40708cfd08423d0c74486171cd20b547208e5c99fb1c7c67ac72b087533c6032845509120344034805b004233fc67a846708da33f41ec8d030b3e437c38f872b0872146c28e8cf103ae06ca73cc61900ca10ac2148d028c33019430c8e791cf64ec467d4f638d8a3b3e3a185409cf3348c733c5b70a6e0094010801909e6062c208815906aa164c730c0671c8b19043c5c63b0a051dde2f2839b2139186630c88352445186669185b70a6e03540648067098a119c7678e451cf207ac242861909e214b428480671c8a019467d8e5902ea1ddc3bd85390f15186606a80c9098a3b3c2368db300fe20d433c80671c8a01a4730806519f6035406484cb00b619cc30c85191cce05bc7c04ecf83164e7c3398ece9a4720d406a80c900d201947b192231a46132a7b1c065212243b47b18d6ca1db4244215939aa12301946b491e31fd940ce322863f0a0540b606980d10d1e0eca7c0c0eb05aa3d6e3a490b90d4600140364ec5999610c46634ec3843a42aa6cdc23b0699340616d90ec909316943c04835804a0064326864b082116de2db8d0100ca212441a855f0ac635bc6c6818b1b3610947678d82906b21242db8d0100ca3b0c7628d9b1a0216dc4248ec31d8a158441a4f5580ca3612413c0210032193c413483580ca4e82413c64d02b1203e407882707de20d2762c065085210946c08d971ada13cc2b08ec49d8721242db8d0100ca362c6b48d8d03161584761842f1d9e35f2761c84900ca363a424c5b71a024f5c4248505084e10cc21883e71d86157c8164ec380ce008400c93bf1d92062c0ac81551eb20d540dd80e902ea07747618f7e909316dc68093d71092157c7aa818b1eb63fb47b1c42d1ff93d6e21591e29eab34042db93d71092158428285a29d8b062c2d148539e7610ac79b48499092214c7aa8ec51d9f13cc2d14ec583163cf2429c56310a521264248067004200640748ec520363fbc76584f3031607740ac815506aa06ec7618f809d8b10ac21690330ac614148128025003249f42084ec3a3be4512424c067004a006442484f30822192c33c85630ac2214c0ba8ecb08563b3a429cf6308563d6a424c067109210ac9db484990923b0c0ba8f529093157c76281751ea916de9eb876710a616dc848884c821b03bc08645b7a2ea4f5c68085b70ece214c06a80c900d201942d99395275e062c28c88491b0a108c6cc93cd09954ebe6b884251acd4e564298065273e21246b845b7804a00642db93c109e64ebc20851759a0245d49ca876700ca14640c58d69271e4ee29cad17527ae1d9c4298d0127664e542e193c10b6e21329cad3b327ae14243bd806727294ece9eb876710a601944248d8ea2eb34048ba876700ca4e7c9d951758ece34049cf93b89cfb18a41a4485790a60ebc42b4d0180ca340467d8e7d276239ea73ecd0127ae39f2743c4d309e939f673e8e7f0abe1d9c42988498b862122680d3d701aa03240348d010856109c21693c51d0a39dc7318e870abe132c262845508ce3a048ba884d0b4a4f1c74453d9a3564512680cd0127a7142c3b34d0180ca01a467a8d0127ae4f4c28688531a06167c424c5c9109a4ebc42453d380ca4f4c2af93d8a7a701949e993d9a48233fa9ebc5530956155a9eac72321ca41bc874800b02c14f4e06a80c9098a115403285192546134c27a846719fa01940348cf519f6340c8ba859f0b4e2192402c20d10094f462f180690b3616cc3c0820d254220129e7c4251b01361e6ce84251b0d4f3632693c6a6e71e1c33590910cda19443c085c926e5216e2b785928b4f170c2e4885a8b47008400c930502b1043616a805b0d7a4da434b85a70b4604340878630a797491c35153c985c2) (ReplayFast.packedGroup 6 0x1d7e08686a3219a04143af8f3d1a1f07ac0b0475f8ebe0432648c2b50115320e18183be909b399c218843320551c1613f8592893f10cc66343e9893e04343828f37109a3cac1f48c831eba324406a80c9086a3d6467cd2230989320e6418f5c87d3019c74c810500d23c7409293a90066016c01280191bd601fc0708d0f19f21acc046845504fe3c5c8a282190d4a1a5c36483e9026e3d44272840c99f337ac0708125275233e2687cdeb01c2019c74c80691e3a04949d4803303761dbc6878f4503d24f22687c02101a206c41bb92e91e4a343c159827f1e2d343e0348f1d043a0b6c07091a9224d213608680670e0a3a6408280691e3a049424f93a901a2008487982d50d4643fc86692291e8a21340dd8d0f1bd61dbc97481b11e4a0ddc9644d0f821a127c382884d0376019c74c8105024a4ea40348f1d21e61a8c86692290d561c4416a80eb0192006405282ad1a1b0ef41834c83886a10cc7ac846d1ea121360338e99020a04949d480691e3a43cc35286c90d6203ac019813709ca21347ac8c831ea210cc7ae4c83804a0064206845508da02346f5484d886a3d723d1c10519051c163d184ab093e10d4382810d01d200cc4268d0c8957154c2554d0d80ce3b3267dc1dd225d1e8e3d1849f021a019c7648ce7820a05dc645c0e9006646b23afc10523551c163d1849f021a05dc07480d1019201a40338021003206ec0e181bd0ebe3e947648e2d1e0e077405281b1055a0ddc64590f105823dfc7df914504320b6c3824c8b804203440d8837700ce3b240348fa51fa233ec87990b70d46403487f92e9258e3efa3afc49f00ce10d4766849f086a01a47d4810d0376127c21a8c8b03861d7c7174c83a35643ca3afc0d1004206cc3d1849f021a032400c80a7014a1d7c87882c1086a10c46738d0d08d640a47c18fc1010a320a686c43508624072673c47f08f640a4235852920351d7e0ee802101a206c421a817701d233ec3af8d0d19ce11ec814475f99f6032400c80a701a200840d981dd086205dc074846b0a523b1480d86790aaa11fc85b8ce7200a40b43af4d0d810602147de8387216e402a67dc02105aa0b8416d8fc925d23ec2673c1dd02ee03a4019805b2145322e0de8f0899070b6c865484d83ba39da3cfc4ab0f3d1e8e3d181dd00ce0784765849f021a157c033817701d200cc06a80c9098a115476684331d8201b423686a51b8a1ac430c47a3893e04340bb80e900660354064884d098a132c22a8ce719161e8c6414cf9806646c2641c45502ee03a4019805b0cf2482c3098c83086601b435186a50d6218647058e311c4e0b5423392471c55320e0bb80331c5e3f4c30c912b21e51e8e09280670c9620d46418cc718d2075c08281c31dc20fc43d14c8b81aa032426584c508da11a46458cc708663332645c17701d200cc02d86792416184c64582e319f210cc80b93cb00d933e6171817701d2016c8148fd3248e475a673c0d50192131424f810d00d2339c6fe846d1f4210cc7d44ce780ce01a4752810501aa032426284550066186435990d50ead322e80f84332061213624f810d02ee03a4019884d23621baa426c553093e04340bb80e90426043442681c318d2488a426c1bd0376034406480210032029c234884d244e06ca426cc8b2445127e032810d1a66127c4268d8b00ca314c911484d8aa601940338d0f03ba04140b8816121aa1bac36c874318a6034401080f1042606ec0de8d1f0366146c33c85611b1a11fc2a0449f80ca019c687810d1a660774082817102c2435437586d70e2241bc368884d1b1603c425582130376070c24f8ce689571554255449f81e201940338d0f03ba04140b881610dae1c4483780691aa2032402d8019014a0ab467d8d5b19f20b04254849f1abe1d7c16a80c699f703c403280671a1e0774082817102c2435437586d121de01a46a880d10042020c16d821d2172449c24e8377042606c40de8d1e909b019469980d5019213142658601109a33ec01c804119ce11b46be4cfb88aa1ac403280671a1e04140348d5100b61864673846d1afa11a467c8d891ab60f5c4244cf98192006405282ad00d201946a882c11abe0b5407783088c33070c30c484d88aa1b24358806500ce343c6998171020a01a46a8812500b6006401181bb106e2014673846d08d235f46c4804107ae04d40428017068a08646a1920d04c12126041821d0d2d201601c861981c602322dbc039038204da2d1c1c323e1082e32084f4821b035406480650b6e18642d1810d1d12132c6a28849041633ec0328d331b1e062c0348d51241619e43098d910b3a01a42d9861d109a1e0434688048417035406484cb00d2019c0328489041633e46a78d0d1b0a062c0f5859f1a6240646ae86170b66361c9e8884ca033167c16a80ef24921084007801526d1082e244884901aa0324265806900ce01941ea84251a06344c0c581eb1a72355c9e3806900ca16cc6c3805b05c6169442687810ec21084872820b21d13d5674385189a8b168c30c80651a893a2630c85a31d0301947448e811af93a262938d8508463662086c5a30c3201940868e411a653a066c5842f1b1d39060328d619a6201942128d38821b168c30c8065021a35169d78d68821b168c30c8065109204346be8d8f00ca10bc9118d8a8ecb01a43b1c6630b69043630c85a31092)))) (q (q (ReplayFast.packedGroup 6 0x5dc07480330aa6070c73a45a380b6019c03280191886488a02dc0670032019402d8563a7323442255c6b30de608fa02dc3e90032008e033842b26e900661f4805b084e10ac21680190046408a0afc64d0c921462011c023021a016c0b9875907d210b42138019020a049406a80c900d2057c2658e870a321d9c7ab8fa303d6122407487a321723f3c1718617204d057e086805b02e60fa421684270066006408285530abe3d5c0748dfd1b81016e00c810d07d2019402d81711ac1016e00c8023021a016c25585190ece057c29b8e6089570494743415f80ca141c3b287730f0216443bf83f10b7a361202dc02300b6142c3c3405b80460064678866c80330064011875f07d2043406a80c900d2019402d815f02e612ac2d185070ac6349c69b859f10ca169c20185050989158e0b980690b6619c406a80c900ca158c69b8613099519c641a86788b4720d403286790ce614642b1c5631a6d12ae0328d3882bf057c283875f02be19c41f3802300ce1dcc28587670a6e4b7a0afc02326e5016e011810d02e24dcc41a8fad0ebd0066011810d004a00640af817109561dec427810d02be05c401184ab0eb203c40ee83e9085210ac41a875f00d2019422a841719de355c2358d950b46358c02d803f04fe351a2d1c17108fa1d8202dc3e907b20194215842900d2355c086817100461d64082875f00b6358c731827f0ed2351c10c801720de48a41dd44178072168a131c6f704cd057e1f4842b2725008e28683e9021a008c0af841704c610a428793930956215a131c16f020a01a4032805b004a00643ae807f00721aac6c98d551a6e120c1ec81dd0386038c4028455081a139409b93770d8e4334349826313cd1aae3ae883507ce05bc71684550d5600e4082806900ca1efc6938d5301c6186424183d91dc21abc39487d108711efe01c8087020a01944028d2b1a6a4bc416a848307b21efc0f181e91a2a34bc407871f0842167c69c480f80ca016c01086b11092023469481bb25d11efe02d88050072021c03f810500ca008486887bf06be1ac44248d2f011a34a40dd92e919b5201601c81051b111d760b7810500d201944028d5b19d2337466f80850906203c3ae8ce0901f20d4355d20b0d5520160b7810500d201946c98d551a6e120c1ec81dd02c21b6439384210b3e36623b0c1050eb9105e0af80250032105c284840c882f057c20b802302de0434082806508aa11ac3b0880f1a6e0774402480f821a00e4011816f01ce4e4c0ee84ab0b451d8601183e900ca33ac2148cee8ebb0b54671469f8a5206ca20bc4671c59057e011816f021a04141f480d50192019434f8761082e39040ee815f098a1154234875d19ca20160e18d5f10091d7606a80c9098a11a422a81dd020a019402084250f7e1ac430c8cee8eb718dc319850282bf05bc3ad8e41020a154c2af85130eba0f54020815f101e192c911415f83ba019422a846902be02d424485a319d9057e034806500b6322c6a4815f19c1322e0ee810500d2019407785a319be322c676475d83ba01a40328d4f1aba360c16a80ef091242e220bc3e900461d843ad869f02de0434082806900ca016c20b875d0906348c6a78d311aba35d416a81dd01de4e5a691c065084a34e421280651ac61094082806900ca348c6a682d719c5348e07781dd020a019402d82d521a20d7c6bd475d80ca1d72671c1dd19c5105e1f4875f0046105a645c1eb1a45105e06980d100ca105c33c83c307651d6e645808500ca1d6c234875d9afe10946ca475b81aa032403284c50eb6144c911875d07da3142645c07f00ca33942128cee8f7f1b440b0476180463a0234fc0230ebe0fa40868e8100ca1aac30b8d8700d216cc1b98065020a01a402d831d04fe0da42cb87bf1aae36146a385a507aa010410c87610d3e4d8a3dfc065084a169c3df8d408d570354064850d0995105e62c842518a1008e1f48427085a363464580231ab63d5a011cc8b07d210b40348f1f19160fa408680330ebe0414011842d02de37cc20b827f1e31008e6458d8d07d20434705802301c203ac6f140239c5a11540b7810501aa032471390f30d46433468780230d5637c4300855f099538b606a80c9004a006426285130819008e87986a50d6200cc011808e9c4f10b479746ab885a43cc16a86ab0e220c246f98023855a041487986a3219a48a435286b1085a00cc011808d056207047728f4d10d23c9a705cc8b07d210b42138f56991704340b78c8a9b8307740828dc121aa1bac10981c31c5137f60748d5b234a370668790249ab720d46ad4d8d87d204340b78c8b085610b47b24417843201fc07091450d46433486192f502c2105c0608266991704146454d2385aa338e07790b88ebf0434092937100ca1d7c671939b1ad9338e032875f07d2338c9d7415f807201fc08281dd0c32038c35986af21aa1a643a4826302bd338e6918455021a01943af8c4d1ab6338c01c80671a1604146968d8983ba18646afd1a70d65348e06a80c9004a00646914d5b81aa03242368cf88ebf0fa4216875f01d23cfa3afc10d006601b43af93c09a8b0f6421d475f8ebe043403386a3219a0fa42158f3b1d66350e0ee8d1f820a05823afc065021a0494033818f106a1a9435883e9085600cc06a80c92446131422a846d1a3e1d7c29b8faf26e5347e74a86191b81) (ReplayFast.packedGroup 6 0x2bc45b9839b18354f5e02680f70149413660a8c35183a2e1429c904ca7a308342ac53cf813e101423b53cd8c9a49ea9e5c4a30aad18be3179338a78f190c1c553c58256072273ec575048a164a5aece7d0cd527e65ae808913f14f062ba82490b254efe044924ea773198c32353b784da15ec11953b5846a48b41dd53b38a1224da9d8c057275f014c27a53a985f6445a9d3c6390cf14e969be8ae6a7430fbc2c34a35a08e28d27d0c50f1f41160e2c18630882b10541a3539b87e213a29ccc05708214e5e32a8657160d4e561f687d0a7274ac45785391865e0e2a276c3f309d94dd609688b6a6e7022470b53718c6618d42d7536d8c9649ea9b4c63f0c8616ba9b0c1b307660e3a9afc73f0e494d669858b00a6830ca4311528b8b2e164c203928aa1170e4c8455303840e0efa898d1310c4514ae2958646a5eb04bc43c52f184763b0280bd0170695461e1949186a5c7081c10188aca5bf197488852098476482296dc5e320594b2611d92b0a58f216c2d982730c3d39563318e54a58b1a1430d529f8cea09e430e5289834e19e431b852ea4f3022415d52718112118a920c04f014d48f619891dea473081c99a5213a4260d2a919c31d059148b617d82c8a44f0c748d5522587e639d2909c62f09d947c616482cb0c46093c8f1c0f9014d477e11a8346a3bb0a443b382cea3af064493551c3891e125c31051b389c606bc29751b1810e0b3a713ce2709d946be098927888bf128c22f51ad894615728d5c25105913aa61ed8ea8a3530e448d3c38b03e206ca8d2c3b3071545d605082ca9f93020403f92629baf01fc0408de11bae3f243c1859b1bbd450e24784ca9253081c1018928a27b08142ae4e779cee260a89cc0d9076544a611a858ca203101493850ffa1be43b600c90e1a08e1f6a86fc01910411fee00c87faa1bb0bc4868c1f10761432e0929074a18f00a400f8158a16f009c0dc50a986620d2a848c49b0c2141a626e802ca09b4df45805031863a0b3a816c65b20530e6c33f5027833e074a805c13120e90f8e1f1900aa04b08c41118592a03f16fc1d7501ba5062a5a80cc1ef023206ca80bc62f09d5402e1ed85909fa739f43344fd1872606441c64fc98ade3eb27e0c20703953efe2b485b90b0d3ef60988fb189a213b2740c3191d013ebe81d82889f5b197c2d74fa98cc2191a7d2ca41073628aa1b8c37107993e8e098812f110d3e861f080290cc23e0e0b685029eff00b41a08f5189be191a795c131025e21da793c53926f93c9626893389e3f04b488e4f1d8d16159278cc4d126053c5e18f82ce9e130e5c59e4f0786320b3a772c05708ed3b86098930a9daf04c42754ed5880e09742ca4ecd938604c46024ecb8bca4272763c3210ebd3b1611a834c9d8304c41a64ea984a21652752c39707791f2e00c87ca9d2b09442c94e8986320f22740c251059d39de10288ea9cdf39b472985551cdd39d609884ee902300644084e6989521572733c20d10e5398618e86229c830c6c1674e2f87260f3a716c4eb1c4f18bc1a44e0b875e411c51d4dfd840e15726f8c0ed2385065616b81949bc707948804dc1822246ca380c0830e0136562dd92e28b4703bc2d1441781c6105a6c6c0ed26d936261f793409b0f03cc9444d8381da4b6a6bfc1eb2479358e245922c9ac307a48544d5f85c244a26aec0fd22c91e8e24d87a28b6f041c2db4d5b807639a2424c0611091149e21685269aa7079c9af4bc18b762f026a7c0e723b9353608592c49a9300e491c4d4781ce484a6a0c177235d34d607890dc9a6303bc89e4d2b89064542694c1ed2285348e03190de9a1300c487046ab83e61aaa682c1f30d3d043607b810c8c3300e430c4cf183ea431a677c5b9100d33b60fc919c99d70d9494f475181c21d42674c33907150a5e0f9829699cb0bbc8264ce1850a187a66fc5a5000d33762aa846099b3069c2984c91834e322e29786450721320604080832231310e24c82f301b92eee092834c9773197c9a446bb8d76000c007923493cf190c2da486582ea4f2242bc0eb000d1c2e19c838c8d2b0abc3854007800e1a5241ac49903f21542413c21d26b1203e029815a900b0fcc43347bf8b8e17042e58c2c8f4f03dc162832c8f4710ac426479f94a62e8c09889908f0f30041f98be68f0316e43bfc5c70b8a2f0a3bdcbbd17762ee214bc121052d1dce03280f520d11da60c1807c8ecf03d4919476589aa14ba0aec1f302b91d862bd802c8ebf1a34310475d87220ed23acc1210a5606e2355c49527491a4e2be84490bb105f6088817c8ce307d41d945a7844209c22b1c2a505910fa689c819a821b0b048a940d587aa11f491286b321ca106202dc3310c61008e2d293608033019c032801907d2008c682842d0ce1008e02d806700320fa408681250ac6109c215842d0d26008c0eb8ed100ce03540648069099619e43098dc71d523b5c2d981c30b4a1e9a011c427085a019c0118d5b1d8d158e086801900ce01942b18cd90386016c1f4812501aa03240eb879f1a22132c032806700d2342462186790c26344c2d9859f0f4d158e032801900ce0fa42b1806500ce356c41345a38386324202dc01907d2043402d85a70b451a4e03388351901169e216855f00ce169c33881e11da919c60338e9e8b4f10b40338e9f085a109c03385a71d8e019c6ad8dc68b4f)) (q (ReplayFast.packedGroup 6 0x53cca5b80dd065252caa8fc3150bf2187aa8ec44b034e4642a7cc09908e553b601285710b22100c28c80250ae2164420383ff0b2608d473e921b02cf4fe401681390346137c0b34025a93e0092a6bc0f501511fae2b984010b2106560728194804b0094a7c85710b22164c2008409046a0914a7687eb005a13cca6b47eb8f96006487c87eaa9f30094a7c551b8dba1a92a8cc5ad0c8d545e1cb88b8aa2b192c94e550383f20ec2a63c52d0a6615340f980dca96b123c26240258ae216442c9823504ae0914012840129be486e3e5801925621f6a012c5710b26095c2c892b3298e177c01280a921d64bac07a86230d1a5454325929d0ae24acc2c98257004a02a41ee859121d6177c975862329221a3407a94c720760a3c92f92930bc6192c90d40258c9615c495985df25260bcc2fb85910b26095c20680250cf2540c30994b52a21545681d8375051d52d60e9819f01ba52ce03d8100a72b03f4147521b8712486c32893950cd652ca9cad283272a52d2a5ec4092979544e93f81f103a5537ea6f802caa23075c0e9811325a9543e02a8158a9d353a45c9550d805a068c9fd537f89ba0f920b3c167024529ce53387d114e5390e2fc85da99ef390c696937f19ed542e15783baa9e3154428154ef8bea176aa76d4e529de53b411194f09ea3198c7a8550999ca525285bd0b70555541e0fc838c93ab0e6c1cb89d486fb0e5c1be536f834a4dbaa82c2e705da176aa81c5710c9619e430a92b3252553e6a7c925ca9ff0b9c15554b3a96653faa11c0cb2845540602b8590a9ff30243e88c1a9a9f00f46a754fd86720d62a7dc1ef023205b2a7cc57125665392a7bc1f1037153d619c8366a9e70f6c01654f181b60aaaa77c5710bb6177c2fb94ed87c6114aa75c321059d52cea598beca93b0f842295395a93a0e6c9ca529b8cb64a6aa74cb47072a2c32a73c1b903a153962b892930bbe088ca69485390a634b2a71c4df024553860d0852ea9bf04fc0d181d0a98f17d494954c18c46531c30e4d83806a360aa54d4a9298153761cb8a9aa9b710a421a8d68a9b313dc27d8226a9af06940e854d58b26190c1ab54d38bbe17e415554d1827a00b2a67c33b067a00b2a5ec401297953369cb866aa99353240c781690371532e27f84f90c8d53260b3818ea98f124c26254c5892213127c0c0611f01530e17b8270a97b053ca5e54c196360e8455d54bf872e1a02a5ed33b06b60cec01654bb9ffe19ec7ed54b9829e0d72a5bc19d0272073aa5ac683213a305c29c8c22a9672f2c1f68c0883f705a40fd54b1814611caa57c14506b952b61ca88e08d77018c35d54ab96220e8455854a987360e5c55454a7872e0deaa52cb730a722df25f5cbc909462faa9cacaf115b22b9c9ca8acca947045408b8646a943197c2da549f8ae23a52a4ecb5b16e62da49ca8b509bc708746f15499894a1842a01c09703a54dbe271852e9d5319a41d79402991715c415285db26de3aa40d38c8b19da0e3a754d4991d51297e52f84a314ad526615280a304a20b329b7c571054a176c2ef84970c96525ca4c863f293a069c645838f24f647f49b791eaa93b3aa432582a50ae2177c2ed8497292e526431f8ed5266e112493d93f926de416a754c2a50ae2177c2ed84971d52114a900c3a72401526e0cf838ea9330e441c5819f034e0e9c06e802508a649f41e29336a92f025c18f82caa92b198c2d854938ca6195c5855491834e14caa47c0cd01960ecaa46ca2504762a42a45c28f237e0a22a44c5bd186d521e9cb8666a5030d949405485a506284aa41c2eb07655206a2c8356a8ff13749ae83e4a8eb0fcca3a547d8a9249b2a3dca2704762a52a3cc2350b1551de1cd92dca8eb0fc45ce4b9787e60fc45cb44bd897a12d406e5473a08e4a0c581547187fa0f92a37c68d062e0f42a36c0a903a551ae33186470ec315e43b0540d8af65032a34c3fd09e9519e0c89094a8cb1724336546389a6518611d945f869a0d1c092862d28bb50cc27a545ba1022512a2cc24304a600b2a2bd2c9159d51561b69280a8a713742bc93b8a8a314e4492544f8cb64f8a890d1210959513639486aea897094c1ad5449a5622b9a5cdc3f307e22e6aa23d2c915d5511604f81d6a88708ec67754418a6e1a02a1fc19103a150f610693348a43189c290543b894e1572a1cd2b115c950de0978e2ca86b04bc1a6543387ce162aa18c143013e0752a17c4a90b8e182aa16c23b068d50ae0978d9a900f16f4403542987e21f42a13c12f261550960268158a8470364262436786ce1eeaa10d04715e5507e29c81912109507625384a3174d506e02881d4a833128c93a52578722495c1c6541786061832a0ac30105fa031aa09c32f23bd5046173838aa81f126c29b8556a81b09b42da540b841a0efaa04c01d00561032a03c2570b2d501632d867ea8071954549476d80321db2a00d3f907154e5e3299396a7ff021c23253fd894e12a452753fb871a4fe619f834100594fde254903ea7eb0e2c2e98646a16304dc8588212a7e7192c19f85750c8d4fc62e5866ca7234e441a353ef824a3b129f6c23525622baa9f5c62d068d4c2604393088ce30e341c882f10ce14c0e181930288c3129c0448460a7d315bc2ca53e7856a0d329f2c53927054f8e29c8680a7c3128c43353df880616429e2c08927894f7613d85b2a7b7) (q (ReplayFast.packedGroup 6 0x272e55a83a11629252607490fa928f2da44c481311499224e7d1891c90e321c44498949025e251a449c12b025a272a438c89310e204c4444560387aa4a62b00c05708254ae6028864b0c9a4ae267accf50e61056e02a815aa36f078c8db4d5f8432357aaffc3db0821556632f85f52ab1545e85c93d526eb004c20c499d872207c41c549599102267409789589177545c45d4fa39f464dd44af49e19466278411d8af4abfb190c2e9875cabf70c74afcc2350ac557de1cb839b154557d608f81b0a9bb0e6ca6e4b3195d22cc41ca8b6aab6b5414ada55f3841a3a9273cc42b1cf157c6959840aabdf0074af6c02b082157ae26993b8abd3477c42d55e7863a1872af2c6852659578e11a82c6abc347e42ee4e519e6605d4756484d885a21326c8c59f1b211dbe3b78e508ec715bc3b149e78c7e279aaefcda50b0a36c2aeec1bf042545fe2798410a157086417090aa9a47348c8bf8d52abb700ac0148342a8bb133c315945cabb30934a57420b8806082c94b55d780521384ab5c5332ad614b2aeac2c105d60e440f880dcaba700b40d793faaba315c401482a5068249848f38391092e06bc22955cf854a158c16680f7014d573612682c8866b171c9954127866a049c1a4512f83c244baae3cc592b8e334a895c49723951d468958750ab8b571453755cb8a6e4a3a43ac89f118204c443a55c98cee188aae3c42b199957161f98a60a3034604aa055c388d203e424784c6ab8308e46774073a30201caadfc71d0e2d56f623686bea46b03b491a4e438c6a390aaddc2f90bb556e64da813117e956de2f1867cab6b17e430e55b38cb60e8434055b18b7e24d2ad7c8b5047624daad6c9a1025e2572ad5c23521f156a6324864f2b4f24f40978a90ab4b03dc0eb55a38cb60e8433f55a18aee176aacfcf971d6e0d7c7ef559d872a40f41dd922d852648b2acdc097059d5666a51802c82bb14cc0ae852ca69708ec9a5559785420e428e9c01d23a556560759144ab2708ec87c5591a562231266cc44b19b1541e0f99506ab1f03ac07780f31a6d08562aa8214ab17017407582d3018d436e1dc82d721b545268a49144a16304140ee90b0a9af0114a6b558587420cdc1bd452b8a560e42a77c57729dd560eac595832b090fae15a801500121bdc358869d1ab608fc2b583eb0b0d56362fa9236ab17070cac255899fae167c7c555879d962512a06c59f141d2c66331940d2ac200b255ccb8d16320e8455c4cdf8916337a76fc5390a4219f26f4cedf038206f46f44edf9baa070c76f4e519b6639640df8e50ab0b37940de8dd0ab07070476d44ab80760ad42558d5a8e1f1bb43875581804e054aabfc1f907694bf697e82aaaafb125429486b6836b07c41c381b49cff3a142158e7eaaf7125435b55798a3606caabbc3df081d55d697e907ca293452418350bd85ae42f2748c1df1d2155ce1ec8483083555c6018806eaadf032c06c84c6aadb022444d55638036558aab5c1f3036155a604180811b99559e36e86e88e07086c157870284c70b6c13155638052103aa42c02b00520d0c8d149b182e236b24c2c9b1110208344c2498d932a263c29c898ca70b011c0ac4a0fa492106c506c00f141700548554a0994122dfc47982051315282650489b7040624c2504c20d040e221a424c48d0902155a131c84904c5281e03e828693f703ac9c28070912322444f8d4851421272602b82609123142c50489c906e60dbc44889db13e250f450949c9a65a558c4e48685141e27ec2e385c1141628349a183e70a0e143c50393871121558eab18a1129aa282cab38685141e171c4fd5567aac628441b5932ca9ab0dac12a94d4aac7558c50685c313f5558eab18a0b0b9227eaab2d4cf005a04ec1ac556384aa216aab0c5790b69557e2e2934aaabb1254229473b8a82065c36e873aaab740ec14655598aee16c28e1d1c30bee1762aabc3190ac55556228852c874707b41d1954caaa7012c8c655518d1a0c9c98b554f97720dbc7d7554d81e611fc852554b80ae53caaa4c06727f6046401655478b4a16747f8485785aa215a8aac05d22a955160f58d1eaa870bbc06e554189060f6420c553f820e076c0cb4231855608c42ec553d88d245f4053804f0ac554ee07e855f298954e62b885daaa6f03ac03855358aee49824abc33712ad40be07983be9d6b3ad48178d6ea1c7122c10c90e2aa6710dc2ec5531821e041427550fd81d2084487e806eaa5f109c811552d82e605c469c552b866e0e541b055298d1a0c8430e4ce9854a33a2a50c56f00d25282a93d261054a4f1a1b8c68906e1168e01c85a29b0f0b646c34d4382e2350aa92c0a308e91dce0fc87729ab703946ad4d4981c635228b3c08122cd4f5602f93d4aa4748fc20c50e38b4a438c0115235886200dc0374d8d82ea3634215906f0eae004c0029234aa43012484353e7a7ce0efaa8fc31d049a0a42a76c31f061e0372a59c05520f2055290dc25110b540c602a840c9e2f025c78b40258c96009482b825529aa164c321929d273e0d6a012c0252436028c1289030a437545401294071cfa52cc20187eb0b2e164411a864109ea04fc90d802ca96752cc28c54e5889614caa5bc4850a3a42ea31ec63d0c7e048aa59c0250ae24f7ca595407880e501aa59c02529da39f42b885910b26101c11a94e5256a119c222951f2436) (ReplayFast.packedGroup 6 0x36f411f849322ed41766a98d6386ee0ed2507c1e120b9280624082e521d11bee04296391b510b1e28d8540800b369c10c8db300461bec37f90af20de1c9c24582e30b4a05bc0308da30842003c00982c71b7200146db8cf51ac61b0a163c16f1a1e46d20c0c2ed22110016b0e8dbb1b6600146de859b0916019424880fd047e0374168953b1b46358c17d80ef030210946d8846709fa36d46cf83d927aa1082002c065092203f411f80dd05a2368c6b18db305ee0bcc6d38da90b3e340427e8004830336ec6d98dbd0b3636ac03280fd047e037416881812a8609dc1378da9058e36941578a00830336ec6d98dbd0b36122c6d18dab01de369c2d98715141e23fc14481dd0302367aac1d3d5083146d6ac18d9e904f42bc4134cf581e2368a134ccf5095908fe6d996171b4e09a46cf81f51b5e0b8411f8db71b4603c48da8cd7085611f400385a51b7a08fc6db82691b3e368c07881ef1b4202040ec96171b4e01840fa8daf05c207dc6dc91b519ae10ac82e860101b2035cb2351b5ac2e369c030823f1b6e09a46cf8da301e211f40f78da1010207640fa8daf05c243a487280cb030646340258db110cb108c8fb4269847e36dc6d180f108fa585c6d3806103b221946d781f11b4202048da82692bbf43a48729627083d09a6b0b8da705aa36ac11f8db71b4611f40788d8d04d146d6b0b96231b4d219611f8db71b4611f407896171b4e0b84b11826a847f08fc6d5886504d3586c66b423f90ca335c6dd8269047e46d43028dbd2bbe585c6d382d51b5a585c6d380d901ae0a0c6d2821904ce591e2cc85feabbf05bcb0b8da705aa076406c80cb1b5a0604002c0051b3d08fe06582692ade585c6d382d51b76219466b9053231a46fcaef8597005e369410c830b04ce1bdc34e823f055e36a423a85d50bae36f4a4a860518550c2e2cf8db284d3219466b8da301de585c6d382d51b7601840ec86010e2a591c8da90532bbe165c40c88fd06161c3438486f904d21d22185cda301de585c6d382d51a620c2c6d7820303e2073c4c851b5ac2e369c4328cd71b761c546d2821905f60a246d180ef05aa01840ec80d9019605bc0c08d9f236a1c346988daf03e2368404090e9000a09a61348db2a36b585c6d382d521aa1be4132835f1b5e07c48da564785f6219466b96170512591c0c69052ac8f36ec6d884251b6521966dd88652c8303a46d150b58c2e132a432c8652c2e369c0ec8db30b3e10b450782e11b5e591cb2090b500e9591e0fa8da302ea367a8dacda1259a46d2b22c5770baa16c2432c0b510ca590e6dc84891b652196b0b8da703b207dc0fc8d9f10ca36ba134c0c52c2e369c2cf848904d236e40fb81f91b3e0d7c6d756398baa36d2432c8651b45585e6d196392c2e07640ba80e91b3e36b40fa81ef03ee09d413c8daf1b4236e46dd8da51b560b5c04080351b6610b42449154ac7f03bc6d156179b5a09f4b0b963f219a59060ec81f503e2367c9668160ac7f1a8cb1f9638a6bf0b649af563f9b7658d40758075085a36cab1ec7190e4558ee2458db2ac731cfc66b563782ea368ab0bd6171b4558d6a918daaac2f36eca9196171b7a36ac8a4ccd71b5e0ee416b80e92c1e369401a9149055e36a481d8db30b3217549218db4ac2f335c0748daf2a4636ac3028d310e1a583c35391451b49548e13c8daca6bf1814185517181da45520b1c42d018a02cc16883d902c616642d38da5006a548a0b1c0b3248600d40b14399894e085c1cc83baa2d736c41ea935ea0ef09ecb0b8daa8e7f09f46d6426b83d2017c1af873f21d21a6c37c801104d51cfe005800d22e10c2630380f305a20bd41788da71b521cfc6d28d0120ee0c2236ac2d105d20bac6d38daf043a0d7c13586d522d558ce8938216ac630f04676512782de05d40b68d9ea0bb11fc82e41639b5a09d46d2400580ca1bdc37d90ef0d3a41bc0b1816106be001408592cd1b5a36bc14181f1259e369406e8da905d6449c6d5562f8e2a36928c2c065230958b6215855f1b6d58ae0ef82d70e9158a604182dd21d145de16a82db1b5645dc6d44d6383ba358ab13c4291b75589620d96238b3e36eab10c01104c9587e0768070ac3b36acb0dc2851b5912ce0798609096558662cf8266ac2f0e746dd4309855e0c22b0ac48b083d4d7e2cd8db12bbe109494c935f0b99584e0c190529d87020c76156119b52499c6d04d6389fa367a39fcd630e7d42362d2848b21ca1be420d8d87802a008a6b1c0f305c610ac66f474f855e1d3a39fccd70e2b0a0c6d645f38e2a099a2e7d60b1b590e76b088d870b3610a416c847d073a106c39287411ac50e7630382d901e6166c214847d00c6003c20f872521ca1cfc3a0873321d2173c2f984b3073a14f484656118b3610a423e870d21ca107a6c1cd832c1f09d46d64d839b76166c6c18da4ac1b06146d6560b9b46076c6d0818529f558260118db2ab0706046d654e98b4a0f542458420a24f086c157823d221a449aa56c2c521d54c5604b81d69e130c74ae64b3fab064c5258bcf0917092a9e5538ab715723654a744ab995722d0c1ca8b06956f2c0c5c38395167d2a9ea5489d71b2a2a965528ab707422c5a552c39b072e2a924ebcab907360e5c55349d593ae27544f2839513d923ce45d94ad11e5581e2d38290917722ec4675605803a09c287dd4a929d1))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c23c849709261b146da8db70e4e0f64b13841886f3066cb1f86cf1b4e04746cf912d1b6604746cf8021047e11e423e80dd1b6e03f466b87551b45066eb1f85cf1b7a1b3c6d3811d1b3e078c6d9831f020608fc17c82f31b5e36a41af83790a8e1a6c0cd848908fa146c6dc8db70abe441a2e7c6cf1b4e04746cf81e31b660c7c2d2848b0b9e1b546d5963f12460d7c3968dae8dab173c6d986cf1b4e169408e8d9f05ce1b546d445cf9b661b3c6d385a5023a367c0818021047e173c06f8cf52c7e1d0406e8db71b560d7c248848f1b5e36b46dc8db50782471c69145cf9b66122c3678da70b4a04746cf81e30102017c18f86c30d8a42bc39385ce924736cc245811d1b3e078c18f80810d9e369c2d290d28e8336cc08e8d9f0206008411f80df19ea03746db8491091e36e46bf8db48d9f009c36787412c7e36ac3a9c2e904e11d063678741023a367c0f180811b660c7c3a98dbd1b5a09f46dd8cd70b3645323a9c6cf004e530a3a0cdb3004e122ca618dbc8d9f064408e8741135236dc0c8875305ea248c08e8d9f03c636cc0818021047e124c6dd80dd1b463b3c07e86a30d9e335a4d4c1910ea60bd44918599023a367c0f180811b66017c18f847d2bbd248e08e91b50e811d4e3a98dba8d3704746cf808103c6040c18f869a8ea706446d9811d1b3e008411f874105ee1d4c23c847d01ba36dc07f80fd1b4636ac66b817522911d4e08e81910e820bdc8da8599023a367c0f180811b660c7c6d6827d229a335a3a0c63d26d216bc32081228e5b0bac1788dab1b5258fc76147198e7e369a388c11d1b3e008411f91ff01fe36bc8b9835f1b4d1c0e18f903b1b52020c8aa45f1aa46369a2a3c6df0df2087414dc35f04c904766d9811d053636f417b8da705e636a410e831f0a8e588c1334547823a0a6c6de82f71b4e04646d082f91b5e0bcc6d48379043a0c7c6f1429b85361bdc08e85471b560ba46d382e71b520874b04429b8232368408e85471b560bac6d782e71b520de41748da7043a0c7c14d45479b6617c46d3870319ae017408c8da1023a0bd46d7963f0a8e020418f848b0d861c4438c83b91b451c66b1f935f1b751c0e08c8da1023a17c46d382f51b5e0bbc6d483791b5e368c1dc963f0e0609dc6d245f1ac7e13f46dc848d0a8e018408c8da101020c7c87345cf8b9e008a2a3c1191b42079c2d9411d9b66151c6de8021047e047406e80df1aa6369c08c8da101020c7c2d2848b1b46076c9248a0a8b9f00542104547847e046408d8d291b5e173c6da85471b65173e2ea875c8a8f008411f811d01ba037c6948daf1aa6369c08c8da1063e040c24185470b6713f46dc454780c202040f380c70dc2417221ec0c70e32151a100d0e52a81047621e8d530232047467a91b51b6e12442478535040210feb208cd68403368467a8db7091e36d42488db90a3a36f40e785b31b4603bc6d58da71b6616944d482010502248c0028da4887b173c23c8d531b4e018408c8da101020c7c00d86c321d21b1485790e50e5a43bc6de843d091e36cc6db85a51b0e033c3a98cd70306463221ec1191b42020418f84791aa6369c03086c50e5a43bc6da8dbd08f2020418f80610d8a1cb487490e50d861d04949843d0a3a36e42488db31b6e16941ec85f10836129421d443d88f200a400d843f087a0f5c22a840f1b6143be23c8499092e36cc6dc8db50a3a45426f1c6f7053743bc14d4d299a524f548da81191b42354c6d3811b023a4be40308c5d0a02191c2e98de2a7ab34a48da81191b42020418f81e51aa6369c030811b023a4be4362872d1b724f546da851d087e0f646d953d59b4201842ea8de39bc636a297cd64318ba36cc97c84831b694be62e885010c8d46d6010823f01be33d406e84931b6d34a608c8da11aa6369c010823f1b7a46d406f8cf501ba36dc248848f1b6636e46da851d1e8658f469451b59b7a04646d081e51aa6369c0308081063e58ec873d0e921ca36cc2d28a0b941610826a9cdb318ba047408d802704e216ac6de85990232368418f90e70e7e335c6a9848b19ea36dc24784911b6a36e46dd83d90a3a10b497c841a9aa71cfc6a98cd6a1cf317408e811b004e09c42d58dbd004208fc06e90e719ae41dc07e8db6a1cf008411f80dd01be047408d802704e204646d0831f1aa731742d58dbd091616640408dbb085a173c873431f804e3174168831f1aa636f413891b51b3e046c08e85aaa36b0b44010823f1aa636f4013831f04e217ec06e8dbb0bea36cc0608103236a4f5466b963702c14f5613e827b01fa01ec6d18dab1b6e26c43048429120146d61688021047e354c6de8027063e09c42fd80dd1b7616646d980c501661b6483787270d523b3c214841e9d9f36dc07e8da319ae05d421680749aa70c7c16c96348dcb09c42d5c5ab2a310c7e6d382db1b520b846d7831f070e00a4010801b27f20b8c6de802718ba174c3728db909be3dfc28081228dcb369c16d8da905c636f42ea8db505c236bc18f83871b420ddc0108da322ee36dc06280c10206155428e8d531d9e1b9218fcda705aa36ac11f82d1236a0b846d7802101ba0b6c6d4802720fa0c7c1d551b59b4e0b846d782d1047e0ed41718dbd092e36d46d983d9093236e401091771b6e0b6c6d482e11b5e03140818377070e36846a986df21ca589cb12517785c6) (ReplayFast.packedGroup 6 0x2c0388d9f02ca040c11f426b80e2040c6cf423f847e36ac0388d9f000a3e0466b423f801636b41e0801102cb020c0409610802301c46cf80071b46077406f800519ae01747ad400b80e2367c00380df000a335c6d781e91b4605d40b29635000e037c0028cd700ba01c46cf8daf03d2002c87486f921aa08fc6d3835f053600449ab423f80e2367c6d781e9000a335c02e800701be002c3a486a304d636c411f802f006a36941108007019a03240028cd7004209c42cc94f31b6a36cc8b18dba847f01c46cf8daf03d2001466b805d000e037c0058021047e0c24851426b800a335c01b826a801736bc0388d9f000600340058da504d61a8c861829b2c1e369a135c00701be001466b8021047e0c24036400b9b46001466b800b00e2367c00380df02ea4f62061c5550a8901c6010823f2c1a05b2003cdb300e2030c0034071800a335c038963f04d6369c16a962307d236ea003c2ef00ce0a6424184891b6a001c6dc429980e209ac6d382d52c7e1082003c0071b6e12440028cd7047e435c1bc84272c5a0a621bcc07104d6369c16a800519ae58fc66f8dbd1b760bcc2cf8da91a021bfc86187270d461074004953685df001c6db807104d6369c16a800519ae58fc6cf82ef0b320de46de8dbb07d21224058437980e209ac6d382d52c7e0de2177c07104d6369c16a963f05de36f41bcc48b0b9d0bbe6cf80071b6e01c41358da7000a335c6dd859f085a1e0c42b915f016302c46dc42999b62119c262400780e209ac6d382d5000a335cb1f842b08fa588c003426b84d60bbc6d482f71b7a01c4b1f8dbb0c0a583c14c8da484d701a411f826b1b6e435c6da8db304d636dc034823f06f225d46dc437984d636dc0348dbb00e2001466b823f01ba124c6de859b05b2458c1bc8dac84d701a403882fb047e36ec06e826b1b7636cc038839d0bf636f21bcd60b03d6367a038c0711b550c2e23384c684cf10acb0f40719b7617c4185800519ae0de403496411b4e36cc2168dad04fe369410c803500e21a8c38e90c304ce031420f43798be20de46de800519ae0b8c21f8db309160fa6216800686f3001466b823f023a0bb46db80dd19ea10d424b8db31b6a458439386ad000a335c010823f00ea0c268938da2800b58741848db701fa368c032823f1b660de40028dbd0926037417b82f305f2369c6d48daf1a021be438686952c5d00166d983091b6e36ec30287151b4a45ac829873f00090de607e8dbb00ca08fc2cf859b1b4e36f417b910886131c646dd83791b3e0c246d982d508fa10a42cf84b30e66439437c91ec86f30b54b1f8dbb1b4607746d9847d0852503218fd11307910c266d185550b650ba623e8423237909ae6d586092c7e09c411082291b4a0a646d44015a1861c7401180152531066e0c2816c830310b494c411d81fe0602058cda319ae05d408e80b11b5636b40cd96311b5d066e05a80c300d205969e48da6823b08fc0b282ed231502c60588175016a030c010823f00d2369c6d98755090600646d78db500ea33b435483b7023a0ed437692cd1b420ddcb198553033505966d18cd71b5605946d3826b19ae05d48a48dba84d7368c66b855f04d61aac6da84831b6509ae11f80b1259a36846b1819a82cb1d546d68daf19da0f0c0b2419b818620d428d83e90ead059662e8678823b075c68240b185ee0be46d387551b5d00866d9819b1b420084244848308fa36e46da8db70abe1aaa010c0b106f236e42a380211b4e36cc08e8d9f063e368c0ee8420820707746d140b18042369c6d9811d1b3e0c7c17480b10d3636f42d2826b1b5e0bac1788dab1b520c246808db70dfe1c9c7a194e91b6a41446d840b181b600846d383791b7236cc08e8d9f020602c467a963f1b6e36ac38882ed05ce05946de8da90dae1694413469b8042369c08e8d9f063e040c17c82f31b5e36a40f4835f23050ba60108da706f236e40cd8da1023a367c18f81030a5236d404282e90d3636f417c8daf03d245a234dc19b1b420de46dc85291b6a146c0108da71b66169497d42e981b60de46dc811d1b3e040c0588cf52c7e36dc6d5871102ca1b44395869a804300841778da901060c7c1748dab2c7e04746cf805f05ea36bc0f490e921aa040c6d190b90eae26c413e8cd68d37066c6d08db30a3614a46958db48043066c6d08121023e009c62e80210dca36f2010c0210d36335c6c18db28d3741dc6d9402186f236e42a3811d1b3e008411f8db70922368c06e81dd01fa335c0ba83791b72066c6d08db3023a367c18f810321721aec04284271b6a36c429490508a8f008411f80df19ea03742488db686f30de46d3811d1b3e07ac6d9831f2a4636ac6d6963f04fa09d42a38cd71b4a00d403886ad0e06455439385992775151e13e8dbb085a335a1bccda30a8e36ac6d986c51b7a169408e8d9f063e36b41bc80e90d350de60f583788d8b1b3c3628da28d9f020c37d46c58a8e36ac17691b5023a367c0f5831f020642e40ba89b10d370a1466b45cf8b4a0de22a3d63f023a367c0f58db3063e1086b118379a4922834210419b86f236bc2a38dab0336008411f811d032200a400d83b527f2538a1bcc54706f236aa2a3c5cf1b7a04746cf80811b660c7c010823f05da46d42a380dd230a03fc66b8da31b6e05d423e885c8a8f173c6de811d1b3e078c0408db300be)) (q (ReplayFast.packedGroup 6 0x578a37acd5b21b21bd28b1d4dd164d36c62e48db0a2c343346a14fa3892e114a4d1c193221d224e7d18893134604ac538515f853e17722d9c5b30cd145562fe92369e633cc4375515192e604c4574496192c62582387c241049e00b2183c0ef060e1c3c10b4f31a1aa43d24b1cf3113160e844b1441f883e244409888aaa29b22d494188b6a2934524ad6812d025629ba8a4c91b110a04c445a5145872e1a04314837c87d30fa44a0513b872a4742798c397072a25ca74fc3ed094613bc2ae81c308c9397672e952d1d3d3cb67988f2d0c0a3d9a798c6090c063cc2896d083221e449e29b91d69d5b39ac79981711d5944262eb8646a207558c27a50ef94c204ac4cb50e785c20b747c34f159e6a3cdc6968f151e76214c1ea804304cd438649688ef040e220a4c7c87912fa08344c750dfa07609c417b9538a1a706f47524ab784a2165a552caa5156d433e1cb910ca177047c0db4df183b637c285cc1dd227539e62148e78a16b1934af550a7888e575a4a4c1dd1291428e041958aa12303ac03a508781f254f20cac1e5032941de24190ba87d703fc1f5486588fa21922a3c6630a8d41a60c49164819303fc064505d86d257627d9c0e12ae13e0633195609ee306f4a9f4f6f80fe55a27adc1ef214d3d0e07c95bc9d9f0194a9040d588460352761c4db298d370600d8dc09ca3581c1474e0980a6421a6f8c0e32bb9378e03e8509256936f60c38d5c8df3435437c9621245136ee02883db08d6103a185c48f061536e61c380cb019a53dc85b8113262936de0f892ce9b6b0f1433c4db3884a580a409c8131fd936c63338625269936be2ab851f093610dc2374dad85f642426d5c3ad1fbd36a62e08d869b4f0e248ba93f89b4b196c3354da38d1a368619386229b3f0494a1f4d8d8b8e40fa6c3c5e50c151b3e12286ce9b070bdc1474d7f8c9a4a726b1c3192355354e5cd903b071534ae02b95ed04c11bf6205841100a211ca37bce511ac91a767a08eb902ea35ca34bc07f00ba03849e143eb892642d2093c21900c20ad401d807f0dee0fac358869d0d2e1bf4093823c9a53531c22780dd1a47153ca704d0581120af2680c44b02ba138c0aa8055009a4d1267dc5df0bb20bcc2ff4cf58d1e4c1266bc5e50739317627988f29857020c8814bd180aa45fa119c2a904652f0678d8ea302ea352a5cdc2f504e1098e10e826295e7129c3084a6d874227aa535c4db251d282e23e84ae93634fac2c448358ace189498c85da8b570a6432094e4897b0fc42774343a32e177a116c5ad0b5608b41a1431789320be40fc81d319da075c0898a0b23fa20d4327864d097a0c5ca3789b1249a04040c5938493630be40fc89b103a512f641a8a0b05f207e40e981d7093229ac536864b0c9a193c25e850d11e611da535c83503ae0be40e9849914d629b6355911323f129ae326864f022607e417c84990a9206e41c391f908a6299628690c6906b0be40fc81d319da0ed40d39055106928462e385c5179528365cd8ba707de2f42505c53727a643fa4d8d107034e0ed24d4c6632439267e87090de933311f46c6497583ba084a4adc17519f5256630a8678924704ac097897e922f1a14af348f380aa431c20848d1803a009c0aa48bb804e00aca04928b0821217602a91ee90af256442b812d026222c242bc917025629aa1d5c1f505ea0eaa413c39507422d4a133c26708fa4e323dfc1d3009a07423bdc053009e07523aad23f2a811d0608b90688e7f0a94ae88c8b23511cb608981b28e3301348f14715809a029a388c657159d1c0e32794cf0c8d1b8e2ef82cd092e1b8a060c0c10f7e1bfc2e485c318551bfe3df8c310b021efca4446fb80560aac17986928dcb15fc14c46d78312357236ac369295d1b3e8c785948d8b0a9416645458296151235dc5f52a691a6e34683210c451a562fc91f48be31654321835a8b9f101427a45b38cae194c57945478af216ba2a2c259002110fe014801f02a51086210812d025e256a210c99f025629b220fc41f133204ac532441f825a04bc4a9441d944e287c2538a108207040c7078df7055e38221f4c9c302562a521e0ceb31cda05cc6b6439d8b72182a1ccd2932aee17621bcc5e32a710c2619891df24b90bbe1f3912885b717242c6429b854a177a14cc44b0bbd09ae016904528d108fe237917b08e908a60b7815719ed059645d88f307360e8446841638386436a081c1031f660acc7b84103856a0ac47b740c985da185c19640c581e2485a060c77b17821e045e340b180a253ca038c5ff092e177a010c09f2a19002e2229236800f11ac8674005800e369ca9180071b4e001466b800b1b560b641698dbd1b5236cc6dd903b02c616b49b58db4800f36b400582db1b520b846d782e31b7a001c06491771b6e0b546d580711b3e001466b8da302ea031406080df078200846d28035228a1aa435686ed0e6e36ec21a963124ce36e46d085551a6a467c1cc8df08043002c16a827f1b55002e0058db300e2367c002847d091612246db80b11b79002e0388d9f000a335cb1b800a80230ce41ad400b8016040c6d38011000e008404180811b52368411492e9262a21a2081c0711b3e001466b963700e2367c00380df000a335c02e8103076e059435186a90dda368c0ee89490e9202040e44165800e037c0028cd700da09ac001823e8207) (q (ReplayFast.packedGroup 6 0x1a52010c0190041435e00c90d68163006405854d18032552a08ec019023909ae00c826aa99f0064aea54c78032574a8c7c019231d3dfe00c8f7ea31300648c44b1980322c62a00c0192801530e00c94eca97b0064ab254a1803254320b3c01902cd3b0e00c8ec2a9130064a6f5481803253ca900c019240151d600c94cea8df0064a5e5459803251629fcc01927f14fee00c93faa5170064945472180321c82191c0190645493600c924ca3fb00648fe51ff803247fa12fc01904bd037600c80dc805b0064016504580324112879c49b21e55076098812d1149506e19c83690f5150369858125106d50268cb9260a80f2f1c5a892dd140536be3e883e71b5d4fce0c8829322314fae14985daa7b308ec4d853d5a5622b2a591cb210b8a2c8a9e9cd9f22194f2605182cca4e749cc33453c79596171456653c3823644125d0d41d17414eee07c84c6a6f700642b8844b0bbe0aa49bd940721654dee00c844b0ae2177c1549357099a101c1ff95d2a6bf1d940fc864d24f60a9c1d944cd803253940d6844b099a12fc8ac8695054e17729abc01929ca06bc947844b070e0d0c2ee91fd097e4d3e04a8472a69b0a949e3829a94d3102453484f4a5fb02b4999804d09e94beea8292f981ee0cb2946c36920d947ae8f5838729c9464e24c9192a3d7112c14c85dd0aee47aa0dad28f19b219040da51e58032069c9bd928d029647920dac44b053206d429852cf975251d45de52cd803242ccaaa802ca533465c323524986820ce40a95229840e23ea8cbc019232d485e09d9203803252028fac3f3169543fe00c824328b215f486150ed812e3ed21bcc29306f1404693594fb269d3e7e17d836d07911b3e00c86ce85430064648928d054242ca749c0190296534200cc01921fe0dbc87f932f0031258e171896287eb0f541fa499f8d1a188a411c68f07a11f6e3ed835a9023053c27a47fb832244ea3e5c47d08311db628d845280cf02140408e928033019c00c87cb0ed91f6e32284f48f970dac4cf476d80ce1fec1ba87cb0a0e204400c87db0ff6509c3b64821a2360d8a40ec25524b9206e80a8f9f0b3e404240bc3952a1640f23fdc067003243b41b988208ceb028c167458387ce4832069c58309d103460f0821280d3053c27a864506b1019e87f80d301a20ecc3fd80190cea01a43ed8823102e0e6ca50881b00cd19d603491f500321f6c411881d07361a1403386750cbe206eac4881aa3eb47d400c87db103616e403351f580d2197c8f0406780d2019cacf51eda756190494751e58c8a42cc8f1c2a90721475e02a941aa38f0a9494a838f0c8607e48ce9260a37b191c1c492fca36b2ed42e38c248f471e8c6cc952f205539e62ec85df05e64bf23d1c7a31cf2363a8acc4b722b146ae32593f31efd46a62ba82210b25468633b861aa33f11bc3b3518b982a14e460e5183819646ea007d517001e560a6ecc07f010a37628b0d04509e943ce1f98464a1931c7c37883f8a187191c859c4e309c200b276ec57122aa33ea74bc29b092e4982748c4c10c413a2e7b8951b00d907962bf82a30bb5078e0f281e303ba07a476e41e59d16076c0f28e969d173a447454fc58abe130a7dac2a50595339e0d784e302452f7604091a0979f07c41c295f497332e645e783f117b9258e0708cde92c3032c06c84ca8dbf25844b1897a80cb019402395988d9b400caa38f968d3353f41d643ab8afa11442f0421d8842220c09888b2832b30ec61e85b91869022e1d693f924ad01ce736807329fa022c9178eff00ce0d141ae8359067a06547e290f125ce09cc70a8fb51f2600e40e0821d00c20eac1e994588757041c0408699002e1b7c3669203026a3f6c0b79104832b0d741268359067a022c0ca8fdb03ea05b40b7863f0c8a0d74736807329fa48bc77f8107068a32e41d595751c2a3ed401c81c101ca0ac48f2419586b20cf41ae8e6d00e653f4045922f1dfe041c040834505ae07947db83ab1c2a00e40e080e5032a3ed467292e51f26035c179806102da3ffc0b781350d8e1d242458fec875701cc02783ab0149022e7368eb31e7601cca7e834506ba0d64322863f0116385402783ab049a0292045c1dd02e2041401c81c301c604d48598ce70d961acc04582ad23060eea673c1df020a04d485986c7077243347e2922904e63e4a1d5c0731e7639b407a8d6d02ee00cc07b8fc501be53f41a28ce71d6648bc77f8107037a076c09a90b30d9a0edc1dc86a91fb643cc1d58f929ac301bc8b086a299cf03d479d8e6d19ce35b2039c0730dce1a8c1ae824d06b20cf40dd94fd1cda3cec0368d6d00ca09dc14081d71f263f14a6b80ef28b21bec0e88fb521863acc0b881dd1ac208448648fdaa187060ca7d406d806603a40bb806c80e70d6419e835d044a06eca7e8e6d068a3cec8618d6d006603a40bb806d0d4a1b2409a8105020e3acc77f80671eb613f47fd92312a963fb47f38489084e01ca861d0c306ba09341ac833d29fa019413b828103ae3e4c7fe8fc529ae0b54a2c86fb1f6a0874b0c8feca30b05c479d5183820a039401c8cb9026a1b1c36590cd0d66022c1588fb519ca55d47c992291fb545fe04182d321d145de07f84ca80e747dc01b80729c0b020c03f8e04a2eb0a94a9c51738c8a135c26c945924d1454e239915308dd45ae2259236a2d319649f150d9810e) (ReplayFast.packedGroup 6 0x219ab29c05517a200a40aa425ba55e096cb25d64b06b95946254913cac9f0fc4af1c4e90c56161a869d0cf21a641d2acdc5e3282d47d61f791f4a83b0c8cacd80dca51b09549464dada94236b401652f5ac620d62971c3af11c13cae101898292473cac49188e4a237053409f918e9b5b068ca6f808a92334e8ca4094b0884336b433a421d843a108448c4e77a2364a6a5ecc4a917b1399ea0e92f512a120468b98810940f4b8c73349b3846a0b24167903b140d261e201859684174a5caf1820a9307261c10689b29253260c4948e7716ed58c63229630a42f0ce490b560b8cca1c42748c68b1d21030e23f80c2842b03c410a499981d22662afec5732c1537660408dd8a8d3135ca3446e38dc6176a8dbc2f92bf91cee08591b683cf079c39d445f87da117a694c4db1a51099e2158266a45700d491548bb803a22eab15c0ef2c5503160f080c4818707840614cdf85c6337a10ac1e10429260e4c1887f041a26ba733ce6712a959367f58ff108463ff2b25c05523f5390604d8e40ac93488c23b564382a221328d2c99d234959068078d7b084e4022b1bc64506a258dab1fc05508254bb612992ec96530fc41f78b2890bb193c42e944b23dd58f619c94fd02822132b1dc25300aa0d72b1cc6452c6f51a4b185635aaee51641ae56338672193c8f7885d04a60042b18c33b2aee173ca3a520386d251d4a5e8027240530e661985bb187120fe162883ea42f0da490b94fcac5f411c4b752ef84a64bba7eec1252551208e18c88229d1707c48ce4e6b9df23f646b28fdd1e6639ac28e8e8a8a6b06b429a562d835a589c29886452a0d589e0d685329573541c92b49d793ae2ae2583cb030b762c1a673c34119cd461e1938291051e169c17b95bc8a97152c8c35625ac46094c12194109a47348c26d936f1f05588e1ab835d029651d2b10ce9306b55046749947506b10bae1759410a6330e4c98c561f9e12093418e903b059e0a2c144836900f956262019588a5174a2c1644b9987da2e62b0ecac90b7e2b2ab0dc5e3254151be2b793de8be30954a3785f08dab095436a551b88020cecabb484d8c9a546a293c84d0a4e35f42178d8aa9b7536c6b6842d1fd957d6269852d0a6656b42a795f4ac330e4ca508826ac2f055c0025611a16606ac299516f8d1645bab07d42714a558361b4864f067241b4a7e824304a604ec3b093b889e3192c2c784f0ac170ffc2c85609a9460552b03c09b08e5580e027805303ad17c612a85f0ab134a8c2cb813f2b1157b6859852cabd739f412b802c8be316542f895e38ae615d4abb55df819a036c26455898fd6192c2c886410c76562266dc76f085a10a466d8cfe930b17dc35b492b930a080c103892aa3e716448f9859289e313c432351b983e246e2945d2410595242e2cb83ff2515226643f890b01122262aeec31d0ac514d68598534abb30c741529336abaf0bdca4555d589a6140aae9c5c3185d348e26d8d22ab7b1a3430e4231846217720aec4d502b956b632684d50c8d55de0a89576ab3304ac1018e52812b11cc29680952165562e74981d6ab13382427a558383f20372abbc141005955d609f802caae304fc00c556986064492ab2c4bb0cea52c49d180572bfd2f961b294fd06722f9412182530c9e15dc9dcc7412771558626e946aaaab044c0aa4ba1889208fa5cacba11729208e1b68822aa97080c99a50b182e242c2a9fc5772169151619c8545252a068ca0440d38ff6034c346925b2a7d550e9648a02aa7f54ec5d480d3164a1fec9408a5920ea54ec06987fb250229640979455120550fe1d0944e8ff754eca1f8bb517962d445928acd0742196c9f18681175e14dc3fd926aa87f54ec566953f14b250fc4c9930f12062c9419b851313264c4c5d4543faa7654fc5a88b25159a296419b8349024a50fc89d553fa25a034aa9ec4510bb1255e4ab926aaa77411c9418acea25b193c94e40d381a61c445668bcb164a54ec5d790838742420c29b912d23a154ee59283a10cb614149e3d3e3176944b60c887649b4b2efc6d28ac697931a3c1e74a1186ca3eda069c0d30e222f2c5668b25074244b2388c711208e2842591c36520ba3edc126831902960a4478b918c86f7570c0eb40d381a619b45e58ba9159a2c945d7865b066e0e8426886310ace19fc1bd85e327d528469e38ac681a72844591928317522ef45668baf066e196c26880d294232efc5088bc88e2319a41d78710a9bb17ec2fe80dca2c7102c20883db08e5209e8b18aad22c6209c5875163a2c60e54a6e8aceaa5f43e45925523a7ce072aa90d2c914b1546e269946a8247048c2e7802c8fb713d43ed84d909ae0964123802caa330c3418d80dca987067ca61551785a63e1aa86c01d0555542e0a794fca9e711048bb4dad9b5a4e8aa42d485081d53b60fa8502a9c70a34a718288a9d30a34144804b29c703ec8c654e1a9f60742591cb231649360e1768d82a9bf07c40e852f5a83a4bd25cbcb97175946261929188815703dc05551619752411c560401980324582621c0191885456600c9158a187006486150b3803242ca8d5c0192355382600c8e08a2e700648b9470f80321c3a045c019011534a600c8d289b6f00646db4da78032369a8c3c019230d0d0e00c83429177006445d474180321d023b0c0190ec151ae00c946a8e07006438146958032)))) (q (q (ReplayFast.packedGroup 6 0x2c660b685512ba928461ab833b0c9e1914321863f20da39e4b4793bd098a204a506c5510c7e57524d1c0490c9e141c8ca415d88a2057244bc6430b2a51d2446c4d1265116fe61c85bf0b8a30ba445cbed24f2271241fc4512ad51c2e31f864503f253b22cac4490bbd153612982430c9e43fc223c4fb25990eae1d58a28876b113c2a643ab938a596c9a98bec86cb067c1b243679ae23cfc0ba8eb686cb0ea43854287850e30d2105c88b111a225c44a943f1139012667a804880cb46fc8c6804706b901261b2928100924a041059625005600a403294f5028a52bc82e828104ee0f247c0907d03a243dca7b91cb07550196b12801f00524a04105807d231a0334065832507920ed40e98be5034e36e48cb966c80930124105864f21360954675863f0c860cec0328189008e5824200859480930124105824d06322844167818900f90126105836704ee0a040248243088e53f41ac864328ea3e041e4907d21ee472c2ed46d3a31a427c1e4444784160d9c9978243050201241e484470312198c31d83930d4235748c680cf0bc20304b2686d308e65a0caff46d3a9665a3c67d45e1ac162f1c5e18ecb1795111e10581890c9e082c1b3804904861d041a98647265e15f4b2e851886cf0d5c31f864520da0d9c14483c905ea33c436983b486cf082c1ae804701f609660c4918c841733d41058366848f588c12382592821082e591820a86cf082c1b2844706b2053c1b34447907e082c1b283390bc20514a57818f0792075c0b484fd009e07441da9475299203349188447015117861b289a306760ce4321883f04160d9403494b92d1e0a3c672969105ee178241fcb19179a20fc105836506cf0d9c4d1d32f0a3120fe58c8bcd107d0f065ca83c111ed241e50689a307de0fc425483c1120d20fe1a98339067a18fc105836506260c9412993210a32063c0b481d701ba20fc9aa94e6979b082c1b2814f00d258ec97a883f03ad2c661b2820b06ae18fca5c94af264214624d1c3ef07e22f32105ccf5041515e651185c7144d082e1b2932f041511c622491e6850f26ec60a8b3d13462c02105d28104160a1c58c836508e20d5c121968d06ca11c41ab835900a6426c28c9203046a59cc9c7960b178e2f0c6778bbc88e30d9419d968d067214649778579064a59fc12a83652d090a1e940820b16320d945f28287049a090c129847106b2190c28c89e704de5a04b4844718c9e0d4cb4e428797ca198c1b2835d06ae1914321833d067614640a392032d42429c82c828706324f5ca7f967508e10a1e14383c904de55fa2bcc36506ae0cecb4683132d0d082e58c92810a120d94b318f55028215e4105824328b25a34189832521e211c44b0906302da435caea863b26fd11c6224847084170d94b3184d320da0d5c1058643067658c406983e52d1a53cc293457996320d94b3184d32c6a15e422483e496330d949978b192c6e0c64189928109860d94b49968704aa102c293960b2a5a59eab50c17f0a055a4e58c963706264a0426183650a125a1c12a80c12d260d64b4f960b2a5a3ff2b4fce5d0a4d5a4e1b2963706262c64940968704aa130c19c9684ad0f0d5c146833b04e158d62bc90b5067a0cecb1a4b1997ca4a042618b19103a4fa62059666963358dc1b28579216a0cf419d9635003e4fa41398b18a7d30d945f2928109860d7427993e92d0d58deb1b83651ca20a3c17a83c8ac6f58dc94084c306ca2f94b498ceb08165a1ab49c64f2d26014c1a982432d3b1d04a35813b0a315a4e1b28290ac6f0d94b1b835d048628441ac833d0c8618fca7e835d09a6193c74394d11cf158deb1b836506a60a42b1bc14102a20d941ab884d04865a329cfc03704cd478647c89050a7223ea7aed39f0a3258dc1ad4e5d89e652ca72bcf6508563d72724ce5d02ee05d47244e4f9c9e5a4c21384312019393e8038d75085640126f4c5772d3533ce33191e08edf1dbc67984271bd2001472b81bf1c9d5a6e7a895610059396635b8cfa910f221494188869caf395c2138e58ad3300a420852f5829e4bd2a96cbc7173a129c5da4d13aa5a344ab4bc90111ea129c47d56958c8a135cabb835aad2735dc2118d78ad234b942ef568fac760f6cb2e568d851e2e6c1e4490d8986204a484c90d125a12944845373911e23d49b98878ad1759bc6a556899282171c49b56879026034ab42d38f01a55976a3a965c921b128c254890cad070ff4abb56818892480ab3fc4cb09261a4c901567d881610441ed8693005215f42ef82f305560554a7e567b977a264c5d48a03100a2e72b3cd60b120559de4b083eb21ae48da6c8cd910b3a167c7f94d919f1e166c7cc4d59920223fc48285e52ce135466c88d510b363562aa3c69d2a8e2f02b3ad4810bbd59ce26183eb0d2559c646988bd2b462412b37cf8f08563e4ab36c0710bb559ae17982aaa0d759a482d80710afa41aab34d1970bb5599e29380d2accb01542084d918b3a3642b2fc0e101d23792b2bd6571e75536e8fd835c8f4703a410b45278a4e1e8a9ded1bf231a05441ae538fa9b6597a409c813271e4ef46b6566389e64bd61fe92f4acc3100c261565f9ae23ff42158ff08af3190c2bc857b2cbb55dc1ac565b928a30a410289c4acb3128c5f4538fa71e108c6b350f781b643dab2bc4311e6941961ab835900a64192b2ac4a507da) (ReplayFast.packedGroup 6 0x4ee1ab86430c7e191403b835d028e2e8403b8b2900920d741ab86450c7e190c19d8bd50b261fec09d90fb03120eb4205814719b6480cb508c3908a241ca09dc189028e04ec02483ad19b62e84a4092032d4211448398bcd18712f5603b835d06ae0cec321863f0c8a051c09d864f19d62f52678d0372a592f5603b8b2906ba04ec0a383570c8a18fc321833b03122f5402490fb075a1fec5d0835d0312102c2618e4e97ab193c5d08bd519d7165ca408e7897ab130c02483ad0ff6102c7278bcd96922a925d0c64f2d0239e25a4c5c91b62593c1d78bd49653142403b488b911628a2591cc1317f63c7c4dc45bf9282561c49e41958b7e065258cc27713cd2846614832b1389225e44b88cd11e24df44a249a3840a080c5be498f8b72250244ccfbb1f9a0ac47124897a506411c4674155925e081c47840ad98762c149be8b8a80ef05540328077112e536c126815500ca032c0248077112e536c12a824301fa523c03e80ad0a1622624c6c423201124d62148425200d226644c833929fa241eaaa925691332264b3e847691331fec20588991fb63f7c2178fd491ef23dcb44425b9326221c4cd8b5082ab096c19c94fd20da094c12187a9015a0124327889702aa044c92b8de9253a23e606b8a0d1ca1221e3888b51159a0e6c5e5425b912e221c056850b049a592c12d88f8910f02b4285890706b20cf41ae824304a6095444b80ad0092193c3fd88872cfa24d2443c3590c7e19141ae83ad19ee05944c690bb041645b47268886931b15242814935a9f605b406580a524462c8a483c9070a1602b2486c5690b0e36241f88b2915a20e545aa4907912e241c12a964b0b2d241e44b965311f301243fd80ad0c9e488c40948f78b96172449a4899954a519487d48978a0a02b237bc4271e6d14c691488e28783033413840ad815a1ea41268fb70c8a18fc19c81f12a3e268c8fd964b04b6013416682cf053e0c6c02483ad0a621bdc44b83c120c6140a44bd67708ed1bde48684c3075a209c37b88f511ee5a5c47e83f3200d14c602491bb12c211dcaad91bb12c213f4a7d83ad26d65a7c2988827131a3c5477c81bf1c2107c6032807d02bb03ec16740ad83e202b408bd5e50a3102b60ae8253015a082c1ac81f120ca0954121967d0092193c0aa81170226539428c86611bd223e41d6850320b241cc8df83c19026209c37b8d5884170ce4a3a86fb112d02b610595e502ba095426180490416094c05681f1048659f411a864f0cc2263c1e09475005a0d646f484df0226528c2b388f9075a226441389071df20ef458c8e10920f2d345a491f50b1523e692b95070a05226612a84c300920eb447c480593ae16f45524699819e0cb472843c184a6095412180290afa0554a7e86990782019413b80cd1f02241a1e0c4c319ee0f04b4b888f11fa23d440288788d330124129802902aa1a64a7e857d098602b412a82432cfa2e845088898920f0aacb364899898633dc0b28909200e388c483889897433e0413b8526931f53ec8328dc109fa190c19c835328ea05b4385937f019611448df8b23104e39344c6c98d131e3d2a58cc1bf131d220ea7785770bea5422105c51903e3057412982550486012432790452cba00a42be820b11063bbc0f88065050203f4065948f16320ce449584470c8d2c6630f85f5005215f45f287fb11f323e47ef8fd708523f6a47cc9d7154a16f4b2641f18416057412982432cba411458c83391dde094c441857d048658f40f88d5308a2496c2ec8615051d220e1fe8ba083e353f402483390486094cb1e8d5304aa07c234ed6571a5907c6014892b28464284a8388830afa13cc1f28813172a07c49b988fb0a7223e20f8d5071d6a2f045e681f10722175434e8ceb0b4a3aba675d28317852f361c586f70baa19ec34e4b9597962efc5e292df159d2c66105850702ba090c129965d0afa00a4822825500922e543fd81b719b65a3c2268449015a2f341ac8b230c7e508c58c4bcd8486012412a85070ff6094c822864f06a637a45e680cd0652394266dd4d30bb130e62be83e51c9e11342624be5a902534c1cc4bcd8afa13cc1f28813089a11242624b95805220fa105c04902ba090c129965d005209541058339179a01940658b94979b01240ae824304aa094c10583392c7a59746a98029051e28345cac54d1255283606b80cb065924ae0d99256910753ec899838c84175974014823512560d64a34863f015a2e54441820b19ee019406580cf1419220e2be84512be9082e0b283ad036e082c726887710f2220c43f89091b192e56b2e9469015a130c014816d29f6483c06593bd075a141c3fd8b23290239ac59183e7154a1b7c66d858c96470eb43b786df1c9d24aeb2e857d208a193c1a98de90c8e198406084ff12560d9c508c065019a033c15585ff0bb524ae1d681651e9a28248708ecb125623b20aec3570c7e057450890890a3128460ae964b06ba47ec023804920da0d5c19d86430c7e191408a8a11019a032c06782ab02da53c468084c3009241b41d68b2302ca176c2f18e4f2ce12c8e024906d075a204c41386f694232c8c5ca80db14212e5606e950505212c8e06b8a11865a0a420aec35706ba0574a8d859682bb0d5c1ae906d067655dc0ae86430c7e1914024864f1cf2113422483570c7e41b41ae81150a0e1fec58c80cb1421)) (q (ReplayFast.packedGroup 6 0x526216dc4110c761bea12ad14308e907c63508d5d08ed01a6096816480cb193c034929d00c9051e859852e80ef16fc4668945073623c2032c35900ee0b6c83683390f76012403482550f525894a8581f10a16178406081470d260bac032948f1fbd0bae836825508160ce41218d53051e0bac1ab43c19a5a1bdc79a435985b60ce41c9838b054e01dca7e906d2c4a07c43dd804900d209543d4950b0a16178406081470d26102c1ab8d5d2c990d5e3d480491ca20cb407f852685b701a4285807707820d5c1ac8049029e095411a83ad03e203043fd82db1fbd27f649e85e512890f0603b9625003e18fc03489fd169252bc03b81f12c4a007c19d83c096930d4c1268b31867a075c10581d10152032c0dc43c18ea6538c1e08064828f07c40248146910f221ca0341f180ee193c0f8833920da53f4b128253027a55820f8c64f03e20d5c29ac24304a637a20f8c0690a1a01dcb12807700d214d440e81f08a6b007c327820b0892488ca5841f1803e191433185050a16193c911867927d214d42b086c103e22f848c1850293fb15242868d22931b069c27084510a6501a603483390c9e01dcb12857d2a161eec0a485188d33036c89c414989ba3ea20a3c6d500ca1a62034c0772c4a01a40a48077028e1ea49b4961e828f007c014802b0d262e94b3484510556033406b80a9028d01a60a4869300d12016552890d13ae0fc4402933e91f32a9499f89d68be316742cd8f9a80d305242be80690bb1051e0dc81d280d3130c0a4857d0be23eb403b83db00d2114447c8147049a41740f841478986415c02483ad29ae051c49a89fd024a075a49ac98d126a4014217900c931b403c4c6901291f3415c0348029005601242938753049a23e44fe81b9024a07424fecb97166117c61ed905707c201dc03484c327d214640c487bb20ba18fc4fe414980ee05242f88b492c765894015802907be26bc126891907d619d25a4d5252c4a15f437dc6fb0b2917c603b8149089258921f2cb3b16fe0e5457d41498be253540a4807707ca141c20546d5819a033c2ff43e58c9e0f941ab835904a604f48cb8b492c4917c603b85f10daa1eec0a48bd507c92f86a6b81d687cb190c32283e52c492f56284840a974b15f466d484d85da0cb22f8c0772c4a17c412694b90a3117c62f8801f005200ac03b851900d20f7c5f245f18be2213234ccd830d3217fa426c0770a32053c8b9835929c218fc2818499105a17fc06695d68be3012400f802900ee146426185f1297221343fd8ba193ce2ca613b938e82930524287804900ee0524a5782350f7618fc0a2905d0daa58941ed806907c2007c1d687fb05b627f47278b19a56e075a4fed4d70306073c333c6ab0a050b6e55290fb121a0fc416d453596324fa20a4c14900ee58942ea8f09098609340f8804907b64abc03484370bc60a4429382fb08a214d43138667173e2eac98d8bbe8ccf189c32d8ac526722b0a29ac8270cfe0eec5a941498c9e174403b962502920f6c034851907b62d220a4c14900ee58941ed8069022e1aacb12804908a20744883907306a628340328290829318fc03b962507c2007c014850329f605b4065946c82772f145e585bb177d01de03b850d13fa04ec03b921700924bb45d0863b26fe0f9c33086510c9e53f4015874100520ce4a3584fb029214b44954149809204ec03b9217005627f4a7e8125251a052497685351652199c2778b2d174a36545d14b2989de2ca25e6c67f0cfa4f6ca528539205a2be2594cbf516522fbc29c8c0893fb27f403b92ed2d012e86a7e802b0e820ce4327857d0c8d2cb62e185c917f127f603b850d165a579409d807729fa062409d8077242e00ac19c8b2d2c1a354c946814929fa41b411a941b25da193c147832913f92e5e2be84eb09de447426783e508a22e5a4fec57d05f6102c092802926fe114422684c512b2149c5d09669052613ac15b84d113f92e86205881322c12cb603b850f16592d26330947e96632e945d38bab16961ddc5604b2d898604ec03b8b2d029253f49468049081617840c485268bc3221c2f04b2d80ee583409d4b2996d24e9460449ed9af6404c215900e827701dc287813a934f030480a413b80ee143409d807713da269c97696812b1a587a25ecaa5097a24321aec35d17422ff24f6c13b049a269c18e91dc934f01244bdc691260925be9888b02921b2cc4a55839707362a7a09dc0770a1a04ea3a9c2910ea60a320a3c827154a275c402890c827704ec28780768277051c09d8253048601dc4bd813b04a6090c03b8b4912de0124594813b04aa45b42058147110643ec3fd8253048608d41d6807719b6480c0148451036e0a1c1ae88071c3a3c044df497bad022d2466d496f828e220ca6646ff92f62cb404489ec828f01dc0248b29027609543fd896f179a130c205804921f60eb403b89a70276095402490fb1652094c1d680770c8a0cf40a382871c9e480c1ae82771f021bfc804496f827601dc4b78bcd84a6090cb4089af169315f4a5e49af8bbe59ac2ec496f9652012409d823504aa2f343fd840b098601241d6807712de269e1ac81891c9d25be09d825522da2ca40248253075a01dc322833d06a6051c85d8b491c9a269c4d7896f289e26f25e6c7fb154a1724aaf94930ccd2e861f683f117c10d761f783f117a5051eab584512405) (q (ReplayFast.packedGroup 6 0x193c94e815083530a0c6708dbd00210546011804900ca0da419c805906d605441aa824304a609fc30f81b70a32006482290510bb217741cc857d232e0a9c09181a922b106de1298ce728b2465ca9e415180ca0dac0248023024e0da419c864f00222f9499d81512cd2465c81d82a90bb20a2cabb844d06521a4c9ae8451098a1944b4f8b95299a2ebc5da8acd16a20e6c9f1414b960230d49be8b84827b23c44d18988824f01941b583690046193c94e8bd50a31008e40e802281cb4cd458240778672069c55c91e480d32e2c4df954b16090166a7d86708047008c032836b00b20da4024806900fa0a14141827d03ae01f41678351029e052c6de85bf231a458ca4786d500ee201449a4077829604f48cb814f22c60b3c2df81bb0182193c1198e930d2624d43a086470ca201dc7148f7d1eae436c7e740778cd60d72034c97b004601941b58059018201241b4864f00d2178403b812704860934129834f01ca36b48d1865109fe336a093c5e10182193c0089223075a27b40b294e117f103961d683e7018223e44f690eb03ad01de011881100d20124032836b00b21784072824304a6049c6d68076824f15f4293837b26fd03962f0801100ef0eb44028b9880d3008c032836b00b201241aa814f029604f403b80692cca22ec20583df08921a4c2ef8cfb0daa40ec249828b1232213203bc7fb0b7e15142b182a5232e0bb4038406992f6193c691402380ca0dac02c80c112f60da4024834504161784034807d050a0a0c13e8011075a01dc1f3804b11f246348078f7b1c4a3f347ce86d50432049c01189a680ef0eb416d8f7b1ce638947e68f9d2012010415a80e504320b5411e86f30d661c342d18d0c80d30124032836b00b2082c2f080c112f6193c034824d00220eb4553922313d901a6024806506d6016410585e100d225ec1b4807704a60a1c03b834f07ce1784060864f067606dc6dd80a50cf2032c067856124ae33eca7d8e4486770eb447c89ec836f14148b1407787ce17840608011075a23e46bd8e7313da3d0c7128f4d038605dc44088851b2a21fa034c20b00ca0da40248069049a00441d687db1ab901a6034820b00ca01644bd83690092149c8be917b2b8612d41298cfb002219041d684f51ab901a602c806506d601242f0820b00ca0dac02c897b06d20124060864f0a4e01a419c96492ade495ca7d8bf9299a01da034c3ad173201a436f84f525521dbc26c81b685b71414034420b80ca0dac02c897b06d201241a8820b008e463406585e104b6030428289070979082e032835106aa0dac02c897b06d20124105827920760b6c02695cd0bc202948bd86d50a4e36ec2ee42dba076030432782cb0206178412d903b2c925a7c675838b13aa2e62105c06506a20d541b5805901820da4024828b04164f5c160830d234a59b43fd857d0afe55dcb2984bc841701941b5805912f60da4024864f0bc2082c12dc4f32ca5082eb2492232d3d0166032805904fa33ca064ce731d7e05c47a640598192096c105897b00b220dc282840a819325ec28280590816082c12d85771aea1bec064944b0821082e02c825b00ca193c1aa8351029e052c45d8de881930cec32189af08962cc202cc05912f601941b580490c9e0b6c69187fa80b3096c032836b0092193c2df80c90a4e01641218253069e37a202cc35b00b218fc383405986b601641058b1880b3016404f93ba8193019412d871106a20d542bb80490c9e198c32384dd019209b474940c985160324a4a471180ca01241b585270b7f582c4434535970a2c041cd8c3484b725ec282825a867b009cab542db867215dc126856324c20a9418d899d29b9096e12d828792f6193c911425b8aee2344024806506d60da4388825b0a6a01a41d682db0c8a18fc19d833d069e0a1c5cc85bf28ea20fc4f68d010b8e344a2dfc01f00a21bf416682cf04f25912143c25b00d20eb45cc840b135e112c95a90bb050e344c2e38e4d0b7d0b6e46892770c9e01941b5836900921c4412d85350a4e2344a2582da91a30124032836b06d21c444bd864f04b6594c69145358a6a01941b480492ca623dc19c897b0c9e15dc468866327723d44323804d09b624acb24956e91ef01941b4965300920dac388852704b521764dd899b17091c464bd8505009201941b583690e22354c6bb83ad00d23564205897b0c9e4aac42e90bb11ee39cc78292231b0606f47a648f791ee172c2e48b229b0727b42e585c913712176331885c9aef35646bac6632c6535666a9804900ca0dac38883690a6a01a46ac4d5d80d22e626acc3ad173114d632783390a6a00426a9c06506a254fc327806506d60da4388965312f6348e91185269a27270c4a08c051e3e3062680c93717fa305478f89ba99eb250496e88f084b7096cb3c4ceba91e1a642634cdb8cd62fe403b4c39a99a43ea0aac15511092fe67248d131a052cc6598805103ad25ee024806506d625ea5f2c06506d60da428c4bd5867254fa5d2ce7d0ea52e665cc9640972f46fc1408b9697332e646ba842d20092e6621984251aed2cb61ae8b2d0b862e625cbc4c10c452d260259053268246323ddd50506591ea69ae802c85b747bc16d840a897b0eb409284bd126a1b5cb2046f7a9f613f43b245bfac9e2682034c6df121a01a425e4359954a0fc448643578aee4554b4842eb8606) (ReplayFast.packedGroup 6 0x2046225829b269a19040da4805854a496474b92bd240117f615295350bfa46923fdd1d31391195e21b82930bbd01ee00886570ff601ec92e962f25062c0c198930d0a1224e23fdd25d00f628d232bd25d00f658bc51a9047235e2b8225ad2592116158a055c293294d01ee92e807b100a02ac00886572622259c8d78fd315a204ac28488be815701ec92e8805096901ee3fd807b0b92004492e8665157e293c96488912bba034a03dc0ab0ff64c4403d80110cae4d2c5698aaf12ce276c10395dd153a3a9456d47fb8ce212d61d7927307de2172055c0ab0969195e9888a2c896b204428288170cd2195c25a40ab815619c62e4953a8157004443f95dd01560ebc3388a62815757743458011075e521c2fa80ab0ff64c4451d487f8d1621fc18e9317290d21fe4419486903b0e4c9f147db8ad221fa03dc0110fb6497440e888725062a344de8b0306624c3449c807b1866172c5df4887903a0ebc92e896e91034ffc78347fba62227943fd897290ff08ec2c4485da6222b3a40ec66d0b8a16ec941883f103a1f6c92e807b2aa22c1c49f930f138120fe0088a972aa22a4a40ed047161501ee1b683270d1a01eca6048178022382a3edc0110a0a1f6c92e866d102e20fc40e8bfb13723b8457f483f951220762e5960a902f19b43ed8811a4ba20162e4960a8ff708ec0448df680f701ec19282908fb74a842fa94cc8277199409d85c92ba5052632481488df3006cb0846cf803a1b3a1afc35f0df116562be8594824751a4091422d802208b23d4c01123891dbe1c3935e8ea303c450741b5a6ae47ac0da473b81b63b7220fc1bb083d1be617086f88e2303dca67470d8ac61b1478b809d0de6480474b8643232e068c94a423d854a573c1bd823d0036007c954870d0c86469c94a470d85363a5c22946fb8c9a4152379c2a5269a0e3ca938497298519c69a58a128c430fcc1f78baa8bc3257c0448a628b7f5204af645a3a656466c2bac5e32a6515ce2b885df130a54e22b0c641223613d22a6c14d03ad1516b4d86450a0514d60c48be089bb0aa4a4444bd8726476225ac3af22a23f4a255c2a50dc50f963a89206860f0b5c1dc830687573f5c7ed842b1ac90deeae780510d890dae3318f7e843308642554369830a140a1aec6430ae615d4b10435b852610dc8f34351983a26ec1038b84815702ac8be8620869f03fc262434397ea0fcc5ed433d8b8e593a11fc7a9047d0cee17d91b086532d2414542ed894a2f6216dc9fd12810aee1ae92ce850f2c5c61a426b89a6440a129c0c10b11093672390348487237c1ca88cc847b573c02686c484172424b4b41ff8d2a176a0f8c02d08a20d0a0d4d1972a7a00b20a5c5690b51049e24c8cfa81931794a0b4069867a26ba032c3d5273d004640e8010804756744664011802244b4011401180ca0dac024801100d202b687d8aa50cda17243fd4069804601a4784829300ca0dac0248011015a032459c8af9207a2df2064c0ad004601a47848293009200440649283167640f457d40c996fe2c54ac28ab4815b01941b58011015a008c0348f09052601241b480c9024e2d1c81e8b0c824f052c84081a91199032655d8b932b0a2c6a056c06500920da40569283208e420446740ada5060322034c06506d60124008836900d202b409381b787ca57dc4e54127a1f6059494180c9024e0e5456d94190ff5049e87d9283208e2aaa064d047157902b6032836b04160124008802306d2220c0568c2916722be45be8c1d1846287c2b4865b0cfe54ac40b80c8815b049c056814b28b606a619b865b077a19fc1dd820d041e07fc42482d90f121e1406383630e7647420a5d08111bd049e55d8b931636196c9f18b730d0214dc4ab4077889653e4694406980ca008c008804900d20dac10590fb11060da43fd8077024e16f45a0893d171630ecaf98c22824f24dc61a8b85183a57cc59e407780920044032836b0ff60eb41b48be5029e2044a348f5d04860a0c4f690eb2b1501a6032836b00920044011836900ee01a2064c59d0b1102b655d88cd21022be2034c7fb1106533487d81b703523624034407780ee004402483ad00ca0da41b587fb041643ec093844b0296146437b81f124de14dc05688970b7a032209ec9a3027a08344da414b8296136cae5412780920044032836b0ff6082c826836900ee0eb487d80690b7a049c5f24069927a01a461d420b80ee5332093c4d303e213d41f39129024d07c627981f11731049eb1c835a80ef008c44180118022008c093961e80230044024806506d20ce4011836b0c9e01dc94e820b24d2053c40881d10486094c6d683df23460f6c0d1826b0ca217642f1866b179a25145c98bcb185250645f641519cfe340a008c81d049a008c1058d7f02a2012419c85f9234a174c2ea82a90526178c032836900b20dac327823d002208d41aa8253208a191c328828719ce1532143cbcd1115004619c864f00225a5409286470756194433e853724de2f3211ec04900ca0dac01181510bf20ce48d2820b06d235fc2ea82a9024e40ec14980590c9e496c4ac8613047a11bc2399153046a0d54141825307fa021ca4794c7209a0aec512889b140616f45fc424d824e533211ec28b0d4211ca105c0230c9e4a745f241a9835224da0dbcbdb132e0cac5ad4151903a05420d4c53510b9054603280230352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa049758d8d0d1a09cc9fd954904fe1cb467b818f271e00244b18d03141235d42aa94ba8357153c30a861f0ba2164c2fa81ab0442437a0d5c54f0c2a187c2e885930b22015c1f181ab036e13543b285e104961c0c12f95770a0218f22f0c54f0c2a188c342861f0ba216440db802507c617542fa81ab0b26015ca0085e3133e152c74a87650a6e135411a92fd18721a0c36f8a11272e19a42f08dfb1c46387c214859f178917862f090f90dfd1b7e5c6898b172627e45a985c31c4906de1f1854f0c2a187c2e891f28357153c30a861f0ba216443118685004a06ac74a93328357152c2a786150c461a14012899f0c3e0f8c2fa85d10b26164495985d500ae5004355850909e648bc11a83e7086e0b2c0d58283002220fc41389d513ae1b7c0b281b71c3239bc2e1812b29522a6241fcead113223d20d5c593020206ac0ff4615a4ba18542a586ab07c620fc8d995ea913b395c69c483fa4ba4b9c32589592a7118562b885930ae218522f0c5e113a5194653689e28c2b194430a925b256519461f18571241a176c02b93fb25cd152e2a7868b0c46186c24b85d10b22164c35b80570a9614a478e454b8a9614bc12290b28a9f123c2b8920d24ba153c35b83db0ca21a2c26095f12b6a1d9486b81ab835657aa3a5d2e70c39194692e82450c9615c4906925d091e1adcaf884d50a9e1d945278661004a198c3288191098a03fc07e80f91aa608d41f3849b086e1804a688509022604640d780111d2a39441ba92e52542178c44e8bf90e9623d445a90f9107e233c84e8a90907f4a0c2e1883e916b22d494185c3168523d64a890f913d225dc9388b1c8e97004433583e7116a233c1d08ad913c61d2c57c48cf97da28a443389c4916b2cac4bc89eb278a28fa44ec8f51132227446792831199227644e908f11b60e8449f489d928a0e8446f4899913a22646d688b521f2237a6d6c5c3250624fa527c647044e047ca68454f8ae2153c527868b2b6a4932527c48f241a1adc1ed85291aa6483492e80570ae2192c74a867927f6184c97285da92a325445279271138d23d647a887910ce223a2a7c48f241a153c35b4da980c6021424190e89b2b075c0e981132709260e4c182051e562dea4b1cf8b1aca3f5c70889631fc1363677780252c0635ea6c1c77b1af7088c00882609aef4a54321829a815718b4055883499bf069c33c863907211d2e4b883e727c22b323a3c4d3080210248d547458ae245d41528ed50b2a50049fc82f9110d173611d80111471106e167920b22ed0c2e22e906105d10056a5192d504be0d4c0a44009a4ba48342c08f4125263cdc2458f3f191e002469682771e360a0479491e90e9642342148f3b01fa123c233830b253a1312004c59b085a00242e686050c063ca479d8273295a3c6cb2f8cde8013166c24587450e8e1c74356841b0012005478d827704e634b4a9b8f2897c711ec22b915696af00cc9214a0b8846282a1c2c38525951226866871d09124dd46874ad597c62b541cd8b569aeb24c4462839b11d135be5df8621173d357600d96989ab34d742294d53819a4812691ce5b1a6e05cc74e4d1396a2264c481959914b1343624985fe9a0735bc79e8f9520023fbc0748cde9a0356bc44d489d91364a0c44e4cf39f1e12247ca4cf1843a224c2f2885699d73cb47b28f690c0e3cba673c4950aa133862498cfa99b70f9c66cc2350b2d2b4e26d8ad297cb15c4b364be1889655aa569c64b0ae22b4a5ecc4d11b5d2f562548da8979b15c49d54bad8a72155a5ccc26113924eba5cacbbf0a722eb25aad48108e52d26a82906a82830504b214b3b8d2a186a598c4370bbd2c8e6008131137d2c6650b81311295026e04d810084ab09542614b178afa068c8cb870f013a1b1258ac94b0256226a585c1932219099e1ec8266960f10fca344b03829a475c27a4afba2025222445c88b10b92b6e502823b14b52b4e2258e7895a32fb41f98c08909b1b544264abd99e23094b2c8bc695734a3c2258126956b2f0c1f78be6955f178c91b4aabab4a0cb2553d5bf07e92a9615189ca953b0fc41f78b54934f06944d34a3b8bf24692509c68b0aca144c94e89b912de284c31c863512e6026451d4a8987fa11242374a638afe176a09dd283027510462089665288928eea838694946b027c7724985814620dc4c281d2945b0a8c9e44a1388e611dc0eb84492cc9283e0d18390824f049c2ec49fd889200b24abc1a32cd124d64ab8641126927b64b789b912e5276ea928449048d272e9b792cc93834d442c449bd81b611144d182309373068c4d3c13903a1268e222849308dd266e0a69444930b044ca87497b81e2448a379c6f31f6925ce34985db055200b24b7c1432889259eb01826092bf15fc2be80212942412c2bf857d0c860e2c01085d708e9255e2259490926b112c9d58cd9034e58b48c943d186da0f42495d3d320e924668e99563016121fe43f94a092130a94a4b4907810e071a47cc1931e3123de80785a51f39234611d82b68ce34b244f7466d8ce219b245fc2a50ac61b142ca80a127f2500434c8710912f0cbc11a84b491230a942ca952724b20e3c4ac8da69117112c26d935523224a3c0f9888b08e6026c06e869522bd222e309915f22b1221e15291a490ff0aa4a00485d889619e431b86350a5a14cc9d581f30bf21a5440bd1592c0d) (ReplayFast.packedGroup 6 0xd2c58282631b3e443a131cb05066e098c14a434b89ca2c1419b8295164630ec131c34b04c656121e2c3ef17850e7e591839e80d315c422584db26f601a21cfd30b16090dc6282878686bf192c82a43258a723c942ba867c862f4b245824295944a00445488b05052a0044548830916090c4e2f193eb2b090a569648c2c84c70a4c11bc23506320b22118c0111521084632e8659161907de4b8813115cd078e11a944883833e9452d41b78a5255720cbc1c10072041c040806309160b6406386bd0dc21ac40cb808d0a36115422941818d6a121404280e31a92031c1088237052a505415b413981b2131494e956e82170624076c4f32a1d02d652488b1041a2a0203ac01d2b01019e44e8067085a10a469b40679eb210d46994043864e0c4c033827b008612644d4882c80870044193831906da01d4033827b27ba0a040c185350216242c0219291079a1a240608ffd2b3e06dc7bc4043864e0a0418c804327ba03b413d80b50a6a042c485818903060f1409c83870a1e030433c8ccd18fa33446438ca1194a32a466a83d90b4a041401f82628273036419283131d8606e2085c3130632010c05a81a3046103b68c481f3016b06240e8406786da0c9c033938f00eb12448ff929122ed019e1b68325064e019c8ff929120c5019e033804306da0c9418983271e763ce42558f3f0c063d0405a8f3680cf019c1b680ed1ad203b403a808506da0c9c13d82810956042c416859902723f5c7f68f8f1eea077c23d80f1215504e63b9831682170db47f68ff10c063fca076c07500ce010c1b6832506260c9c1ec80b501da042c13d82811b223de47cb90e32005042e6b9859b1ae103b61938313064a0db40218075016a019c0b781bb076e55cc39187250dda42bc08590ad03ba03b427e8d0a81db12ac07681831d71042e6b68fff04f60a047c993631eed03b630186de816b20b42cc95730e3e1cac416849909060f64a6e91f9087607cc22a81d30f7e4baa03ac06700860db40b781bb064a0c9c1db80751d6235ac7fa81dd04f603c410884ab1fee3e44375860306be3fe48fe8fd880eb019c021836d030635aa033c4fd021601ac021836d06320c940c7814300ce02d407480e101da3d7c6f780a92312115424c8f591ece0f6467e81811ec9019e1b6806b031e010c0b781bb064a01d435186a50e3a1ac4033813903c607348fe81f71e720dc496c8f3a86e337ac1ec81811be5078e0e9813902de01d435190cd0216010c8c4847903c63b8c87a8e9a83c70c641b6806b031e050c19280a902de01d435187291e6e11546a2413982de01d435486ed06da06ec1db82111292076c747816f00ea1aa437681bb076e252403386a50d621a8c38e836d00d6063c0218325039a47f475881391b9237141ec81811b8d04e6018808d08b23aca033c16f00ea1aa437686a50d621a8c38e836d00d6063c085804303760c9418983b701ba126403381e3039a04e44a481df1b863aec96c8ebc827307dc09c81e91d363a7496c8dbe82733d1c7a283d903023d32033c36d0626042c19280dd093211e40b780750d521bb435286b10d461ca4035818f008606ec1db821100ce07340fb81391e8e3d147a48de707b2116421d41f79ec237d401892d71ecd04e602e82e50d2e491c6f6406782de01d435486ed03760edc108836d0626042c19280dd093211e435687370d4e01ac0c7814300ba010c18c81d3015211540fb813900ce3a745008ea083ef3d247a78f4d0c0612ba085c04306da05bc0dd83b701b207640fc81f303ee042c03a86a90dda084479983b700ea1aa437682110d461c74353805d06260c9c09c8e9b00ce3a7474c8a012ae6591c7504139876e01d435486ed04221a8c36d90cd0d4e3cdc79c8edb1b5243141cf92d2821703a40768f3a80870db424a9189008601ac0f981f9079a074409c9291064e074c95d8319064a001c3df80a90cee1b7408583fb0a4e0dc21fdcce50bae17544f64371892a46240f981f9071e0c641b887bf064a074c00381d102721b74069410b80d60044085828c808712548c481f303a2062402141b793c20fec25481b7158d0fee584866d15fd010e1db8327063206ec1b68437092a46240ec81f903e607dc94887bf064a074c05480072576010c0b783fb0dd2342c37f8d151a3a3464856835f0dd51bfe79890ad1a5e357c69346e99aaa35e46888d5f1a410fee1b68495231207dc1db8327063206ec21b81d903f207cc94883cd0f7e0c940e980a9000e4aec0e88139008619dc0b78d6d03761ba436e83fa8dd334fc69d8d071a2e25ec69246dda31e16421fdc01102175364130404388aa14dc0b7827304f634b46b68d3d1a36359c6858d71102603c4021810b0b0a084437586e90e361b741fd9219032d1b7e0c18eb683cf14740f3463d9b1a164a30fc1270a5908fe01691a3047d1856a2889448bc326cc67744ab89562f1cb05925d0022178452b4407880e165a2f0c23527a911c62b88ed5054a498414d847128024fe489588050bf912ae2f0850f12010dee2b88c8b054a165c255829906f51786565801114ae509c2838ba68ba34b845e1454b846a4972280c64924f50afe96e8863056d097e342861c8497196c1b041b7945608ec4ec41ab854a4d82004c54f0a960f8c0d5955d08a6483492e80cf01b2125c02b85731676187c81292e7057e)) (q (ReplayFast.packedGroup 6 0x1cac35881b680cb0f147c684c91f26352c0328f8e878b13247c983c508fa3e3a259cd4b0c5e451a1e2c4c91f260f1427e8ea30966352c1638f1a896712cc7c780c30c7e18bc26480df019e032c06680fb1f123c6c0ee800f05b20b4c7cc8f87045e0e0c155927f0d364872259c0c307f612cc78d43c59e363e2c061862f01be077c1e28d4b01f63e2416b84fd1f1e3a8c00784b382e2397c257c011022a042a1e2c4c91f260b1e1e28f8e836f03d46fc8f1b0c32397c06f80cb011a13640dd81bf0a36031e3968ee8818713247c980df1f1e12cc6fc85eb01f63e240618f8d08ba3e5c30480c71415065e8728864824712b4063d05f10c9030e2f58f1b01f63e242598df900fe13247c98f8f08fa018c06180df019e012c091845508b23e441ed957b036e103428d8ee909e6076c72f8f71032e1b847cc80c70baa545a091c5eb01f63e242598df909923e4c7c7847d0c5e037c0918f6b1ab61ae439b82c7095d048e2f580c30c5e033c0658ca3009613ec27e84f729b2468c76786470b1e47bc2078bd10a0a048c2838551035e034a2f5cf8f01863c6c6a584c9078a3e4a2f3cee92afa3e4226cc0df01961864046907709b112ce2648f9301863e3c07a8d4b1e360f1627e89991d45030e06184c91f263e542aa8f1a81873e547c7869f1bf23c6c03f806309923e4c23f862f01be0784061875121d20c2c6a580fb1f120b1e3048f968187030c2648f9308fe18bc1638d4b01f63e241698f8709661ccc87285d52a823e42163c1e109923e4c23f862f01be033c18587330e7a12b422a845908ba3e447c682c70d6d0c2e035862f01961a9c7d9826982de0f12061c4c91f2611fc31780df01863e441ec845904d1030e7cc8f1b00c618bc2648f930db60c2c69a87330e5e1b7439c85ef01850c2e78d81e109923e4c23f862f01be033c2f385eb06163e3436e87330e7a12b42a184550a361ada36ec62f21ca585236dcf1b1f3201fc2648f930c5e1d443018f968d3f03dc07a828e896718bc2648f9309663e5a26cce5f09b23e42344c1c3217e350a317c4c91f263e3c2bac4291f2d14d62168f9689b306ec0df8ee902261a7a264c0ff27290fee27e8bc0870f0e1c7c343c59e36352c5e081772376397a1aec35d0b250e9e63e8678873f3bbc0124371a7e6075219dc1a7054a0dc2120c24113950a5616782c9013a2a92131d5fd2bd6242a129c98321c108de7668a948463081c1df833b1f8103960088a9101ca08c41cf40e5846e0a540728403156d08de0728295046e0e9c5a083c5117d03961298c23046e2e2c11889bf040e039461d4253852a098c11883a7168208f415283c504a615c4066950525150f1611a8295185a0044548945f09ae0d2e26c870e862f389c66d8ec084630e9c5a0834b046e2e2c1188c37144a0c0c18b8c2d00222a44a4688d107760a4c1c9939086e3471c648434b86e20f141a58be7046230dc61183a716820fec14d8b171aed0fee21b874c878b0c5c55a8c2c862f08c41a582370d2249f2118c231078a28941fd8d8d24ba0c5c61643fb878a289461d834b18460fec60b8539004a30b411d84c90bc617741a384370c5d132611d90410cf90fee1a283a7168208dc0d384c9144a471c1fd44c9874e2d040d38317185a497411a84b9977607421e2c3a71682577411a92b116090dc6118940d16090d2e1188371046e0d2c5c54371868a12e45f384c9185a0dc461b8263291a0d1c31683c50b150dc611b8b8b0972132461683bb05f64b7451283a7168230ec1b882a50ac620d4a3c44c9846e2e2c1d38b412a2a30dc96e8c8b144912e611b8b8b097230dc96e8a2507760bec41b93ef0ce912e61a283a71682098c345927d0cf2496c25d8c2d1802284ca4695a906990e9e1d38c3a891743e411a83bb245a476223cd0cb106d0e9e118823717160e5c49583a687f72a4411b8c3b171649ac9368191219e2d02131c2371716098c1a5cc3b07362c12131c68b2bce35fc600834b08f20fec6bf831d0916098c78e448ba1da47f223ccb4108f244b44958a9088f335fc60089bf0462402c5a043fb8d160fec92d8c0087f70fec1a5c9bf00220d2c54843fb804a2f0c94e864d063a3314ab2840b165a33021d3c9bf046e434c5c54263893612ec6008bc317ce0fb423280871f6908de14a8263168208dc19083fb09163b1c1d38c231d2212e490043a7846e098c5a083fb074e0ea414a848b1d8e45645f38bc308f226fc74f93cd1801122e1fd8b051876196c98c447b86421a6ca948493240203e47da447984c62d041fd8295046e1a6ca94849308a7242490043fb852a08dc190868d079d0a7614e82ca846f098c5a08295046e0fec92c82a52a4e4d342ca838f092e416c6d343fb852a098c5a08237079a0a94a93934d092e1b5482d928a879b30dc11b8295079a0c3c5e48c2304c62d0414e933717ce129c1c781a7182e036c06684c90716190c32280d700220f2461d85510a720b2c0e68e5909ea3a0c1b695a718010f3611b826316820a5492c82a50c8659b211bc26316820a541d38237185a094e1528be4846f098c5a083a7052a0a9411b966d0ace160412941f1835e07c2131cb0504c6305c0088a91079a24f461d943f18461beca138c00879b30ec1318c17052a2c14a1f882318450d2e7708b0484c7098c6008c3b21062c12131c2311876) (q (ReplayFast.packedGroup 6 0x73477481db002a154c03281bb1f2603c410986eb0d4e59bc8a340d1802a06ec2a980fb1f1a05146a58f1b03123e4cb45803781c201947d980370d523e5437680d0831300540b0cca32445051607d8f8d00020e1207dc0fb01c63c6a07dc0150002051475190690376154c0328d4b1e3603ec4ba4145802a06ec2a98065000213f47ca90691a963c6c0f0810f842603ee0c486ea81bf3ecc070921080271c7486684190026058201bc0f100ca00c47d986a50d521ac4376808d25b237c422a85e6802b3c6c00090691a9600547c68fc700ca00dc07d8049021e143c06f410f8a6221e207dc03701be03ec2878156806f00048348d4b01be00547c680650376043c7c980371a8e37e201bc3070376000402681cd1dd23bbc04081db0956096407880651a96017401b923521fa1a8c35483b70dda084c250874905a20bfc7c487a70519043e06f80010dae352c07481b71dd2043c0a286a30e523bbc83184c325763e547c88f8f08aa52da0a2c0151f1a1b5c6a580650289043e00a8f8d0dae352c01b81bb00ca043a0dbc0151f1a1b5c6a58037037601940e6810f9bf2043c04686b303131a9c0a2d13f1f2d043e000845508b6508c6a990d71f21037e00a8f8d01f601946518519031205fc78d8d4b1d4603a401b81b70c020c2c037835d0d461ab486687370eae43d4163810f1dd23e4c0a283f5037607349058df91f12037c68443f58cda2ea452c8ed7132505160a280490cda2d445da8dfd13250c2e07d851903120c2a1a9c353101d0d7601b80e900ca000403786a30d4a1ab438e90cd0de21cdc3ab801307ee11541638f93298a3e3c67991f6858f0b1c69a8f94836f00547c680fb0a3206246a580371e3603a40bf8ea3024a0194185806f0d461a9486686f121721d5c009810f036e160427583f8836f00440db430b802a4cc20dbd60b02b74c2c52c401586163e3c07d8001070a352c0db840b002a143c0bf8f1b1d4626647c984c3004a056a00ac0fb00020e140db903107be102c1858ca31cba543c28c8661002a0d721e2c20b1f250e160c480c4836f3e3c0328d4b070a3e4c23684671bf23e4429a81b6870b3e3c032842b1e360b1c4cc8f951d4615540bf88fa8617044475181131dd2019487a86d10d6203ec83c84551aba3e3c185851903123c6c6a580e913323e4c236921f1bf10c2e0008ca30a1e19848b294a30b1e0a320adc01102b50856432803d08ba2a9a0d8c1b12b6224da0d8c5bb131d03ee0d88f9301f611542838509042903ee28481b11f2613cc7c6830709ca019400091651a9600dc07d9234860f00042188269a0d2352a10ac4f31f1a0494032800108ba37e403e87151a96053c21888a516ba240a0d8c065000206c410a8269298a3e5493786d7266214248f042abaa823e3a134c1b1000252d210ac1b100020154a118d53098a435c2498398837f0ad41f241b787b2120c9c68fb28363115478d84e50dae13cc6a58f8d1f8e03a401b806500de03ee35286f107ea3e3a032c0651e35037e15682b1056a3e1c6c68f6a818f044407640c3885e3e5a032c0651d4605c40618e5e80cb05bca7d80651a9605bc0618e5f000203148df807d0022073c7cb8f6b09fa3e342c280411f1e33cc1ea842523ee399c86440c58096538c140948a818705bc0328d4b00024592048c01102ad019603583fb19e63e3c0bb8e5f17820444074816f002203b47c69331006e48fc8fb403b88aa01ea000c0cb000237e407a8269000237e407a8d4b00ba03dc7c480651f2a3c6c0f084c91f26155407d847f018618bc06f80cb01223e1c01d82ad228e0c1c35186a90d5a3e2c3768737070a085c69a8ee905fe2f72048c05d03c211fc8bf86a7228d00ee0008df901ea352c02e80f71f1201947ca8f1b03c213247c9855508fe030c321863f0c8a037c0668ca3045e0aac8de83831dd23e2c04083b9217900060328f951e3613247c9855508fe18bc06f807f036212b4398872f0e6a1ac437680c7042a0234000803b006203147b58d4b05023e2417e8090818f06dc72f8f1b01f6032c0dd81bf018d06c62648f9308ba06c47c641b789923e4c0328f951e36155423f862f01be00e40e184d91f1a06c4890808c836303ec2648f93019e115422c86b71f2103ee03280c30c8a146c29781b7037613247c980651f2a11fc06180cb023e2f3c0d88f8b071207b47c380fb1bf203d407b8d4b1f123c6c851855507721bb413487a281f7030c0db81bb179e3e2c08f80cb03620e247c380651f2a07b42648f9308fe037c1e28f8901f6352c02e830b2c510f1606181b70376047c06581b107123e1c0418bcf1f16439c0328f9503da13247c980df078a352c78d855509660ee40e182171cbe05bc0239248878b13247c980651f2a11fc317803122e106de78d81b71bf213247c980651f2a11fc061862f01be032c2aa81e1078a3a8c26c8f8d0a821cf43a190d50dde350c1098e5f095e2f0226cc45d2242353a259c0651f2a07842648f930aaa01fc23f862f01be1b9c37787390e6e150c256867b08b23e647c885d521ce1d240318f8e836f13247c980651f2a11fc06180df01963c6c2aa81b7078b046c0f0816d0a8205bc3a186ef042506de2648f9300ca3e5478d855501ea037c7518bc112ea1bac35384b280cb01947c783c51f1a03d46fc803d09923e4c22e88650e3e) (ReplayFast.packedGroup 6 0x3c40078f91090a078404280151cbe019403690e901224ddc751406d80da3a8c0378091806e037c6fc8f8f01221da4b454091801e3e441ec90e5006e1f2c7c9406f806e037c6fc80411f1a01440098f930aaa03c40f08537001e3e4400a8e5f00ca000437587330426085c83381bb037a0bfc0528ee91f120b041628119203216fc9b3852c80db00dc06f8df900823e340098f930aaa03c40f0806500da3e2403790d50dd6084c10b81bb021a439c1dd406f802a350c72f406d802a397c00980371f261554078800f1f22121403684b103021cca036c0151cbe041400980371f26155407881e100ca0bfc10b86eb21aa343a020c03701be37e40098f930aaa003c7c8848503c2019422b80911a96030c1f380f1095a1cd437682130376467a01bc06d1f1a003c7c880151cbe00dc6fc845b0c321ac40598f8e806f0104036801303c2003c7c880151cbe3e3c01b8da9018a43540379330818b010400981e1001e3e4401b82011b5102fea268438816701040078f91002612140f0808500c600dc35e406f8ed2096201bc06d1f1a003c7c88013090a005472f806501c603a46fc8d4b0ed23a8c7cb8105084a00da020c0b3002a397c0368f8d0082003c7c8806500de352c7c7933104d101be0378ea3002614dc00780151cbe02fc0838ee903de048c9188f5a817f01bc75180bf1f1201b47c6800f1f22005472f80c51f323e3c3b48df908b63e5c30c92451b6503160078f910026121400a8e5f023a0fac0f785531dd206f40f340bf80020b5c16c8f8b23323e62037c0bf001e3e440368f8d07ae005472f8041002612140f0808500ca04146a191db0da21cac0378d4b022e37e407d8f8905a603147c382890586363435040fb808a003c7c882811ed6086c7c392eb08aa10ea062c00f1f22000416b82d305b23e2c7c38f9901f6124c2a984ca80df41bc354814480db005472f806f1d46350c83786a9018a01b46a540c580de0312091c00105a203742498f9905ca0b7c1c38f8a80df01bcb098d4b1f2e10b47c7406f824601bcb098d4a80df003c7c880151cbe019401980e900de1a8c38e82aa8247005472f80651d4603146a5803301d23582062c00f1f220004025905302c237e47a1846d0a121b04287840b004a130a009cf8f002603142ba8f92821f34c4b158708818b004c7c780c51f1a10947cb40c59f2a12442af8001098a004c0078f911f1e11b46fc810f036e0312087c5351a95004e0098f9481bf005472f81c3032d004e7c7800f1f22005472f84fd2a820e14751400f801e37e478d80151cbe070c0cb848f00263e340208065031211540878d4b2662037a007cf8f1e360c2c2348f9308aa005472f80131f1a01940078ee90102041c0ed81bd026a048c1ae800105a203740fc8f8b05ca439c2ea8f98826b108c23e83d500c603c4020874921d2457486086c70e2e439409a83f72b820ba2007c12306ba0c2c2348f9300263e34211847d1e3603c4032800103e6037416884fd1d4607740074123861611a47c980131f1a108c23e8f1b01e211547ca855502450d7618584691f26004c7c6842308fa3c6c0788455002a397c032849508863e541ae81e10aaa084c25681bb037a1cbc774848920323a8a185c1891f263c6c0098f8d002a397c18584fd1f1e3a8c23e842323ee0e168388d4286173c6c0c48f9301e2004c7c680651f2a07842aa835d042606ec3b38d4b246a0c2c351435d8dce0c2e0098f8d0e3a21947c740379a1e1b6439391f6802700dc0098df8860f4fe41c842c780360d0494a80a484d3460403741b7830605820cbcf9301ce005472f803900ca06dc6a581971f224b4496c41978026065a0dbc1971f26005472f8001018a3c6c0c18ea3036e039c01c8268832f3e4c7c68f8f1a9e065c359426988b2350c91d808c836f004c7c84037800211ac02886bf07b6019442792b51232142428380252b860f12009c0131f26119c0c44013800200dc6a580130a12031201bc1b71f1e09a475184fd1f2a3c6c00a8e5f0386155401b426993323c6a009d2b51bf206dc1ed8f8f08fa0004025918d081a115400a8e5f00ca060c78d8ea30c32077400986ae836f0f6c24d80151cbe0004b45804b1bc60314284840d1bf23c6c0c184550c323a8c3598181a1aa350a0b0c1171d4504de3429326822f077400a8e5f020a017c0e180e30072021403280011a861a2436890d520de154c35886c90dd6186409b813508aa116c2728f8d00961034a6283d31f2a060400b410f802a397c0008469021e37e435986b50d6201fc07181c30d96435437681610996045c0db8ee8822f038c00a8e5f0386058403285b709ca43d47518183022d06de00a8e5f036e13f412ccd431d4506de7c78063002a397c03280011f2a33cc0f086bd1a3e0b4475181ef21ad06262478001194633e20b0c0650aa6157c10981e11f29051600a806d1cbd043e00a8e5f08aa11a430c8df881f700048fe8f95002a397c03284931e3636dc07781e11dd206f428e82132ace3dc2068d5451d45024691a914f17c5005600a80d10a1a141404840d1802a154c0328001037603446fc81cd1e363ba40ed80fb1f1a043c7c980f104261bac353923504d1043e07d8f8d01a237e478d81cd1dd2076c00a81bb0aa6019436b8d4b01d2043a07dc01502c2000407d83851a9503ee0688df91e36)))) (q (q (ReplayFast.packedGroup 6 0x44b0791cc843704e45d189911dc20aaa0ffcbbf07360b7c5908bb303e20ba4195899083e34df45df413982722d3456381f1132236945de851105ca2eca0f8cbbf02722d34563839b0cb6193416f8b2103e21a0209cd3cd05a5046616982df1642046409c8b4c83e30b4c94e82e9176504e619085631f6a013c0f886390c864fe414d9261089217e434d80f90272435a0f8c47b24b1046616982df16420edc15282ff0616221c94a899d019a036c2fc8311043607fc0f28563009e190431d940903e20464a78430b85a60b7c5908ac70672294cafd92b085ff0b4c1db82eba53a0a9431c8e43110d0b9691c8bbe85bf0aac56382df05ca2d3216fcbbf05be143c47e83a10cb60ccc4108ea485cb4e2416fc37701a50b4e1698b4d2c164e245de42d385be2eccb058bbd177e2b1c169801105ca26449be82e98a6e49b45ca42e594a606ec98585070f3d0b7eb05850b17790b4e5908bbf072e12ac563865b066e0b4c5d983bb077a19fc340830505fe08342f4836322ce4742169c50b01a50aae0088a5284d30cc4816937d256241ec24681e12715045e08b925c84bb15c414d94d10e8a5742034c06904d22a12034d38900d109669d083ef0ace168a11fc3191ac60944aa74069847e2a045198a87148e01a412c8293054a097212cd2db2b4108fe11f825914fe16f45284259a93e01a211fc599047e3aa4542423f950e291c11f8259150508fe5238a87146601a496d891680d301a4523823f055509663bb8a3280d301a4542836f00d24cbc542423f84b208fc2b88069150a1a1416982df0e0a579216fd20d0ae2188c8e18467098a523c2a742d394660964523823f0ae22a1c96d85d884b301a42808a84847f08fc5408a5114fe16f42b48069150a161c1f88507002508fe0348a85047e0964162c65f0d0a4a7caac425984b2291c155ca87139e2a0ca3b8a32847f09642f1823f148d0a762bb81890cbe1924a9c85b10a8e0dac672425980d22ee4542406984b22a0432a8069222229fa034c0692419096612c866d14fd09a69418a8684b34d0c034c3e7139e15c4134895500d2297492e8235049101a613483e7150e100c12c806914e509a65438665004a096612c8a8284bb561410842598ca642645284249a4f2195c938423f950e40b4519421fa28a0df4953853f043e30aa10dc3110539015602a8596842708ec18182bd069a070c64140b381660dea108c21104262ce400890431479084e28782130026235c0088a3d284e2a8a108c23524ba0842109c5071672411c5514211966e084c58f8b370a0e084210bc3a30c19084e3368b388423004c1f8850f11ae00449c38a3c841f3164100cccd084e33220fcc923129d07beafc834683cf29ec4d6930f15e1047608e89e283b704ac4da4077802201b2037d2b100db4534283806f114e22dc0f788b3229a01b445281db111201dc4588bb905d6228a03bc8b703de22cc03788a7114a076c44485e5282e0802036c1ef116601b403b88a480db45340f788b300de229c45b81f9114a17044588bb90a1622b403681e7264507e644488a900de229c0f788b310e65954452406fa29a01bc45788a503f2142c45641f983de22cc45b942f212e178c29b853923da22aa037d14d115207e40378201a712228a0fcc8ab0b061f420f7ceef2299079e29b853924da22aa0eed0d9249d076e0ed80778b82171c03b41db894a361c458921b115e0fbc2bb85a2837b414c8df8596836f13541ee4197802229620c4d5010b2506060fb8a388247243cab68884822f1d2ca9c4095812a136c26640959022045c34589350cee048c04a82a90302014485994e5035e0e2427d823e8303112c091962d08e60a9c8ac41619b221b3204ac1170896048c8f6962d0552184c04a8694828b192c72a4117822e048a063c17f018d04d6900838a8247112c2d586e50bba07c40d685f90d2a45649a7411d8b9a2c0208bc44b0cf218dcb13852d022e047423941178c6e14b4b138117023b12dc25f87211886187208bc637292220448ad9152821b142458340fba9ba54d2078d1492c2d03a6193916e81bf04b40958a2e81a301f46ca40c5841e40bc2ae40c384a20dea059c5710536092412e95d108a200b2052c403241902460268113039a054a036c8a300da228203bc8af243622c2037d2ab116e136ca728191251e14dc456844b228a228449a8a0710e6156c24d890708e501b68a68eef00da229c45988ad11522294734809100ee01bc455406d915a22a403688a480df22b44548a0709a222949cd8bd900de22ba03bca07041a01b445380770aae14dc93581912276227a03bc49b085e12a43e888b311561a14898807681232294b2788af293e22249fb8eef116501be29b806f115614e445b406fa6de098a036c3ed22f2117c9e587d1099e10dc29b852d1155019605181d306da0c6418f933680bf549422489db06aa28b4749404181460dc49e440378056007c1304015813a0b2a009c013002a2b7c0088a670662004c5fb839b0a1e0ef473b891280272fd4009866d17e5004e009949f142900569c48b60802700445338adf25920c245f9400f8caa0842000cf1b002a397c03280010026078401b8f9301be03c42aa8df900823e3400784550d7e06ec10986eb21aa0244068400f806e037c6fc800f00be017475187691a95003e00980371f26) (ReplayFast.packedGroup 6 0x53e1ea830109ca009c00d80292ac6597479a845b042a3ceca118d5307663ccc56a866d21de243a056c0330a0a14241ea830100a23cdc6f284e5015a053c0149563209e3cd410a8f3a829f00cc28280ad0a120f5418084d309ea474ca4086b720a2012c06d80d90356214c06940ad8a0a14241ea83010dee4aa413591d329025a3ca68804b00f633dc689892f235a243a029cacd16a24df45e5405180661d9c028871900ce1424279850507aa1a7408c866d00a501c60ad8acc80a30144033c5090601014628280330a121d9c02883d50782034c08c94fd0cda344a028c7672ac6474c7a180510d7e36ec01680cb291e0f7c0b68cf7047e0eac14d81648067019c01981d080cf00cc284806700e24f341529295238e0e3c899903280e3019c282813f0a0e134c0198b030c9a19e48cb82a51d2e1a441c794032401019e03380710759019e0338071a79a00cca0184f30a0a14242698b03007e04fc283919700e2130c2c8966680e3028c12a93a280cf13cc28285090066134c581803f0a0e193418086790d22009406980ad1faa35942198fde80a708fc5a88bcb176a50f4566403fa31a03d40e940338a0e00fc019814f039a04fc0a6864d0cf2465c282869100a60f1c1e882cb059e3ed4740870f070a0a7c13a828301a6130c0808f811a5206e406c8e590a4d014e019813f029a465c3268679007e073428494fb09a61a4402982cb0bbe0b34b34830f0d5601c4331822705bd014e3268679007e1a448898e88807f0c74019813f279a053c0e6814d0a120f4416582cf24b61a2c3428053060200fca68802d054a27f422880d30372032ca119165102500fe019814f039a053409f83d1005a0b2c9e6925b0d0a142418084d30c9a0a948cb829f2b1a576c32382712916032c22381b880670e1c9e684d309ea05741ef840128d2007c1c380490a0a1424a7d864d073a00cc282815d28d2142426984f5003e0f3420083870a0e53ec0dd80c10732130c0a883b700ce2fe41058f851b323b4401f895a879b0fd48c6403389a613d40ae83df080251a400f83870092141c282850929f60f340199315237d0f3628494fb0c9a0e7633195d503e642d4a4281a7220e4da2019c4c3076e06ec060839902a2521c2618abd1b323b44019817312b6243c497943b12810e6608c84ab2c162f2c2e88abd073a0f320aec4d309ea20dc0ae949f081d09361268d22870f141c284830109a613d4282864d0cf21a44012883707ba007c1ed83df07320a6c1c380d3271e05548df83f581ea075a1eec4d309ea057420743d786023cfc1eac13d0cda24a21e8d135059d0f1601583a38afe0a8c1be41539602307460a8c35287e2cf202ac02d27f2565a029c02502a6014c02a43878c26130a1c2c9fd005a142421f83fd2a490df62ed8fa30bbd057604e854c82ab01f40ae918c827b04f40aa43759f863f5c1dc8f3686e331d433c436f962a27421b4d20107190d8e066913681bf21d406f8969025e25321b0c39127860e3a1aec5b90b7a12aa1a9c01105c90cf60088068836306c449d877f12650cde75385a51d910c7e3428e60862f00445204311834616548cb94011d16176a185c30b11b20c441258317058a237218bc24b0a0e08fc19e88d48623236c18888dd1dde092a188c311042223845ea823e8623142c125430b802201b418488b8860300441ba424b91720c0446c80110495045e08b92930d1a0eb4004430191be0c0497188de8603172411fc8bd002208fc08c824ba4ba08d4037423f847e19b4481423f8496238c11f85010955092e008806d0602092c48183b7120a08fc2558235002201b411d888f2bba245c0b285e3280a22f2125c24b0cca160411f84ab0b7622f406988ff0d76004444792c900d908fe03b823f12060c2c08c85c504950c2e92e82350601092e1d78904847f22f4125836f177223fc185888f047e0c642f081188617092c5dc88ff009201b4a2183090231092e47188bd120a092c3bb88fe8497238c008806d117a241418481192592223c88b82fb049648f42b1424b8b32238c008806d117a24141cd91170662234c95894a70e9e092a182c5390d050c0695888bc84d30e6c88b83bd060a09a217fc23528390b162fa82c4842b108c10a4115822a0d4a17ec0270df10ba601386ce85cb406c54a400b8bf6002a16fc6630a890b4e1b4851885571a2c5cb429d8b420d82119c293207102ae1cb80aa83ff08d411841f1823207c4255839f03fe2a6c10dd5ab24b907fe4b2925d0ae2483411a825107ce27641248abf012a4f7c5618fbd158107c608c821b03e207fc55f95fd04c6527c013801b13b24e2455683032c320eea0ffc1190436141c08c821b08aa49742b8920d046a095c1a3840d065e05220f8c21b03fe49744b281f1157e180411a825122da3b041a689d9158204ac68280890a2222f430484c306e6385210dc1ff159a497412282570c02587411a864b0ae20d1c197969a83ff2b3c0ff83af159907fe9c4949f13b22ab41818acf282e0eec2f2882703fe2b242bd826d048a0cfc11941ff93b2505c2f185e5053a2b220f8c96502722b0495193ef130d04e6098831682330b4c09c8ba302322d34024868d14a62b1ca1388fd064e0f4208ccac703e2086c0dd81ff0aa62efc1cd865b023227fc09c8ba3102a206499a83bb0cfe078417e8301091a)) (q (ReplayFast.packedGroup 6 0x197c3248507206620ac20d419d8006021403f80af045a020c70395131c4207cc71a80bf0cf6096a06dc0bf045a000c0578dd903e603640dc80db293e54942838d5c81b701fc04280831c0e036c6ec80d903720484965864921a238840ce85d31f510676042807f1c6a38e433d850f10b22034419882528321e32057c1f3045a02fc05780db01b2125c1d8821f088a0ae2057c1f3045a02fc00180af1ede0a5c9e493372a32067414a429785723dba14ac4490e1d096e42c80b98172211a057c661045a02fc2ea8649015e49fc10f92cb0eb2442210fc1f3045a000c040807f1bba37846e9867b03cb20343fc83950fcd02be2ea825b0d26079411680bf0006562c057821e84b707cc11680bf0c921adc6ac82b9045a000c040807f1bae3754040807f0a0e1c2c6e98359104d07ce001825b03e6074a12dc0bf045a000c67386610c92376496582970c8e154403f8085093215dc71c8e2b0f06166c71b424787361f82116c003045a0a9474b8b171edd08b67da82a51ede067ca8c40bf8676141c05f421f8ff232043ea40bf802202fc00193450a1e26120d2c1a5101102fe7778003010201fc0418385043e02fc6e695131ba6069492a83a2834b21b41cb87f4817f069405f421f8102020c1168858834b14a400186490cf2021403f86731c2502fe0d28507000648c422880bf1a520a7c2878246817f48c422883b509b6000c0d28507043e091c151831b017d091e166824703ad087e29684511dde19240eb814313960f4415181e520b6087c1664247a5aa0d54123421f8cbe382205bd24b1075000e7778002815f087c187400381460204041825b052a02bc001821f045a200a057c2ab10b1000e05b825b012e027415080a31052025c04e81bb015e000c0408083252a35dc1e28c8b054a190c1a083390162212cb34838f1dda3a5c3f0806907e60be490a8ed9261642c474642a18102020c94a8d77054a0d0495d96691de20e3c8fe8ed90aaa3bca14ac081010a214443685231081096e05b80a306fa0e1c14a8809105e21b425584a304b60e6c3f1425b870e025c04e8081010a020c7858ef11e060bc412d82a1092a560a14ac0a30102020c19d8385073a0eac7788f0305860b04178950305290eae0408083094e20cc95387ec873b028c1ce84a7074720cc1cb87ec873b020404280831e163bc416085d51dea3c441ccc6051e1d0e1e95d9190870b020404187e9223200443e44381a4aa1ff21bec33b06c32164187c8030102020c116d2a7042102de11680b70342069404b809d232e17642ef82a31886272a155d255106509060408083254d02de1568241043e02da10ac0810106085210fc081010602e44008847254e1fc205cc081010a020c291852507021fe205bc0af016e02e405d80811006216441e821f04210906116809d0346465c14d422d845a1aac04e82410d56028c15586ab05733d6c32486612066140c6ac80d90eb10aae05183c5013a067c0d18fa1005908b68e78685045a09ae04b809d01460cec0cf81a3054a158c07d83c5232e2d22116d1cf013a0aac014857d08a211341f081b9045a0b042ea8fad04d611447ad83e10ccd08b606b86850c9259a4b36865f045a4872155d1cf0d561a1404e80a305560b2415c89cb005a3d6c1be90490f150ae604b80a3074607940d0844f29ba416a155c09d0c920a8c16085d7005a412408f86470cbe09ae3378fae84b702040419255042b202443692a70fe9082e6e58de10b3a377a0a7c65b297d035606a850b029d04b6096806c829f053c82a80d4829f193441c814f0f5e0354347808100fe498c98287d2829f035404080830416085400887d320aa18d40a782279d2e114a10ac7c101aa0d7c42f80110fa64b243f2420b81aa2f2418c87c101aa2f2417d807f01060ae20d5cc8102a103560d580d5271206ce421928710dd06ae06a816590aa20f40adc50701f34a1400940d5a7120352073c07f0b3a167c71885d51c09035606a87af10aa039ca8e883101f2495443540f9834e0204042807f01061a3493d92890c7232246468c5f092a0da42ea80f701f21d7a073c01101ce1f4a06ac0d502a300443e940d5810201fc0a887c124c620e40e480d51fb905467e4883910aa021403f93cd10d6494c4188081010620440a7d1190fed039e64087f681ab0f9c042807f01064afc42f9271080620c205fc2952c06272a04fc46f08ee027c4fe40ada9f60d82047c16f011e5544193868d0c4656f48c382ab098217e48c696050511023e0b7932f2aa20c9c3468623230e414c36b8f5480a3193428c403da4a21e4201cc067007200cc282850907a900e60288de5007200cc156803d1e763cdc06a8f350a12096a01ecf3700a2379401c82ad0a0a023c01e84f31e69023e26194231aa60ecc79986d70c9a34b4300920b1e523cfc16b842d13f500e6028803309a60ab4282850906020f547298de500723cdc0568f3909060f640a781510a361bdcab592a92c5a023c79d8d5320a60ecc67b8f330aba35d2047c0e708b202fc047415180661414284830107aa394c0288de51e6e02b479c814f07b2120c01c82ad0c9a13940a88f3502b63cec0738459011e1abc0aec7290875056e18084c32846354c829920b02da0ecc67b82cb1e660a940b241519bca116c10a8f3b2846354c1d981b31e662cfc56a866d132d) (q (ReplayFast.packedGroup 6 0x2c6041824b00220edc04a890f0162545449780bb113602f44428123027a02049df81cb072606448a484d5001214ca05ec1a7131a15c40c4863d060d02ee041824b0162025405940b18106092c04a890f002201b41db89370162226c19d8885244a246c05bc4d52bf6517a058c937002201b4057c23b01134ac446640859a0243e2041c01100da020c869888481070e5c008892b00d90206478813d077901fe530895d01122742001c07f00064a0c3f3407fa08e000a022c13f27f2478c016403d888a268c2ec40218c8a0cbc1a4812528d2173c9fc401d81661cfa006c30903e1000e0088003010a0082001c0030a1e0032001c045003a000c928877c80070114008800300fe00f4034407f803a080c040807f0256071200ec0030f26000c0088791003a1e3c9588235047649743d2402180060354040807f0f2e00843e4401d8106011400e8164810b141c0064083803a000c040808501061ec4291879c8107035404192511019020e928801d01aa020404285231001008693187fe803b008400e80d5101a494442c8045a5860032010c01d00061ec200ec00d0c92000c06a801d008a202401088110896136c8c8928f17c2047c29b8027003637a49c187828043007406a804510120e0401040459dde003200ec02124a20084001808500fe0074408879b008a494c3d54045800620443cd80b30f4a1aec3c18d890f310086006864901aa00849608802804300340018021102202cc961882910961e84040808500fe118c0e483e707e6049495480128043003400182410f2a084434393050f8e020403f92630a221fba00ec00301aa02040418795254e1e5a006c0d51016000c3d7808100fe071c928820310aa1e24289883924c60542001c003003a1f0400680d5101601fc041926510d6545442f92bf02a1007601080d50676000c00e88428043000c3fb80030355007600680030102021492585051071003600187e5000605440018855001a1f040018c810fee035419d81b2801b000c95892c9046a497442f400381aa142c00680af003a01140ad8003003a02bc006804501020214010868524b64a1c05b4045907a1f7c4238373287a1de2010c07f01064a1c3e1926510d900362838661002202bc00e8021072600342b885770f060114058824710b102c604280b10fce3c943ee40b1873619743ea883b10c20cc444640458fbe0e6c4234021815e01142878020808b02bc02290810039011607c883c80430204042877924961dd2006c0af0a1e008405894fb017600440578003001a01fc04180451c0238442ea8e1b00fe1aac70b867b0faa211c983883a808b073467b804529ae112443f40b1802202bc001800d010201fc1c68341067e02ec6e894251c9602c4a708eef1d1e4aec0b9809f29ae346a05dc0810ef21df43ba8f190f1900862878003001a02040428efd0bbe0aa4153864929f60e248de8149099e02ec0e6807d004233dc3b8877522f208fa05dc08500fe384a05cc12f002502be00680032a3a007477780af10b21ee442894770fc102be77780af0f6a49543de40af9dde021403f808324ca21b43f1882f0736196c3408cdd266900760068803003a2004a8e87fd1dde4954404401d900602040428523101900360068003010a01fc04183ad070a00743d987f90fae0e6c7dc8e211dde1fd41818fcb05ce4be2006c081015e00343f4910f0fb1003600880af001a14dc05c87c7029e1f1205cc00d0a6e02bc640937d0fad007600e808101060dfa00ec0b9015d003605780b9001a02ec0e6801d015e020404183ad1e46399428794fb1d5605c43b592a7061502ee00e80af00fe020c05c83ad1c0502e605c839b07421fa205cc7d9072e1f5a057c7f90102020c0f2837e803b000c2ea8ce50bae0074a4a8fa70f0500762eb80030baa339400680af003a3bbc05d83610342085405e87830bca02e205ec65f0b6102ee3ac85d70baa192405d93ab25963ea205dc7590bae1924aef8661237900762ea92c5003a02bc2eb8003001a192405d94ff141a08bc3ac8fa88177000c1b090dd00fe02ec2aa80bd0c0e180c70740bd80fe06946f340bb80fe3834711867b034a203418187c2803b175c00185d50c920074962867925f63394287867300fa0a3a057c5d7000617543248361015e0074962867925f602ec2aa86731ffd02ee6758214815f0d842ea807f015e38f42aa8df4815f003403f800306c202bc24785d70baa02ec26584c312c203349d590b6817701fc162878301ce38fa057c5d519ca37fc00e8f210aaa3eaa006c0af0baa02bc001808100fe175c0068ddd1e26007478692c525f63bdc3038214803b175c95d80bb0d0a56d4a86400d815e000c672808100fe02fc00694ff05ce03fc00e832d058a1e0c10580bb88d24ada006c00d04be4aea006c00d017a02ec040807f1b9637846ef8dcf23d216742f940bf815e175c001808100fe02fc6ed8f11258a085497d83991de902fe05785d70006036c1b080bf0c36085206dc68506c2085405fc4a7017e4a9440687fd0a724eac40040bf8f6a1f0c9d585390f6d02be8e78081010619cc775400381b602fc1168003015e37647ad81f3010a01fc71a86610a06137c0dc94231bda38cc2aa836081b7036c04280af00fe000c05f822d1bb23d6c0f980831c0e527c77784732a4a067471c82f31a1a) (ReplayFast.packedGroup 6 0x6669e0837b04ba4832083d593023102ce5928017175e2b340699515176a50fc5e54017832e02cc501851b068a07140dd81cd023208ec0ed8377012a069c4c681c70392005c26a8b032911005e08c881f17520aec205858b24263b9c2b6856b020e04cc0cc86e1002d076e0598a03039a046411d952e839b00940e2c1cd132502ce0cb80b3038a009406941c58166264c592833326262f2c5d490d3279a2d4205bc31d05920b3c14f81c48167222c15280b316a21a341908cdf23e102ce44580b302320edc19d899301aa02dc5d441cd959a4c3c77080230a122ea20e4c77b04c1071e19f91e2838b025c69441b3946a09820d8c3371da506ae0ed8068834b2cf411d8a3e820b041407441a18bde03a2040cd51010103ce079881a8327192c2b7865f2185063e8d985be82f307c451541738ae20a9495991e681f340b49be848d07360cc41dd83bd256241ec07781e101f103ce2f888f681cf03cc23f80e682a305e45b3815b16ca2dac2f2817316d22d2c2e0850b02a105ce0bc8ab116962d9c0ad8b650b821974334415b82f22d9c5a5815b16d2172c0c7415b80222d2c0bc8b670a16064c5b185c70cbe15dc38381a1046a05cc0ad850f11c905ce0bc8b671696171c009801114864f644f984a902e62c4448683ad20ea404c0928837098505ce1528563117e0cec37192f702e506864d88a4283272ac40088309148505e60c98b6902f22d945b586590cd5064e0bc8b6516d619640c981a12b6e245a0d0c0111562068411a8a4313e608ec92e8b6283272dac0c980130a6e14e45af850f0cc240420d0d2b11485064e0ce819316d10676324929c832754545b18b4b0b92063e1d78b6a82f30044a77958d0aee0b145b48179055219b45b1864b07c606241b541799622290c5b4866d16c656ac42d4173953a408a0b2c50b0025056e009965112fd05469928012829f00440f18a6e8007000c134410f8006043a0a4c003228104e60018f628247000caa640f980064e2a074c00319c5005e001801681cf000c36140db80064292062ccf7031e008a05fd3fd14bd02f6138903b04561d7205dc5e52b420392057c27f211102965f78ee115e102265d880a528420222052c0a52842306a052c927000619840088a7d108a4d242858b75181e08342838bf1025e05e4a059081018a49d49e881eb05ae127421e40898a1e306a042c08505660ad46534085992e0ac464c40838cee0f3c8e040819aae363c2d28d9c8047008c04289368047008c4a2406f854a15dc07d82272935008e4668003010225042c08023002201b43c2806f0aee03940d882db27063b2c6c387db042d01be037830b0626568a037c0110b02008c478806f046a555c6804081802201b4041889b010202ba041c02311e20c84044868d002201b487c824b08f60f3a040c081125e020c487823f094615c4041890f1d2a164401283e702461192044c23524ba08d401188f10d1a004449b8d0129d6021c044925b1235022601188f10106243c879869a81070204497802311e21a340088083046a0214680832110ba158c33a925b124a2514185888511f2246a042c54b01072334037c01100dd020601188f101d2545449b802311e2243caa880e51b1208fa011c083002201b41db80810046092c04289410112029492e8235068e0cbc39f889b19ea218c81c40a5814a0392044c0851282000c2cc801100da251413488cc810b008c1258083002201b4042958d0bea1aec44d8089015f02bc49b4089a6864144963408581ca008c125801100da0214aee8235011102160418081010a029648789371b12240a042c89b121e15c492e8591046a0f9c2b982491b1a2212011c01100da02f487c8d01046a008a040c081061602141218083124a22140c98011221a01b2042c081010a090c185801100da0edc23c8cf511350216040830b002201b40428025110a0294805891a810b2514040830b01062494008806d072e02145858884810b0204185801100da11e40424081810624940088081017e25041cf80bb054a36346808945076e2334180865b0736326c9f1929d125d02ee04080bf128253bc072808301b603e42ed80e70176251207cc9250c82190c31a910107224a7448d8191125e185484240e78bc642744a240db810202fc4a08595076e4fe41c881a3232e28ec4b940bf8102020c4928011017e246c06d80e71136028ca8893c881cf4b741c9838f071606443218b312495036e040801105260a9444d8303056e4b7411a8d010726165c20383ff10fd02fe04080bf2b1224da05fc0bf00221604680808900d902fe04082a52792165411a801100da0d2ca2f4081802201b444280bf123602044a080db01ca039c49b821319de226c11a80210969039e05f80a51235036e05f891b01b651bc49b40db8102250400880bf1236221403683b70426226c01085fc810302fc48d864d002201b41db808111360294a3189368103224494e8393010102fe442801100da02fc49b92f11136035698988971d8102fe008813900d9020e0418944817b004410d806c816304940204083802201b405e89370162250405f88850426226c041824b1022243c912891b09aa517c11a823c817f0edc041824b034e02f4008806d0676340425c40bd8106092c05880bd08e2020c12580b3017b02c44a0889b06060eec05dc39b1199))))) (q (q (q (ReplayFast.packedGroup 6 0x192c059814b006a1924148828b018206fc13781db06da07920f1cc79085a31020dfc00d006a192c32681850232020c6ae9104810b00d40428c6518c20abc63140b398b2052c00680350c9619346588ca102b6102c23680b308aa06fc63641db8c92193428c855f0eb5038601a80eb01c231920a5c1db029609d4319863500ae16d40f1863519c217620a5c14b0019079628689610765078e325864d07b6119c20941db83b600d4325864f189a32cc0f18221197a272465a842d03ca166c65f81eb2572175416541eb989a00d465580eb0c6a32dc2ef82c318ce00c43aa41e5996632d42168035195603ac32586770c9a193c0f2960107b632dc5ab957306e21c9c86386ad02de42420f2c035195603ac659846702f24bfc65b41e3806a0a3a0edcc4d197a0706219800c833b056c006419788b62f7a0bcccb308da319a0adc06b023208020a5c20f0233046424f8c52823310942168c5081cf31b4634842d187d031e006864b0c9a334c62c84231992102c6ae88bb00962d52059c6770c9e316464a817702ea0e9c0638c86806b02cc01a40d3885a003201ac0350c6a18cc2da40c980fa075a01bd30b023900d601b863501ce32f4069828518b200d4a8280c920b6343424b8cd3199a099c66840c98c6a00dc08c80e72a0a59b432480e50192335209dc43100190466a4380e7806e192c32480c0819333342d2903b194900de01b8285019232f4325813a819302cc01b82850c9203940008cbd0b3e32d201bc0b30c920324193831d060200da069cca104fe32f2064c3270192185c059831d062a00dc13f800d02de034c6528c5919aa0b8c100864b0c9a102c233846d22b2334463681d9090e1a5a069c00d0c9618d432680e701a6102c23385d881cf192c3248433188e312462d85850b3a2bf482380e481a70034628842d198d00de006864b0c9a193c1468cbd189a00dc219842d27323f8a064c6490192039400791a10bc6034c00685bd2b8d034e3258649170a2c048148c348193192c006813b2b8d02ce13d8279001a313465e842d19690036006850b002d02be1cb85390a3e0c1421b8aae80c30e5c245400d802e01845dc80170a1e0034057897d155a08fc9878316815f003403080170cbe004452080af02b602cc08c934310b615bc11a90f90e8e2c3a059c061001a02bc0ad801114822ab40198670815f00340088a41155a005ca13850f047d0036008800d015e12aa006c00d14b62b3c1988347001a296c059899501a6032408c8acf281a2b6a069c00d14b62edc0598995019204643008acf0662005c5cf84c3094e0d1c56d80331ade034c2058fe706e608fa064c00d159e0cc4af4806081672b3c198801726264c2c5d5812b0a2a08fa006c0c90166003407c833c819302cc064943d047d02ce064823f01ce2b04a1b80b281cf2b1411f80e7006625940088a2b0256041e0ff834c81cf02bc2558ac513b20c0c0f240c98a1e005a059c011145501860068ac901662d3c5e2801101f22952006c061159e01840088a5b066202cc5a9865d0192046400680e709563efc994930b07ce139c267812509ea2eaa073c01114b64ac411a95dd2b3a2c9a064d49f0019018603080b3015e12ac0088a410eee28aa030c0af01920d7425585e50cb200341568cef1b0e19fc33e823903da052c306806105c2078c0738003215e0992064c00d293e0462057c0170d0a473c00b400d802e041c0578eef0956003432c85e5205216040088178801b02bc2c08011001a296a057c1190192065c08c80af0192041c4ec81098cb215a402d902d26160e6c94d83bd222e04242f785ed02e203a2057c1190192041c00b87db0476076c342819d0bc6166c2ce861d05f6234414985db0c76422405782791ed9067600b92b1213a07040f2819d1589079600b850f281608fa0e0c0170d0a4ac417d83b90c46126c0ce855d15890326083801114b6271c0e084ab06ba03220e0c01114b60edc00b8685038228ac84e85e327521872083c0b3020d078e2f286590cfe182c33e81ed02961834170812283b70d743ed410793de076c08c8011020e29020edc3170b0200320e6c5b90191065ea2b8a04820f4b2455640d3975618849c340b3a712005a020c07d22ca075a00bc041023219b400b4041802e1604008904702f1005e0cb801700822d442558bcb159a000e3bb8002813b049404381d680e34a5c2018257048a55c4af540418082264c0248a59013a2ea4098804900e10276020899300922964566806fa61604ac28480228083027408c8041164a005c255804914b22b34aa182a50e1a525c11a806f19de039204ec04901662962020c04914b2010404e80b386122b3204ec107140501060248a590666005c0598319069243e4092823500823c1c1648b9d157a021c04e82a324ba11941f38019057502ce059835f01a502ce0248a590166280c566835f25920462059c0b317960e4c00b84ab1d9603940e4c4530aee3a5a059d29106da2b340248a59047e509c2828ba880a73f449f14017832e014c5668bcb0cb6005c5d78331039a442c5d440538392014c08c80b30ad21aec07241cda79a2b345e58b510736196c00b8baf278e072417580b283932b34029811914060044a904053959a014c00b8baf2a2a2ed45e5865b0a72586c33e4053aa2a2ed400b8baf179614e402941c5a6da) (ReplayFast.packedGroup 6 0x2c6044849b20a2182c66b85e3246e0392052c0310842020e50e8af100224b2453d406f8bc602ea02ec0312c0600c42c0808900ba35ec2ca887f27f20e4c1c881a32cd2178c33f865b15e1017601880a3054a3ed42ca82fb27f2183494a85e312ad00d60589074806301740418035014a2bc460c806f0061026e252800c806b026c02e80350022145c53d805d006a026c28b803101122bc4061859901f1030e0188089006a545402e8c1515e2042407240318062026c01a805d0a2e2dca04dc09b00ba00d4285802280f70fc4006405d81ce00c403d805d06122aca02ec0e701860174075896b235e2b72075c06f01cd017601a807b2a2a0174073c089006a00440188a450cda29d4a8a8a7914620e6c80f92dd14ee486c4e640e19dde2bba04dc09b0187141401a40a58022020c052409b8106004404d80a5814a29ea04dc16f0136004420f8083014a38b45f7409b810602944d640838a1600d601a8eef0105021608480f8810700c40418b7300620212041c01101063034034807b27da4972041c0a5135a00c49ed832a80f7411c3368aec806b01ec0418035166600c45b889ab040e3a9404440358112026c01880c3006a2dca061c03100f6004404d8b131302291419980c28137020c03d809b011202944d6896b0a1e50f443d40a5a506022204dc089040e3a9491c8aa081070044034803100f608445b689a521a6022203dc09b01060294008806900f64c3c287891e818f4974490409b80f6029404180310022031c04d8a44818f00c4198809b01874c4c2838150814b01ec0528aea81830e2c1c7832f032207741a340a5802228c40188ab315de081c19593030726277c92c83bf065e0bec0f7409b840e4cd4044408380f6020c57790471831020e018808316e602168238ab281070224041839b208e0cac606408395d62bc4981866d13be030c576407b92d600444a98031130226ac037c003011101ae002867880a30044ac98a7a80634e24018805115e226b4008806f14f5018e0088a7b27b22872028c031271200440318a7a8063022401a938900a200c460c866d1825018e05289ac80630144031866d0b6655440188c1080c700449c481e728aa008a028c05126da01761848aee80a300449c48a7914f619b49b68a74807715fc01382a9067e071c14c91a6806b447c00640318b860032002c005006a19dc30e803b000a00c4035864b0cee1924326864f030601f49b880c119aa333465e8283018e1b5c1d381d719e100ee3ad8005006200d433b861d007600149b880350cee1874018864b0c921934327800d018233546438cb119a6333416c8481084633246ae810b192a0e9c0b88104807703f42af9062800b0144018818d001a00ec0288031006a192c33b86490c9a193c141807d01a20b3c8a4805d01e231bc63982b504fa00141d383290af1001601a82cf0c9619dc32483a718de31cc63b80050b0a0ad45114041825e05ea01dc03b008214dc02885e300624eb40c680310c9a193c068889280770144018818d001a00c401a86770c9a193c03e828301a200ec02e8c73000a31bc13e83a718e2172c16a86f480bb00c4326864f030e055a020c04100a200c40c6815e808319340288031006a19dc327856501fa0634834828304fa01f40209553059e01ec01d84750baa02144388c7318ee0e9c6378c71000a161410c4051997a01743248051001a00c432586770c9a32d42128429196632e436b818308160dc46478c7f08aa05e46a1923b0c31017602e8cb9001a32f42148cb480bb192c01880fd0926017426384550aa618d431986770c9232f40608063196605e4829816f0b6a0bdc06e86d703b20dc420b8c8e80c732f400684251969017632586490c9a058c25d800d197a102c65985f5165900c6018800d023200c4326864b0816314c0318035189603ac04186010cee188c30e8467097e31548fe8483189e043c622403180620034325864d0816056a018c00d02b6115407580350c961924326864f006232b40c5855f08da1464634816f07ca0ab415a8d2b193900c6325864d00ba00340758083006a19dc21580310976445464980e10dfa333c1e984830136327c073817509fa321204dc02b192600d465780eb01061804325864f1392026c08791fd1985039e01a8caf08aa56540ae86a281c3324c01a8caf01d6192c32683db257259949cc8c6b020231ec64f91fd02ee070c9158cc28063062c324864d001a10b428c816f01d613f404180350cee12fc233846d01c2187465880e7190e33448fe80310906331416b81e9029103ae326864b02fe03ac31b86330c92062c0418169081505fe0ce818482d312ec16940eb991e32ec3ad81850316020c325864d001a03ac25d840b037e32ca075c00d03c200d465580eb00ba192c33b86490c9a01440bf816906e232d42138cb30816119c22a817922b232dc30c82d125e61aba0dfc433197906163ad818b0c9219340c285190106192c32684bb001a102c08cc11918b106160c28c4c8317020c0b1c0352b9102ce4a1812f180d020e04180b32b8e00320a5c435001902ce0598083001a10b421a8cca8167020c62b800d0852314a041c0b3001a04640a580350166192c148800d0c9a102c22a846d037e020c0b7818b006a039c0f181db1896313c62381631889076e01a842d07ca32b415a8c9c837f)) (q (ReplayFast.packedGroup 6 0x26820d4c0891809064e2de800c831f11049bf418da6de00c20c3c0a30cea4e8c720831d04a9061626a80308203024474b829b293a0a6c152810082ff29ac018417b8b2a1c3a0bcc52d0061054e3b2803081ab0fb400640458c4a162a010c0210326008406a8153170a0114018817b0a1a4c1c0114153937605ec0bc85050043008406a8b8502a605ec0c2817f004506160c289bb0a1206ba0c2c02101aa2e140a9c04502a500860108011031d05fe0d489ba80430044545817f004600845809427032500860088a8b02fe008c06a8b85186a30748c58187279a30c49c180e52a7e003401082ed0aad05fe008850d186a462c018850917fa13445458b010cb60cc40188c350a3e19f431884370bc6159c2ec40d582f606144dd817901aa288c0c289bb076e05fc60e8351033a04ac9d9417f81aa288c0c289bb02fe144c49b417f840604aca9140d5836a30d40bf818513760cac60e80d50325061661a818d014a06120dac3b7050e2cf44958c3521a626ea0d7c01102f22a2a0ced3e71f81063e0c789bb1516067401181a982564d620cec18f13762a2c0bc816f2765064e2828bfc831f01140088a8b186a063c59e82871255063e0228b8528fa0632022c045076e064a022cc1d031e2cf40d3898d038e01144d387bf00590116011818709aa067459e81a7160607444c68044833b063c60e419380ee2e120c7cc351602196c1d0855306ee443c0a991270d01063658080110cb605fc60e93e302fe0edc018937d09b614dc2978c1d170a2a2c0c8818b0062069c8678b3c831714e429093e2830f2ff40089437151506166188003160105fe1cd8b0082f70044545417997fa04c49ac4169a86e2a620b1cfe91fca147477d415f81460a943628fb50b2a093c18693f9110d0016002948482bb0014448415b800a0b7a0a4c00506d5051e002929882730014a654119800a37a208bc0052d35043e0029452821700148ea4109800a36d2082c00528d5040e00289588203001429540f1800a528a075c00524f503a60028e62812300143234037806e0d32044c0e9011208d40088665001a410c9f882e480e3100c2b0803d00e2112467d404d809a02449fd4089a4ba0222074c08924ba5334070c005048a094412b85712b1a220c1f1836a818f449415794a6818700149d887a8814b001494e40898cda51ca03bc00520a9018e8d490de801300c403b8e7d000a02240db800900c615c40c4920d29024b340d491e70a66187c012956b25d20e2427d93f4801302242b8920d031200a44278089036e15c4052852d24ba48342978189004e063c83c80630a12030c34680092372045a061c00d0d22130c9c782810da5029601390df0ae20624906808920f206dc06180a5105a1b54147850923190296044868d19da002405240c3a93e48340449079004e15c403185db0bb2152406180090ede41f2061c0050ae249740c48029241a41e4013800d09861a44284938f050246341e4909f09f63dfa052c5710a66047c27d95ac811315c40c4925d2bfa112c5e6829905e6088c859802d29ca4a3c17e81af0932310c4d7881719f501de018921b0ae2022403b87eb031206dc906925d1cfa02941ab8883000a0034331969b149e051c7e28ba0814b00142b8836a811315c40c4925d2bfa112c1ab8e7d298e42cc0da4077800a15c40db92b32b1a1cec8f385330cc646f2031d2c30ae2062473e90b31dde018c55c861f0a0e4aca031c571031239f4a4f8eef24ba197c0c980512bfa4fe45694051801a1d8c2618b28806300c403180a511ce014403b850702a20044522812f0fe6483203bc0510a1e018c0188b6f01860034031803102a20fc44738011270e2912031c0510cc24d2402840318022018c0188a3080c700c40528077018e00c4044839b0cb600443e683bd0d02445c33f820903fa0b6403140c7814a02241cd8031210201da018c0a50061030e28380508063031c0618089287a031c061820d0062014464180e081cf170400640c380a2030c073851115d5039e06180e901d60c2460540c3818602240738aea81d303a40638031047603ac964834d025e2b72075c51100a103a6a238031818603a401880330112039c56e9437018d03a60618a1b0112031ca1e89de818f031c0748895047603aa063c0c7046a03ae95888c281d300c4019808900a24b0c46180e786620e6c073943d12224a6c83d83bb077a4df416a853b2a6203a2073c013284e247a061c50b00a10296287805181124a0c0284063891a04e2028c063001a030c0528c151832171c028825917ad030e0288bd7014a30541f7823501860c74167808708ca126c25186230d163032061c01114f601445eb80a5182a287411d80b1868e18b402e858a810708ec20a405d87de0032028c03100ba30640288025182901460418b350062014450e84790185014604180511669020e02e8c190062009460a95d90105017602e8c15014b152c031d3930185017602e805f8b8e003202ec03100ba018c2108235106e049402f89c114f5017602e8b35014a014450e40a580ba2cd401882ef002200d453d405d8062017405280b1014628741f393790187004453d40b1814a02c4018847301864cf407382a7204e0372073c0890d8a2874037860d05f6040a061c6010062033406182a90afe0cfc9db966c818741fc0d1935b03ad) (q (ReplayFast.packedGroup 6 0xb041a44337a616077219ac21728860822195c8350b150ca60f1813103850c9e172809b04b50a8e12d812b04950a2e0f1812b0385066e09592c9036904168c28eb281c324a402f825280cf141c02bc50500ae598403380570986134cb30802100be119c145849b02f22eb410440678042503c145405781c2012c02b84050036019c2829423020a0d3c148804b003614240cd9551056500e69e68038820b198c26984910a123e0a070c2a3020a019c3318011000a019c070885a820b019c33184d3020a10042b791aa820b134c0339563081e04142a38613274d0a8e151806685670c0427980c485630acc10b42a388ce563207ec867036d03ce0df82a30561019e283850500ce598418d40678022019c28381e301ca0f9c07e839f004215a401980f3042d03f603385070636070c24d83e70806527c1008867042d019e283850500ce0c6c2019661293e0c6c012801107ce0c9c07e8219037e0784a2a82b526150c9e18d80250022096412d824b04ba5154987802281fb009407286590936219c0ed868d25420c9c2f18e2f0cfd03ce11d858a80cf019c283831b08060974283831b0a0a5984012949f00ce0f9c24d81b510ce0782033c39b076e141c07285050636100c6a99423076639f413880f309260fac26280fd00ce0a3a190d48f0d32132a18dc0e50326008218bc2fd1ff90c5612d93d913e10c3e1928f250cb210dcac680e485b7078c17285e30bca0394171923682ff05fc16d82e5061e06dc101850d00d90c3e0558c83037d0b6e052817f836e01a410382db061e078c956817e862707b40bc430f836e01a405581bf277e096a16dc19105b60c360f68030801b108c006430b88520032183c42700190bf6215800c85eb10bc00642f3884a0032175c51b0aa106e628d81b8806314bc01842e78a6600c2171c44b00610b862278030835b06b401842d788a200c20d3c1a700610a6e270803084eb138c01841ed89b600c205ec2f50179053e777814e802f149c00b415b89ae51c2091c76102b502de208840a815f12a400640ab82460b9413a85e301560254a9340ab83c6527c09182e501d6090411f829b00d202bc01881ed072e008434082f1015600e414c858b046a02dc19581b6815f0e5c9f18627015d0a6e09180a505c909d609182e501d60a6c12041ed85c6078a091c12303c607b4179823f05ae07b409182f305c107b60f1827503da204417342d780de0a4c16b42e1847e0b840f1427583c609d40378293054a08fc16bd585045d0a6e16b81e284eb09d403485050062078c11684d105360b9e11f82e1ab4608ba13ac03103c614e49c180e504ea178c173427583c654d4175823e83db078c2f185e522d60392091c1e3293e0084156827501ca1e0432c85690bca361c2d48ecb2706183417081ed05ae048a179c25b293e0084179833500190bce2f19534815f02bc32c80e485df01a417782f18a6e14e40bf42ef85ca01a4176d09700190baea1f822e85370a94037829b086e14940c8838f07265014117429b85364d342bb83931d960392173c67d05c7196c11742dfa6fa08ba16dc06903c63c9c11742d7a05a08ba16ac00d2b12171c01042d3a8c20082119c23b282e178c11995a085a348dc07241bd81fa06f2166c06103b10b1e04a8ce8858b090c1038218858707c411183a103c90b06199833103cd0ac60df930b03c10a5e12d823b13e106662b480e4812b025415280eb052e066401c423da48208f214bc0eb29de039400688bf046a07144038020803300ec050846b005a006408982c6812b0a9404a923282e7128c0064095812a0a94052839302e653bc07280210ad208d414b82b10b150a5e01094ef01ca19642b482350b161a0433f82970a6e178c8b49261006215f48d9870e85770d1c0f142b98682283a04ad5d9054a02549138020812b003404a8031054a029407594ef01ca0e4c2de85690b02161c1f88013004250a40a8832b035d0a769ec8020833b081c0ce405b8736196c02d80f906620a7433f4089811256e2010c089004105a60448168806f022401b406f811201ba0a7c089029d069604481a4835702240d540bb811202ea03fc08900fd0ad6044836e818b0224062418181120602011c08900450476044811c827b022409e41f7811207da159c0890ca108de044823681cb022407242b181122b42155c08928f50a8e0448b148543022458c429f81123b3214cc0892b890a5e0448342852b022455e428d81120aea145c08923690a1e0449148850b02241f4427d8112107213dc08921f509e6044894684eb02243e7426981121eb2133c089163509960448b7c84c302245c7425f81122f4a12ec08915b1096e0448a6084b302245ad425581122fa2127c08917b5092e0448996849302244da42478112270a121c089129509060448a4c847f022451f422f811228e2116c08914dd08ae0448aba8447022457342218112285a10fc089144d086e0448a1e843302244fb4217811228a210ac0891849083e0448af8841702245c94209811230f2100c08917d907fe0448b4683fb022461441f381122c320f8c089181107be0448b2a83d702244f541e981122d120f3c089155107960448b2e83c7022454c41e18112278a0eec0891611076e044898883b302244bc41c3811227120dfc08913a106de044895c836b02244b841af8112) (ReplayFast.packedGroup 6 0x40fc2f180bb0aee126c34982a9279e05220acc0770042027c12092c9045502c60528077002a056404f8021016208ec155824102730c0c88b822e816301dc052809f01620b941208303057d02c603b80a5013e366c1a381250c5a02c412a8259019e02b4a1984f50c82017cacd85d8824f027c01081e30476049c20a41358c86056409a83890bbd04d600a8077014a025c01081350c8a0cbc19c8139015a134498d8162827304e404f4159802a01dc0528097013e008421b8159026a1914197833902b604e4056415b89a2056c0b1c25b052e0d1a0adc3f309da4c242314159886e025c0c88159249602b20acc01100ee064421b80a5012e027c0108525099e04e20a3c02d055259a42ef84970ed904e6a3082e504820c9c181805f0c2104d603b8015071a523c9a3412787e6141405641238022090204fc01503c2005410b8015002206fc06c8219013e048c01095150006087a091c015002206fc06c8085043103de92e802081b301dc04fc0d901d6005410b809701ee088406c809f043503de00a80d9279a086c07b827d02122eb410b4109834e061458181a70116071caba81d081ef005406c93cd043e078410d8097000e085c29c81a30cb64f9433e80e50bc615dc4cd897280e351bc03840f5819e02b206ed3cf1512522426e8311038d036600a82170432086c04b853926fa0782067c0150152033c10b40d78ace189419240ad802a0884008822d015a008411d80bc815b02b40728011045a216c11a80bda562088a056c0ad035207c432c80bd00ee05443bb8222815b00541108011045a07c404b80a5004a004c0108539015a519ca1640bd8026025c0f885392701010e02180bd01d6001a05ec06b007a1a440128021069600540358691004a0084021803d015a02f410b8219019f02140f040bd80d61a440128021017a4b240f940bd804a008404b942b004650c40e3830f0afa059a056c015012e08840f8942d065e18a440e838c808701ac01e8015012e06440218691004a008405680bd044207c4a168539212902f600a806b0d2200940108097017a3c6410b40bd8476421429c92b103e502b610d8013015308ec03d84148087064401e8015012e03ac02181fd042a083c009865b06621344a1386310a4a008c2b3843712de0db42ec85df0bc60aa41c48869022e0f241a880e4808703ac0d181910022005404b8043041207c426881690a4a008c21b896f06da465c2ef82a9071221a408b83c901ca0bec07380af0c21010e0758191012e072404b85390322010c111865b0cfa148c2f185e5086e0b4201ec011012e078c1168069007a01ac348809fa83e001a04bc1a7012d00f60088069045a078c01e804383223c640d3403d804a0084008822d012e134401e829909d100f6008806903c614e45ec822c801719fc1044007802a02b40e38007019e010c0e887bf268e002c138809f071a0e44084810b007a26e40b39197031e0ffc6c18288807b02a431d939d007902a63a0800b01ca036404891b702c1027e00586450c7e190c19c93f9007a049c1ff83fd2d4223ca021c0cf002a11149a34007802a071c04b81bb03a61efc02192bb000e032c04c80f50eda15f404f838d0722042c2ea8377023204e407280bd2a8e0a540d88d4d1dfd027e00a81d30f7e010c95d8007012e02643b683e101960bac0e8863f20665a848dd4007838e001c05483690682027a021c0150f7e07440e9809701ae0bac06583650752541c054895f10fe0d040ad815924be010c1e440d783a21efc0e981c701ae032c07b80f501ba042c3a080ad2bc20e0c3df81d1038e048c08889b90046046407291cb017a551a091c147232e33ec2ec85ad051d03760e981d10f7e035c07b80cb038e0e341e48643068205f40918cfa81af005405680dd01520da490083650c860d049fc815b03f60562056c2a707220e3c32195ba812f022c0e381d10f7e4fe40168391031a09d417385d709f603c2045c29b05ae0b9a02ac02101ca1f6c95f8197241100a61f9874c802b025c03b8029033e068c02a92672906467400a4055a4b2025c19c80ab065e00a403b80a523be09ac3624029832a025c05680970a0a00a404b80770f7e074492b808b06722992014c135012e01dc64580d701b207d4a6f92210f7e00a43b68055137204fc180963f051a058a014c0970f7e02940158029024617fca044135861a025c056c077238d025e04b81a7054a35dc035838f05c202542298690812f025c0568135054a4a541c786430726025493082150bc60c1209ac0971916008405682a5252a0e3c037864306720e4c11380ab060a0d2a056c19f03160c641528b17292e3a5c11382eb026a0f24819836d0159062e0ae818b19160d2c01041c98a7242140d4418b812e06440c595270bc63b7a0c5c09703220e4c0c5415d802202aa04bc09702ba0a9494a838f065e0ce41c981c905764ed4105409782ba067c152857701f63a5c04b951905950656152838e82bb0a940ae82c7012a4964a93838f065e17dc2fc819f05fe0aea0aecc8b02ba08040fe820906aa065415282b90c162bcc2f182fb002b0054a04415d854a028c035815d266e1a4408486f286af14e410a43558412129c0fe435185f60d3e073860c82bb01ac342809502b90d2e0fe8265010a083a1a1c34d2bf20b0219ed30b03e50cee03d80208583)))) (q (q (ReplayFast.packedGroup 6 0x49436b93cd12c246ec01b80ab0582141c011806b06320b3c02683c306cd00de09280670a0e00da04dc077000a01c401c846d07ce019c2838f070042027c2c640718072001428380670a1201c4040846d011731740eb408180ce141c01380330a0a3a1c4b0813f010202644de84ca8103009c23a81d303720b8a02ac02700a901c601393cd00bb0c0402ac27b1b5500e6002850509860154283806700720084038805d062901c6010933f2aa2039202ac50700ce001428284c30072008402a831500ba14240384073845e078c32d809c80e301cc0384055a846354c1d9850700ce1424013830104f63f7a002c509000900de01b8054800b0014008850700ce008c03f83b700ee0204045809b01520ab49e680ab1e0e01f4058860b0c220b0416c958f03560a2c0958557109209a429e80da8153141c0338021013f008c079823b00d244f40db409b8a0e019c002801100fe3ff4040808b00ee00849e6805501d208ec2b180f2812f0c641a1408b80ee4f3401089b100a90206283801100ce00cc03f8ffd1f0a009c040810b2025020608e8021056208ec0d283a103c501fe283806700fe009c28280a880ff141c180809e80e3022c0388d9b01fa096a039c02305460ad402e819b01f9012e02e9022800b1424025801f1f0a141c03380211ffa0c04024807300ba408c03f8033004e03ac00282ab0cc63efc072407f8a0e019c0108f8500e601748118ffd0602012421f8e8501024ccc08e82b51c764b2403f40818a0e019c010805d110101ce28380231ffa0c04024806700420a5c01982a3087e3a12025cf850a0e019c01085050a12008c7fe83010092012c811805d049e0a5c019913d0495012e62e840f1d0a012c6cc81771ec9019e284807300ce0a0c92e40678a0e02dc28292a300ce0a5401184c3049a01cc28380b70a0a4a8c0338295098613fc27e808119fe3a140698e7a810353ec18083b7004602047878d991a823d92040c153012e0bcc0698d811a42100404d876d0e0e125c031808101c9025e6c581771eb101ce28380b70a0a4a8c033829509863ff40398d6d01a63fb2039c07d0a0e008c05b85052546019c14a84c300e639b47fe8f3b02e23acca7d84fd1dfe073c0a98ffb1fda0a140d582a30a3a0bcc3a64067816e134c27a8507016e4a8c28285090046033c04b8067037a2fe204bc0251b46008c180813d0152394c0088096819f033c28484ff02da046c278925c819f142420487eb016e4a8c282850709a6033c27f816b231e00b42c982250121033e06595532846368c15940b789e64832058c1dd015b4c3c12340a9860204f479d409f875a09ec7ed409d83c60904093944102fd026e6c9851d1b2d025e15181730355022e10d8d9b00d101e6057855c80e3008c89e824280b7564c0104053ab0a568c149806e808b06440d3913b047d010e92e823508c20d6c93c403d83b204c40f2402b8ae20404a09837a800f00ac01e8077008600bc01e8077052a009c2b88097005602b400381912496421421b91e725260aa41c485e3008a0d5c10440458c16039c0c4811701c900f6013802f012e00ac056803d04c208ac0088241284e008c4dc826304b2035404d8fb1013a119201ec097005602b401e802f09a201140ee805b06a501160138571013e0c0c92e823504ae091415b82930572177ca40920c807b009c0f980110612078a017c025004d00ae013839f00e2009c0158077073e001c04b85710346134c53487eb028d00ae92d8027073e14143484027813e005401080b1005e01e40138097002200ac92d8691007a0114a318068808b0534a31945d03c6096c29c93390aae10dc22b958d0332162a01ec02104760a5c0f180690a7205cc2ab402b8022025c058809f004202b405480450056162c11d803c805718b406b802a808b02b40088079005e008414c83f3019e0962015c1e304760aea013c015005e004405880530aee01e404f8021012e009c197863f02c6022c348925b015a00f401580a907e608ec0228324811715dc2fa85ae804f01e404b80270232014e07280790042004404b8027011602b4268802b0cb24ca40548f19065e014a054c0b10042027c0548068805700bc01081e301ea082a013c027005604d2045c0b10042027c05b808b00d102de8229460811700bc04b81e3024e45a2041d46105c901e60588043005e02c4035869109a601e430980dc80f344043498afb09ba298a02ac04900f100be0588011005e03ac02184d300aa01e617781e280ab0b4c04f402f8022027c010802f00ba0974964825a805f0154058802f279a0044034825b05ca04240f18539264500be01780b10a3101560108083013d00be05883b7037605bc1b6850928aa010c02a801f005e050c03c80c5016e0a54261828d09fa3d4c810912f1b01015605885090086022ca2a809f027215f40568007007a064492584370bbe0a4c1c4810f00a904e605885090086022c0b38027026b15fc0a3408b834e022c0e387bf02cd049e117839b048102ee02f89b08163027c0108015014a01dc058820b041202ec100801103c602a40f882d504660cd407240bb8162004409340b1802202ec09a80b08177004401080a5013e056405d80ad015204e417240bb814a0564010809f0176056c96481dc82b70b54a0b82330bca039205dc09f05ca0b540e6941701ca) (q (ReplayFast.packedGroup 6 0x96012804d043201640a8404d804a004412083e7009a00bc133804f21f10136008802504820ab40a881db20160024133402587ce0044026802f004a0794116805d00b6088202ec06103e1016e0f2805b029e165a012c04d00f600940104059a93e0cea027c2350476165c010404d80ba019c02c83e700e20044039804f00f600842cb8235202e0024098804c809f0024027404d838607640268333018d01ce0db817f040e14dc2ac405980b2019a038c01100d2022483a80090421019e02e801103e206bc11690d30012079202ec011002e02ac02e81f103ca434c0d7405d802e0044055805d00ce00f408381d880cf004405590750022019c055405d802e0044055805d20ea019e030803880bb084402cd5150675015e0f88223287e004a02ac5370619013e0f582190436085c1628ea4809b43e401e834c8097017caf1403b83ce076477081e48003166c2cf8d7300020bdc6864037806e034c1858d6c806f0c5c6b8402d801a04ec6b4402b83ba08dc854401daaae005a00cc279261608aa00bc00f012a0054152952724b20d0400b8019019605ec18e928a8033549c2fb8695064600ac7da4017854a040c164400f809a523c00b800f01ca17f438580fa802f0154026948f002a007400c82a5004200dc2b1928b046a013c01d859527f200b494a88870bfa044c17c80e50bba421c235801729fa02ac677824703ba3b840d440178506005a01bc055009a1a641c9801500320a9400887110156190c2ed85e3006e19fc02581f080ab013400a8019054a1b147da9483133a07d4140827f022a0312026c015054a4d34a93838b092e015400fc2a507160cfc1a09527269a125c1c7802b009a06b400f80a113f9007e053801f0ed90136152838b0682549c9a68497071e03ecabc905b05c64a2a015c2a507160d041c7805926990066152802b0c860d042ef804d071e015c00c80598196024cabc82d727f1015e15286430bb63a5c02ac6c51f6a09cc4f3905a809b0a9401586430bb63a5c2ef948f239600643628fb504e6279a00cc019047900ae152888724b22674066948305f24a2c7da85dd0033112400c401d838a00440558471003a18fc015404b82620cf201bc037048d00ce02c811b02d90026003800500660024025807700aa5454026802080ab5454010800503c206d49788222809b0d14198804d010a085c01c931e809b0d1410c8279263d012e00480eb000a00cc1a2804b030206d4107822b033a0782025c033000a0cc402582a1285a0c24010404ba61600ca021c4d101ae18c2004c00903ba0014019829f2615002601980090086078410b80030431010e0198345000a010c01c833c808700140198009006e012c021800504464bc40104043868a0604762822b0606010a025c345000a000c13c930a8087216c07285e5069d00de0e181b50006076a004c037001200cc1a68235047603da004c033000a0a84002807701120d1414381810072196c021867d0cfe14e41c980088093097c098824a80130db4057860b0c1e0bec1e5800900be0082021c0050bc6179407280430042017c010823b26f21624146862b246e10dc99c82e2808715dc949818907c639f40a44039865207c201bc1e1000a00cc150930a8067004401980732c36078c117865b0cfe0e4c01980730d1a452a019c03300e600140db81bf03c600dc034822f0cb600e404d85568073081401181e305ca155429c804305b600e4433825a808719fc30783931f3d00e617282db0532096c0218020806f01dc039403380e601dc034807905c9009e16f81e2800b141c03385050a1200e401b8033004e4f3409e8005045e078c99a8240800b1424283803900664f341808067000a0c6c19c814129f900ce01c85070a1214140248033279a04f418083ad04f63cca024c0390a0e019c002831b2aa2141c2848067000a0c6c331802109a60c041d6827b01863dcc2c28fd500ae01fc1858fd6806f00e428385090046141403380050636198c01084d3006e00cc01393cd06020eb413d80c31ee608ec10d9081043100de01c8509009203ac01b40498a0e00e428480670042001418d84d328c21aec02440398a0e019c02584d30042001402f80110071012e002850700ce008402f81dd00220b942848023006602b2024c01101e500e6041821e800b141c01c804b009202ac002823500ce26c4010404b8a0e142428280390066017201cc5050a12141c025803901d60c02025c0670a0e008c01c808f00aa0f5a01cc0110a12141c00280670042134c01c8b99044a012c1f38e8700ea013404f809b0fb654fc072404d87ce00140408ffd05063664183902a809700140338507046a01c201cc0670a0e001401084c3052a1fec025850700ce0c540104005807201dc283809d00660044055804d000a142401180a9050a0cda054c0af03564c2c107409d8a0e0014026803900ee027404fc21f015e086a04ec0670022141c002804d007201dc14e809b80d202bc1724039809a141c01c404d8a120132038c58d00410136026868d000a126c6d0404d80ce141c02680270a0a141c02ec06707ad0136283805c806f141c180827b075a141401b40058022001201bc13d1e65001601b8507000a00e6282869100d500162838071006e00e40028067097614241eb40378a12141c01c8071021a001404d85051d0e) (ReplayFast.packedGroup 6 0x1e09b8006811300645554087803202d2042c0191099020e00c87ba81034224003407f8032248a03cceef000d01de00c8a0880eb198400340738cbe001a038c01916f101be00c815080cf00645ac406580320eb2030c0191705017600c8b7680b700641964059803223aa02bc01910ed015600c88ee80a70064474404f80322922026c0191495012600c88ec808f00645c0404580322e22021c01913e9010600c8b7a807f00645c8403d80322e1a01dc01916fd00e63398006806b001c28780070a163cec01c8019000e004401a806d007639b40028ffd265a1a1410e80e101ce215c42d82352562037a01cc03b019200e201dcfed00223ff401b82f3008e3f9c27980ed02ae044c01f4035806a00e60048d6c806b004401a81051cda05bc00280d102ad00d600c800700223cec0b780311cda0014285800f00fa081410681d703f100c60888005270900ae0578bea8047001c7778022804b004c00784ee804700440028023037601a4009802b004a0f9c06a949f144200646138b7f06064b746418cd900890096003801300d24e1c012402b800e0064009802300d2309c60f807b00be4e1c2c68931046a08ec51083731fd6102c01a815f0421008e03489b7000a008c0988e2c804b143c4984023804a008c5708019000e004401281511dde143c285801301be2b9498189dd04a208c2012c02500562474017c50f000d00ae0038165003248e40a84025803205441019335004900a60579274804b05bc01240278a16001a011c00702ca001c011850f004b0044538889326162ba2011c011004600640a88207266a009200ac019043a0052012c01902a2081c5728a2f0426434c1de89dd077e2a7c1c982fb054a0302011c011004600640038151040e4cd451789dd0a1e037c0ce402380320544103855d000e126c18f402180f63efa00fc8bb05d1007629c81ec80334e240034017800e198429b8502801f02e4034400d801a052c17a830b1af900360078d85001a363a007c13b05fa4072005c0371ad2002601b80091fe100060058013025e00040078040800300440058013025e005461080d10002002c5bd8c2702ea4a6c57b40158022094c00c400b8016064c00a801717f500660ab8e52802f497411a9438802b004400580150082094c0688001800200dc6b44001800235a200ac12f001f0704277400b97fe2e241068041029649d2004c14b1fd9001e002800f00120044003823f0016078c029822e801f0574003c019002a007c0f5800f0632005c108800b03ca001c0ec803d03fe007411a8f07010e072c102802306da0f241c98ecb00a9007e00b8007003e004c1248ee1041d007e0038009068a002c30082a5004200e40fb806f0cb619f433f82f10726012400f84a726023ed2010c00f012e002200cc2ad0012006200ec01503ca001c76081d880330054003803a802f01dc0074015866600541a48007001e01dc0444015800e0d1400a803920e900562a98377002a0b0c02b8223009e443200ac00b000e402c02981b4800f001ca4f8007002a005c0f281ff001e01dc108800b004200640f7801d0aae14dc0148539086e0c4a00cc007002a005c0f2800f063219d411a8065286a008a00bc00708f2001c0058601001e01dca4f802106320ab41db805f0a320064146840b052a130c308836d04723d4c0778701097a0f22003c00f002e0d7c00b854b21f2002c0038017042207fc0578557175a14dc0f681790ae20b8c959401d8422129c0f74017802e006600580bb0041005e010823b0016012c110400b801603ac007400b801e00440d482e5001601dc10a82ad04120774198865b008607b400b81e901b2007411a802a802f443c01895b280170044172800903d20ccc005802105560d1a005c00903d20774104865b074256141bc800a801f009400b8353003200bc0128017053e41d400781e880330094017801706a60a7c83a800903d1005e0138345005e006400b804d004e00bc02c8ec1038501660178017004e000c0fb834c802f01340178027046a005c0048235068a01648058e7503d60f9c2cb81a480b3070c0ec95690485005e013802f002e016416681c280b3009c02681311c4e0f9c2cb833a808b43e49588044809b016411a804d004e00bc0d78025001e088410980f680b302f4013404d804e0d140f2804d03e1009e0918011005e05fc29b802680ab039490d8021009701ec025404d82a200bc0d790d3045901160ef834d056e0af409982dd01c602341d287130d5d00be003827b008a24ac0174045805e00940f4826703ce000c0ff402f805e001c008823e805f00440558241045e0094172839525ba06fa012c011009a029401281e300d20164017823f045e50fc9be804500a901660398068804b009487c802506ee09ec02c804d014a44348ec9075077a0eec157821704360784a1f91c92535009602680a5004a016c01781e504224e1c02e405b80b20024012806103c9016602680a5004a005c02c938700b6017410840619cea076202ec1ff03ce09ec9be902d26164a6c07c9117077a14ec09481a080b7013400b827b0915016600b804d00ba0792026c0592a2a00840088241009a099c105802504f64764149832b2a2a008411a823b2466086202cc22b041601341338265074250fc8e8804fab6607b4018c1910a6e00c2026c0170011))) (q (ReplayFast.packedGroup 5 0x1e40138005005e00640158263003600340078017003a2e6c13985a706c600dc1ba401d851e02140b04017a31a09dc36a8160801f00040028019005e165ca74875304e20334aa9400d800209440aa8752800719640178003000f000403c85e501ce400c36a949f0ae2018c041948a800700bc03c80270006232c57b801727a1000e1cd800300220074034400380f200bc002937d002e004ca13892c800300bc000807501020034003802700060124029805900aa02bc66b400380020034002802700ea02040078003125a005c9be400380ea0204000801100da00340028003001f231c460804b119500060138075010200140078001013a004a000c001041a003400b8558801f0004006865b0736003c00ec0170d01003e0088027000a003a000c0750102009c002800700de0004038805d00420102000c00500de009c00680750102001c00e8017003e0bb4000804500c24f642b48043263a00fc033401f85da005200ec011013e013417882ec801f01a4007930a801b00f400680270046011c00e8029186500760138047005600740068023007a08340b7801f000a013c01f807f13ca2ba403d920880ff4b24a138a18807f001401f404f800a00440ab88931ca500ae01184c3005600d201fc0270022023a01ec03f007a011e03a8080807f00bc49c403d805e250c002804b1239007e00e8011151a064c2b48011000a29c403d8586803b0074003802f127d00760038011185e2a4c002801d180500360038011000a01d4017806f0102003402780470092007603d9386801b0014037803d004200fa003c01d004e001c2cc800d0986027c01a8173015e007c03380f915ad0036002807f0022023424d8093005e003404c808b21250036017849b000e004400695ef1392554ca748c5d014209bc044400d805e126c23b807d00190286008828f052209b40d9409381464e8ca5883db17a2075a046c07f004e0044046802f011d02360138007006a0d8c03f801100b600bc068828f052209b44b3405b81fe016a03fc01d000e009c0508015004e001c0028035012600bc02fc011011a01fc02f8914814302bc00ac011000a00bc00a405f80be3f7a04fc011098602fc01a401d805e007204ecaf700962bd200ec005004e008c0088069000e0274007801c813b004c0088e2d00d1023e05189852a22061a046c01102ae39c40468e52803b014c46280031259005e00e801680ff224c06f839b00fe023c096806e813701140578070812f3f8caa98d68812b01a40578a8e8123048408f8090803f00ac0114019848a007a000c0190001024e00c8320811f00640fc408d80320382019c0190065) (q (ReplayFast.packedGroup 4 0x40178009004e001ca7d80052376074402f8014800f000427c802f004e0034005896106c605b408d800700b60514728400b80160036000818329f600440188005004e01f40e78009002a00340de8035015e2cfc0088069002621f4a13896c801b00040c1805e801307d40198064800f094442d8ba4800700dc01a802d0012025a000c0010006216c0074003800200bc03c802704a20034001803506c606f402d8e5080070034001802f00f2009c04d8019002e001c057803a802f08d4001800500de01e4008943500990036000800300ea00140378027005e01e4008856f26860f9c006826301e2024400b80350032009405793870099006602980af00a9005e008846d037a07441148b3f00ad003603c8050800700140068003002e00042b7859107ce216c11a8073004e01e4008802f00a2098c04884df003202bc01a8467175a0b9a00cc069004a564200bc0010006216c122856f031201e4013801500a2045c9b28262801b009c0008003001a00442b7859107ce01e40118017015e301c54b802f016613ba00bc00300e600042b7802700f200ac131809101e2008c2c8803508da07542ae802f00ed003603c946f0055000e0018005005e003c11a8011004e01e400688c915c650d451b400d80224ac40348087012a1572001c0030002) (ReplayFast.packedGroup 0 0x358039008e00bc013800d0002032c4b080028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35521 : (runProg 6 (evenMask 217) (s35521,get4 s35521 0) p35521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h99 h100 h107 h108 h110 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4439,(R Z7767 u28 28),(R u1 Z3 1)⟩,⟨Z769,(R Z5253 u100 100),Z769,Z769⟩,⟨Z1746,Z5781,Z1746,Z1746⟩,⟨Z2878,(R Z6972 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4746,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),Z5398,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),Z6202,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7161 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4846 u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1196,(R Z5497 u91 91),Z1196,Z1196⟩,⟨(R u107 Z2234 107),Z6745,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3517,Z7362,Z3517,Z3517⟩⟩,⟨⟨Z580,Z4983,Z580,Z580⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5638,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2560,Z6858,Z2560,Z2560⟩,⟨Z4030,(R Z7549 u99 99),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4506 u100 100),Z7809,(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R Z5297 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),Z5844,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2928 u118 118),Z7003,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z292,Z4785,Z292,Z292⟩,⟨Z1054,(R Z5423 u91 91),Z1054,Z1054⟩,⟨Z2038,(R Z6394 u116 116),Z2038,Z2038⟩,⟨Z3326,(R Z7201 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),Z4877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R Z5526 u100 100),Z1223,Z1223⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6774,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3645,(R Z7422 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z629,Z5019,Z629,Z629⟩,⟨Z1566,(R Z5665 u100 100),Z1566,Z1566⟩,⟨Z2626,Z6885,Z2626,Z2626⟩,⟨Z4095,(R Z7605 u99 99),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z891 84),(R Z5340 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1898,Z5958,Z1898,Z1898⟩,⟨(R u121 Z2961 121),Z7040,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4803 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R (R Z5444 u91 91) u100 100),Z1105,Z1105⟩,⟨Z2076,Z6570,Z2076,Z2076⟩,⟨Z3386,(R Z7265 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z476,Z4901,Z476,Z476⟩,⟨(R u121 Z1280 121),Z5579,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2423 u43 43),Z6798,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3756,(R (R Z7452 u28 28) u80 80),Z3756,Z3756⟩⟩,⟨⟨Z657,(R Z5050 u127 127),Z657,Z657⟩,⟨Z1637,(R Z5699 u100 100),Z1637,Z1637⟩,⟨Z2672,(R Z6907 u28 28),Z2672,Z2672⟩,⟨Z4247,(R (R Z7671 u99 99) u116 116),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4691 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z5371,Z915,Z915⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6046,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7100 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4825 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5467 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6720,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R (R Z7300 u80 80) u99 99),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u43 43),(R Z4952 u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5610,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u108 Z2486 108),Z6834,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3955,(R Z7478 u80 80),Z3955,Z3955⟩⟩,⟨⟨(R u7 Z714 7),(R Z5215 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6931,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨(R Z4343 u91 91),(R Z7740 u28 28),(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4459,(R Z7774 u116 116),(R u1 Z7 1)⟩,⟨Z775,Z5261,Z775,Z775⟩,⟨Z1758,(R Z5788 u127 127),Z1758,Z1758⟩,⟨Z2897,(R Z6980 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z267,Z4768,Z267,Z267⟩,⟨(R (R u84 Z1018 84) u116 116),Z5405,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1995 7),Z6246,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3303 126),(R Z7172 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4852,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1205 u20 20),(R Z5506 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6751,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3545,(R (R Z7381 u99 99) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u108 Z587 108),Z4989,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1490,Z5644,Z1490,Z1490⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6863 u99 99),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4043,(R Z7578 u28 28),Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4527,(R (R Z7821 u99 99) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z5312 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R Z5852 u127 127),Z1824,Z1824⟩,⟨(R u57 Z2941 57),(R Z7014 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4789,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u117 Z1067 117),(R Z5429 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,(R Z6486 u116 116),Z2047,Z2047⟩,⟨Z3355,(R Z7225 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z450,Z4883,Z450,Z450⟩,⟨(R u84 Z1227 84),Z5532,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2336,(R Z6781 u80 80),Z2336,Z2336⟩,⟨Z3661,(R (R Z7434 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨Z637,Z5031,Z637,Z637⟩,⟨Z1582,(R Z5670 u100 100),Z1582,Z1582⟩,⟨(R Z2635 u179 179),Z6889,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4103,(R (R Z7616 u99 99) u116 116),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4650,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z5347,Z897,Z897⟩,⟨(R u117 Z1903 117),Z5978,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7051 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4808 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5449 u91 91) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2080,(R Z6622 u116 116),Z2080,Z2080⟩,⟨Z3413,(R Z7273 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z482,Z4927,Z482,Z482⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5587 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2428 107),Z6807,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3800,(R Z7456 u80 80),Z3800,Z3800⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5197,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5706 u100 100) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2680,Z6916,Z2680,Z2680⟩,⟨Z4263,(R Z7698 u99 99),Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z942 u20 20),Z5376,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,(R Z6074 u99 99),Z1954,Z1954⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7126 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z339 7),Z4831,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z5472 u91 91) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6725,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3470,(R Z7322 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u107 Z526 107),(R Z4956 u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1434 84),Z5615,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2509 57),(R (R Z6841 u28 28) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3998,(R (R Z7488 u80 80) u116 116),Z3998,Z3998⟩⟩,⟨⟨(R u7 Z722 7),(R Z5223 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1713,Z5750,Z1713,Z1713⟩,⟨Z2833,(R Z6938 u80 80),Z2833,Z2833⟩,⟨Z4371,(R Z7745 u28 28),Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4474 u100 100),(R Z7781 u99 99),(R u1 Z15 1)⟩,⟨Z779,Z5266,Z779,Z779⟩,⟨(R Z1762 u100 100),Z5823,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z6992 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z271,Z4773,Z271,Z271⟩,⟨(R (R u84 Z1022 84) u116 116),Z5410,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2012 71),(R (R Z6322 u80 80) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3315 u127 127),Z7179,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z5511,Z1212,Z1212⟩,⟨(R u108 Z2280 108),Z6759,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3550,Z7391,Z3550,Z3550⟩⟩,⟨⟨Z599,(R Z4996 u100 100),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5651 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6868 u99 99),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z4059,(R Z7591 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4547,(R (R Z7832 u99 99) u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5319 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5860,Z1831,Z1831⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7021 u99 99),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z304 7),Z4794,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R Z5433 u91 91),Z1079,Z1079⟩,⟨Z2054,(R Z6526 u116 116),Z2054,Z2054⟩,⟨Z3373,(R Z7251 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z459,(R Z4888 u127 127),Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5550 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6785 u80 80),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3690,(R Z7443 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R Z646 u69 69),Z5037,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1603 u127 127),(R (R Z5686 u100 100) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2661 u116 116),Z6893,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4119 u127 127),(R Z7636 u99 99),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),(R Z5356 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1914 117),Z5998,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3018,(R Z7061 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z327 71),Z4813,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R Z5454 u91 91),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6666 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,(R Z7285 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z486,(R Z4940 u100 100),Z486,Z486⟩,⟨Z1317,(R Z5596 u100 100),Z1317,Z1317⟩,⟨(R Z2451 u127 127),(R Z6811 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3825,(R (R Z7461 u80 80) u99 99),Z3825,Z3825⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5206,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5714,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u117 Z2757 117),(R Z6922 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z4306,(R Z7713 u99 99),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4734,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z969 u91 91),(R Z5381 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1972 u110 110),Z6118,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u108 Z3107 108),(R (R Z7135 u28 28) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z343 7),Z4836,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5486 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2164 108),Z6732,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3489,Z7338,Z3489,Z3489⟩⟩,⟨⟨Z547,(R Z4964 u91 91),Z547,Z547⟩,⟨Z1439,Z5629,Z1439,Z1439⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z4007,(R Z7520 u116 116),Z4007,Z4007⟩⟩,⟨⟨(R u71 Z745 71),Z5236,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R Z5767 u127 127),Z1726,Z1726⟩,⟨(R Z2848 u53 53),(R Z6943 u80 80),(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨Z4391,(R (R (R Z7752 u28 28) u99 99) u116 116),Z4391,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4491 u100 100),(R Z7798 u99 99),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z5276 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),Z5835,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2924,(R (R Z6999 u28 28) u116 116),Z2924,Z2924⟩⟩,⟨⟨Z288,Z4778,Z288,Z288⟩,⟨(R Z1046 u53 53),(R Z5417 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2023 71),Z6358,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,(R (R Z7195 u80 80) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),Z4865,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z5516,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6766,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3633,(R (R Z7409 u80 80) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z624,Z5013,Z624,Z624⟩,⟨Z1558,(R Z5658 u100 100),Z1558,Z1558⟩,⟨Z2613,(R Z6876 u116 116),Z2613,Z2613⟩,⟨(R Z4075 u100 100),(R Z7596 u28 28),(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4583,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,(R Z5325 u91 91),Z873,Z873⟩,⟨Z1893,(R Z5867 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2953 121),Z7026,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4799 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5438 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2064,(R Z6550 u28 28),Z2064,Z2064⟩,⟨Z3380,(R Z7256 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z467,(R Z4893 u127 127),Z467,Z467⟩,⟨(R u121 Z1268 121),Z5570,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2404,(R (R Z6791 u80 80) u116 116),Z2404,Z2404⟩,⟨Z3750,(R (R Z7447 u28 28) u80 80),Z3750,Z3750⟩⟩,⟨⟨(R Z651 u69 69),Z5044,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1614,(R Z5693 u100 100),Z1614,Z1614⟩,⟨Z2667,Z6898,Z2667,Z2667⟩,⟨Z4227,Z7654,Z4227,Z4227⟩⟩⟩,⟨⟨⟨Z87,(R Z4671 u127 127),Z87,Z87⟩,⟨Z907,(R Z5361 u100 100),Z907,Z907⟩,⟨Z1928,(R Z6022 u116 116),Z1928,Z1928⟩,⟨(R u57 Z3029 57),(R (R Z7075 u80 80) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4820,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5462 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6714,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,(R Z7295 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z490,Z4947,Z490,Z490⟩,⟨(R Z1337 u94 94),Z5605,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6817,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3895,(R (R Z7469 u80 80) u99 99),Z3895,Z3895⟩⟩,⟨⟨Z705,(R (R Z5210 u91 91) u100 100),Z705,Z705⟩,⟨(R u1 Z1672 1),Z5732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6926,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨(R Z4319 u91 91),(R Z7735 u28 28),(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4739 u100 100),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1001 84),Z5394,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,(R Z6142 u99 99),Z1977,Z1977⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R Z7152 u99 99),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4841 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z5492 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6740,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3501,(R Z7353 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4977,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z1461,Z5633,Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6851,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4019,(R (R Z7529 u28 28) u116 116),Z4019,Z4019⟩⟩,⟨⟨(R u71 Z751 71),(R Z5246 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1736,Z5774,Z1736,Z1736⟩,⟨(R u117 Z2855 117),(R Z6961 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩,⟨(R Z4419 u127 127),(R Z7758 u28 28),(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4443,(R (R Z7768 u28 28) u116 116),(R u1 Z4 1)⟩,⟨Z770,(R Z5256 u100 100),Z770,Z770⟩,⟨Z1755,(R Z5782 u127 127),Z1755,Z1755⟩,⟨Z2884,Z6973,Z2884,Z2884⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4748,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),Z5400,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),(R Z6206 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7164,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z387,(R Z4847 u100 100),Z387,Z387⟩,⟨Z1197,(R (R Z5498 u91 91) u127 127),Z1197,Z1197⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6746 u116 116),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3519,Z7365,Z3519,Z3519⟩⟩,⟨⟨(R u108 Z581 108),Z4985,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1484,Z5640,Z1484,Z1484⟩,⟨Z2563,Z6860,Z2563,Z2563⟩,⟨Z4031,(R (R Z7550 u99 99) u116 116),Z4031,Z4031⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4510 u100 100) u127 127),(R Z7810 u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5845,Z1819,Z1819⟩,⟨(R (R Z2930 u116 116) u118 118),Z7004,(R (R Z2930 u116 116) u118 118),(R (R Z2930 u116 116) u118 118)⟩⟩,⟨⟨Z293,Z4786,Z293,Z293⟩,⟨(R u117 Z1056 117),(R Z5424 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2041,(R Z6410 u28 28),Z2041,Z2041⟩,⟨Z3351,(R Z7217 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z436,Z4878,Z436,Z436⟩,⟨Z1224,(R Z5529 u100 100),Z1224,Z1224⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6777 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3647,(R Z7425 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z631,(R Z5020 u127 127),Z631,Z631⟩,⟨Z1571,(R Z5666 u100 100),Z1571,Z1571⟩,⟨Z2629,(R Z6886 u80 80),Z2629,Z2629⟩,⟨Z4098,(R Z7610 u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4643,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),Z5342,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1899,Z5962,Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R Z7043 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4805 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R (R Z5446 u91 91) u100 100),Z1108,Z1108⟩,⟨(R Z2077 u100 100),Z6582,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3388,Z7267,Z3388,Z3388⟩⟩,⟨⟨Z477,(R Z4902 u127 127),Z477,Z477⟩,⟨(R Z1282 u91 91),(R Z5580 u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2425,(R Z6799 u99 99),Z2425,Z2425⟩,⟨Z3757,(R Z7453 u80 80),Z3757,Z3757⟩⟩,⟨⟨Z663,Z5054,Z663,Z663⟩,⟨Z1639,(R Z5700 u100 100),Z1639,Z1639⟩,⟨Z2674,Z6908,Z2674,Z2674⟩,⟨(R Z4251 u127 127),(R (R Z7690 u28 28) u99 99),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4699,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z5372 u127 127),Z928,Z928⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6054,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7105 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4826 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5468 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z6721 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,(R Z7301 u80 80),Z3447,Z3447⟩⟩,⟨⟨(R Z518 u43 43),(R Z4953 u91 91),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5611,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u108 Z2497 108),(R Z6837 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3967,(R Z7480 u80 80),Z3967,Z3967⟩⟩,⟨⟨(R u7 Z716 7),(R Z5220 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R Z5742 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z6935 u80 80),Z2825,Z2825⟩,⟨(R Z4359 u91 91),(R (R Z7741 u28 28) u99 99),(R Z4359 u91 91),(R Z4359 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4463,(R Z7776 u99 99),(R u1 Z12 1)⟩,⟨Z776,Z5262,Z776,Z776⟩,⟨(R Z1759 u100 100),Z5817,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6985 u99 99),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z268,(R Z4769 u91 91),Z268,Z268⟩,⟨(R (R u84 Z1019 84) u116 116),Z5406,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6266 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3304 126),(R Z7173 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4853,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R (R Z5507 u91 91) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6754 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3546,Z7383,Z3546,Z3546⟩⟩,⟨⟨(R u108 Z588 108),(R Z4990 u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5645,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6864 u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4046 u127 127),(R Z7588 u28 28),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4530,(R (R Z7825 u99 99) u116 116),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z5315 u91 91) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5854,Z1825,Z1825⟩,⟨(R u57 Z2945 57),(R Z7016 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u69 69),Z4791,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z5430 u91 91) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2048,(R Z6494 u28 28),Z2048,Z2048⟩,⟨Z3357,Z7229,Z3357,Z3357⟩⟩,⟨⟨Z452,Z4884,Z452,Z452⟩,⟨Z1228,Z5540,Z1228,Z1228⟩,⟨Z2339,(R Z6782 u80 80),Z2339,Z2339⟩,⟨Z3663,(R (R Z7437 u80 80) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z638,Z5033,Z638,Z638⟩,⟨(R Z1600 u91 91),(R (R Z5671 u100 100) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2652,Z6890,Z2652,Z2652⟩,⟨Z4111,Z7626,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z899,Z5349,Z899,Z899⟩,⟨(R u117 Z1905 117),Z5986,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4810 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5451 u91 91) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2081 u100 100),(R Z6634 u99 99),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3415,(R Z7275 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z483,Z4935,Z483,Z483⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5588 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2431,(R Z6808 u28 28),Z2431,Z2431⟩,⟨Z3821,(R Z7458 u80 80),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5198,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1654 u94 94),(R (R Z5707 u100 100) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2683,Z6919,Z2683,Z2683⟩,⟨(R Z4266 u100 100),Z7699,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨Z141,Z4723,Z141,Z141⟩,⟨Z943,Z5377,Z943,Z943⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7128 u28 28),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z340 7),Z4832,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5481 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6726,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3471,(R Z7333 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u107 Z532 107),(R Z4958 u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1435 84),(R Z5616 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2515 57),(R Z6842 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3999,(R Z7491 u28 28),Z3999,Z3999⟩⟩,⟨⟨(R u7 Z723 7),Z5233,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,(R Z5751 u127 127),Z1718,Z1718⟩,⟨Z2834,(R (R Z6939 u80 80) u99 99),Z2834,Z2834⟩,⟨(R Z4374 u100 100),(R (R Z7746 u28 28) u116 116),(R Z4374 u100 100),(R Z4374 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4486 u100 100),(R Z7789 u116 116),(R u1 Z16 1)⟩,⟨Z780,(R Z5267 u127 127),Z780,Z780⟩,⟨Z1763,Z5825,Z1763,Z1763⟩,⟨Z2912,(R Z6995 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z285,Z4774,Z285,Z285⟩,⟨Z1023,(R Z5411 u127 127),Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z6330 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z7182,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),Z4861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5513,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2281 108),(R Z6762 u116 116),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3606,Z7396,Z3606,Z3606⟩⟩,⟨⟨Z609,(R Z5000 u100 100),Z609,Z609⟩,⟨Z1553,(R Z5652 u127 127),Z1553,Z1553⟩,⟨(R (R Z2608 u116 116) u118 118),Z6869,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨(R Z4063 u91 91),(R Z7592 u28 28),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4551 u127 127),(R Z7846 u116 116),(R u1 Z37 1)⟩,⟨Z859,(R Z5320 u91 91),Z859,Z859⟩,⟨Z1834,(R Z5861 u127 127),Z1834,Z1834⟩,⟨(R u121 Z2949 121),Z7022,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4796,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R Z5435 u91 91),Z1082,Z1082⟩,⟨Z2055,(R Z6538 u28 28),Z2055,Z2055⟩,⟨Z3375,(R Z7252 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z460,Z4889,Z460,Z460⟩,⟨(R u57 Z1242 57),Z5563,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6786 u80 80) u99 99),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3691,(R (R Z7444 u28 28) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R Z647 u69 69),Z5039,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5687 u100 100),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6894 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z4199,(R Z7641 u116 116),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),(R Z5357 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1919 u69 69),(R Z6002 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z3019 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4814 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5457 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6682 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3425,Z7286,Z3425,Z3425⟩⟩,⟨⟨Z487,Z4944,Z487,Z487⟩,⟨Z1322,(R (R Z5597 u100 100) u127 127),Z1322,Z1322⟩,⟨Z2454,Z6812,Z2454,Z2454⟩,⟨Z3854,(R Z7463 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5207 u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R u117 Z2758 117),Z6923,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z4307,(R (R Z7716 u99 99) u116 116),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4735,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z997 84),Z5390,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6126,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u108 Z3116 108),(R Z7143 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4837 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R (R Z5487 u91 91) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2177 108),(R Z6733 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3491,Z7340,Z3491,Z3491⟩⟩,⟨⟨Z548,(R (R Z4965 u91 91) u127 127),Z548,Z548⟩,⟨(R u84 Z1440 84),Z5630,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2541 121),(R Z6847 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4010,(R Z7522 u28 28),Z4010,Z4010⟩⟩,⟨⟨(R u71 Z746 71),Z5237,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z5768,Z1729,Z1729⟩,⟨Z2850,(R (R Z6944 u80 80) u116 116),Z2850,Z2850⟩,⟨Z4403,(R (R Z7753 u28 28) u99 99),Z4403,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4494 u100 100),(R Z7800 u99 99),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5285,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z5837 u127 127),Z1788,Z1788⟩,⟨(R (R Z2925 u116 116) u118 118),(R Z7000 u28 28),(R (R Z2925 u116 116) u118 118),(R (R Z2925 u116 116) u118 118)⟩⟩,⟨⟨Z289,Z4782,Z289,Z289⟩,⟨(R Z1049 u53 53),(R (R Z5419 u91 91) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2030,(R Z6362 u28 28),Z2030,Z2030⟩,⟨Z3322,(R Z7196 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),Z4866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5519,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,(R Z6769 u28 28),Z2295,Z2295⟩,⟨Z3635,(R (R Z7413 u28 28) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z625,Z5015,Z625,Z625⟩,⟨Z1560,(R Z5660 u100 100),Z1560,Z1560⟩,⟨Z2619,(R Z6881 u116 116),Z2619,Z2619⟩,⟨Z4079,(R Z7598 u99 99),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4587 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R (R Z5326 u91 91) u127 127),Z882,Z882⟩,⟨(R Z1894 u53 53),(R Z5868 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2955 121),(R Z7029 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4800 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5441 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2070,(R Z6558 u28 28),Z2070,Z2070⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩,⟨⟨Z469,Z4895,Z469,Z469⟩,⟨(R u121 Z1270 121),(R Z5571 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2409,Z6793,Z2409,Z2409⟩,⟨Z3752,(R (R Z7448 u28 28) u80 80),Z3752,Z3752⟩⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5695 u100 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,(R Z6899 u116 116),Z2668,Z2668⟩,⟨Z4235,(R Z7658 u116 116),Z4235,Z4235⟩⟩⟩,⟨⟨⟨Z88,Z4674,Z88,Z88⟩,⟨Z908,(R (R Z5362 u100 100) u127 127),Z908,Z908⟩,⟨Z1931,Z6026,Z1931,Z1931⟩,⟨(R u57 Z3031 57),(R Z7077 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4821,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R Z5463 u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6715,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3441,(R (R Z7297 u28 28) u80 80),Z3441,Z3441⟩⟩,⟨⟨Z491,Z4949,Z491,Z491⟩,⟨(R Z1339 u94 94),Z5606,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6822 u99 99),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3931,(R (R Z7471 u80 80) u99 99),Z3931,Z3931⟩⟩,⟨⟨(R u7 Z707 7),(R Z5211 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6927,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨(R (R Z4322 u91 91) u100 100),(R Z7736 u28 28),(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4743,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1002 84),Z5395,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z6150,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,(R Z7153 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z366 71),(R Z4842 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R (R Z5493 u91 91) u127 127),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6741 u99 99),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3503,(R Z7354 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4978 u127 127),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5635,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R Z6854 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4022,(R Z7537 u116 116),Z4022,Z4022⟩⟩,⟨⟨(R Z754 u80 80),(R Z5247 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1738,Z5776,Z1738,Z1738⟩,⟨(R u117 Z2863 117),Z6962,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R Z4422 u100 100),(R Z7760 u28 28),(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4450,(R Z7769 u99 99),(R u1 Z5 1)⟩,⟨Z771,(R (R Z5257 u100 100) u127 127),Z771,Z771⟩,⟨Z1756,Z5786,Z1756,Z1756⟩,⟨Z2885,(R Z6975 u99 99),Z2885,Z2885⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4749,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),Z5401,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),Z6214,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3301 126),(R Z7165 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4848 u100 100) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1202,(R Z5501 u91 91),Z1202,Z1202⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6749 u80 80),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3521,(R Z7368 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u108 Z582 108),Z4986,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1485,Z5641,Z1485,Z1485⟩,⟨Z2576,(R Z6861 u116 116),Z2576,Z2576⟩,⟨Z4041,(R Z7559 u116 116),Z4041,Z4041⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4511 u100 100) u127 127),(R Z7815 u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z5305,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z5850,Z1821,Z1821⟩,⟨(R u57 Z2939 57),(R Z7007 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4787 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u117 Z1058 117),(R Z5425 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2042,(R Z6442 u116 116),Z2042,Z2042⟩,⟨Z3352,(R Z7220 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z440,Z4881,Z440,Z440⟩,⟨(R u84 Z1225 84),(R Z5530 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6779 u80 80),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3649,(R (R Z7427 u80 80) u99 99),Z3649,Z3649⟩⟩,⟨⟨Z632,Z5029,Z632,Z632⟩,⟨Z1579,(R Z5667 u100 100),Z1579,Z1579⟩,⟨Z2632,Z6887,Z2632,Z2632⟩,⟨Z4099,(R Z7613 u99 99),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4645 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z894 84),Z5344,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1900 117),(R Z5970 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2963 121),(R Z7046 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4806 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5447 u91 91) u100 100),Z1114,Z1114⟩,⟨(R Z2078 u100 100),(R Z6594 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3390,Z7269,Z3390,Z3390⟩⟩,⟨⟨Z478,(R Z4903 u127 127),Z478,Z478⟩,⟨Z1288,Z5584,Z1288,Z1288⟩,⟨(R Z2426 u43 43),Z6801,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3793,(R (R Z7454 u80 80) u99 99),Z3793,Z3793⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5056 u127 127),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1641,(R (R Z5701 u100 100) u127 127),Z1641,Z1641⟩,⟨Z2677,(R Z6910 u99 99),Z2677,Z2677⟩,⟨(R Z4255 u91 91),(R Z7692 u28 28),(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4702,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),Z5374,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6058,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z3071,Z7109,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4828,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5470 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6723,Z2136,Z2136⟩,⟨Z3449,(R (R Z7305 u80 80) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4954 u91 91) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1431 84),Z5612,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6839 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3974,(R (R Z7481 u80 80) u116 116),Z3974,Z3974⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5221 u91 91) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1706 u99 99),Z5744,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2830,(R (R Z6936 u28 28) u80 80),Z2830,Z2830⟩,⟨(R Z4363 u91 91),(R Z7742 u28 28),(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4467 u127 127),(R Z7777 u99 99),(R u1 Z13 1)⟩,⟨Z777,Z5263,Z777,Z777⟩,⟨(R Z1760 u100 100),Z5821,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6987,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z269,Z4770,Z269,Z269⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5407 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6270,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3305 126),Z7176,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4856,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),(R (R Z5508 u91 91) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6756,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3547,Z7389,Z3547,Z3547⟩⟩,⟨⟨(R u108 Z592 108),(R Z4994 u100 100),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5646 u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6866 u99 99),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4047 u127 127),(R Z7589 u28 28),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4535,(R (R Z7830 u99 99) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z853 65),(R Z5316 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,Z5855,Z1828,Z1828⟩,⟨(R u57 Z2946 57),(R Z7017 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4792,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1076,(R (R Z5431 u91 91) u100 100),Z1076,Z1076⟩,⟨Z2052,(R Z6506 u99 99),Z2052,Z2052⟩,⟨Z3359,(R Z7248 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z453,Z4886,Z453,Z453⟩,⟨Z1232,(R Z5541 u127 127),Z1232,Z1232⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6783 u28 28) u80 80),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3670,(R Z7439 u80 80),Z3670,Z3670⟩⟩,⟨⟨Z641,Z5034,Z641,Z641⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5681 u100 100),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2657,(R Z6891 u28 28),Z2657,Z2657⟩,⟨Z4113,(R Z7630 u116 116),Z4113,Z4113⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z5350,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 Z1909 117),(R Z5990 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7059,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4811 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5452 u91 91) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2082 u100 100),(R (R Z6646 u99 99) u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3417,(R (R Z7276 u99 99) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z484,(R Z4937 u91 91),Z484,Z484⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5592 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2438 107),Z6809,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3823,(R (R Z7459 u80 80) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z683,Z5200,Z683,Z683⟩,⟨(R (R Z1655 u80 80) u94 94),Z5710,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2689 u20 20),Z6920,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4281,(R Z7703 u116 116),Z4281,Z4281⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4727 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),Z5379,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1963,(R Z6094 u116 116),Z1963,Z1963⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7132 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z341 7),Z4833,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5482 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6728,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3472,Z7335,Z3472,Z3472⟩⟩,⟨⟨(R Z540 u91 91),(R Z4959 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1437 84),Z5625,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2516 57),(R Z6843 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨(R Z4002 u100 100),(R Z7494 u99 99),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5234 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5752 u127 127),Z1723,Z1723⟩,⟨Z2842,(R Z6940 u80 80),Z2842,Z2842⟩,⟨Z4379,(R (R Z7749 u28 28) u99 99),Z4379,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4489 u100 100),(R Z7796 u116 116),(R u1 Z17 1)⟩,⟨Z782,Z5270,Z782,Z782⟩,⟨(R Z1764 u100 100),Z5826,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2913,(R Z6996 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z286,Z4776,Z286,Z286⟩,⟨Z1024,Z5415,Z1024,Z1024⟩,⟨(R u71 Z2018 71),(R (R Z6342 u80 80) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R (R Z7192 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),Z4862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z5514,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2284 108),(R Z6764 u80 80),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3613,(R (R Z7401 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨Z620,(R (R Z5001 u100 100) u127 127),Z620,Z620⟩,⟨Z1554,(R Z5653 u100 100),Z1554,Z1554⟩,⟨(R Z2611 u118 118),(R Z6872 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z4067,(R Z7594 u28 28),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4566,(R Z7852 u116 116),(R u1 Z38 1)⟩,⟨Z864,(R Z5321 u91 91),Z864,Z864⟩,⟨Z1837,(R Z5862 u127 127),Z1837,Z1837⟩,⟨(R u121 Z2951 121),Z7024,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4797,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5436 u91 91),Z1088,Z1088⟩,⟨Z2058,(R (R Z6542 u28 28) u99 99),Z2058,Z2058⟩,⟨Z3376,(R Z7254 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z461,Z4891,Z461,Z461⟩,⟨(R u57 Z1245 57),Z5564,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2347 u125 125),(R Z6787 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3692,(R (R Z7445 u28 28) u80 80),Z3692,Z3692⟩⟩,⟨⟨(R Z649 u69 69),Z5040,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5691 u100 100),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6895,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z4211,(R Z7647 u28 28),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4667,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),(R Z5358 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z7073 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4816,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5458 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z6710 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,(R Z7290 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z488,Z4945,Z488,Z488⟩,⟨Z1328,Z5598,Z1328,Z1328⟩,⟨Z2463,Z6813,Z2463,Z2463⟩,⟨Z3866,(R Z7465 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5208 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z5716 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2761 117),Z6924,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨(R Z4311 u127 127),(R Z7733 u28 28),(R Z4311 u127 127),(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4736 u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z998 84),Z5391,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6130 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R Z3119 u116 116),(R Z7145 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4838 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5488 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u110 110),Z6735,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3498,Z7348,Z3498,Z3498⟩⟩,⟨⟨Z551,Z4966,Z551,Z551⟩,⟨(R Z1443 u91 91),(R Z5631 u127 127),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u121 Z2542 121),Z6848,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4011,(R (R Z7524 u28 28) u99 99),Z4011,Z4011⟩⟩,⟨⟨(R u71 Z748 71),Z5244,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1734,Z5772,Z1734,Z1734⟩,⟨(R u117 Z2852 117),(R Z6945 u80 80),(R u117 Z2852 117),(R u117 Z2852 117)⟩,⟨Z4411,(R Z7754 u28 28),Z4411,Z4411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4502 u100 100),(R (R Z7801 u99 99) u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u43 43),Z5841,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2926 u116 116) u118 118),Z7001,(R (R Z2926 u116 116) u118 118),(R (R Z2926 u116 116) u118 118)⟩⟩,⟨⟨Z290,(R Z4783 u127 127),Z290,Z290⟩,⟨Z1051,(R Z5420 u91 91),Z1051,Z1051⟩,⟨Z2035,(R Z6374 u99 99),Z2035,Z2035⟩,⟨Z3323,(R Z7197 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z428 65),(R Z4867 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),(R Z5521 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,Z6770,Z2310,Z2310⟩,⟨Z3642,(R (R Z7416 u80 80) u99 99),Z3642,Z3642⟩⟩,⟨⟨Z626,Z5016,Z626,Z626⟩,⟨Z1563,(R Z5661 u100 100),Z1563,Z1563⟩,⟨Z2620,(R Z6883 u116 116),Z2620,Z2620⟩,⟨Z4091,(R Z7603 u116 116),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4623,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),Z5333,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1895 u53 53),(R Z5872 u127 127),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z2956 121),Z7030,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4801 u91 91) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5442 u91 91) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2071,(R (R Z6562 u28 28) u116 116),Z2071,Z2071⟩,⟨Z3384,Z7260,Z3384,Z3384⟩⟩,⟨⟨Z472,Z4896,Z472,Z472⟩,⟨(R u121 Z1271 121),Z5575,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2411,(R Z6796 u28 28),Z2411,Z2411⟩,⟨Z3753,(R (R Z7450 u28 28) u80 80),Z3753,Z3753⟩⟩,⟨⟨Z653,(R Z5046 u127 127),Z653,Z653⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5696 u100 100),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2669,Z6900,Z2669,Z2669⟩,⟨Z4243,(R Z7667 u99 99),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4686,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5366,Z909,Z909⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R u57 Z3033 57),(R (R Z7080 u80 80) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4823,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1143 7),(R Z5465 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6716 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3443,(R Z7298 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z492,Z4950,Z492,Z492⟩,⟨(R Z1340 u94 94),(R Z5607 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z6831,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3935,(R (R (R Z7472 u80 80) u99 99) u116 116),Z3935,Z3935⟩⟩,⟨⟨(R u7 Z710 7),(R Z5212 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6929,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨(R Z4331 u91 91),(R Z7738 u28 28),(R Z4331 u91 91),(R Z4331 u91 91)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4744,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1004 84),(R Z5396 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),(R Z6162 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7155 u99 99),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4843 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1184,(R Z5494 u91 91),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6742,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3505,(R Z7356 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z575,(R Z4979 u100 100),Z575,Z575⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5636,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6856 u99 99),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z4023,(R Z7544 u116 116),Z4023,Z4023⟩⟩,⟨⟨Z764,(R Z5250 u100 100),Z764,Z764⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨(R u117 Z2864 117),(R Z6964 u99 99),(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z4427,(R (R Z7761 u28 28) u116 116),Z4427,Z4427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4451,Z7771,(R u1 Z6 1)⟩,⟨Z774,Z5258,Z774,Z774⟩,⟨Z1757,(R Z5787 u127 127),Z1757,Z1757⟩,⟨Z2888,Z6976,Z2888,Z2888⟩⟩,⟨⟨Z247,(R Z4750 u127 127),Z247,Z247⟩,⟨(R u84 Z1017 84),(R Z5402 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1993 7),(R Z6226 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),(R Z7170 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4849,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R (R Z5502 u91 91) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6750,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3524,(R Z7378 u99 99),Z3524,Z3524⟩⟩,⟨⟨Z586,Z4988,Z586,Z586⟩,⟨Z1487,(R Z5642 u127 127),Z1487,Z1487⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6862,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4042,(R Z7568 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4514,(R Z7817 u116 116),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z5310,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5851 u127 127),Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z7009 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z295 u69 69),Z4788,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u117 Z1064 117),(R Z5426 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2044,Z6450,Z2044,Z2044⟩,⟨Z3353,Z7222,Z3353,Z3353⟩⟩,⟨⟨Z446,(R Z4882 u127 127),Z446,Z446⟩,⟨(R u84 Z1226 84),(R (R Z5531 u100 100) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2334,(R Z6780 u80 80),Z2334,Z2334⟩,⟨Z3651,(R (R Z7432 u80 80) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z635,Z5030,Z635,Z635⟩,⟨Z1581,(R Z5669 u100 100),Z1581,Z1581⟩,⟨Z2633,Z6888,Z2633,Z2633⟩,⟨Z4102,(R Z7615 u99 99),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4647 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z895,Z5345,Z895,Z895⟩,⟨Z1902,Z5974,Z1902,Z1902⟩,⟨(R (R u121 Z2964 121) u125 125),Z7048,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4807 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),(R (R Z5448 u91 91) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2079 u100 100),(R Z6602 u99 99),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3412,(R Z7270 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z480,Z4921,Z480,Z480⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5586 u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2427 u43 43),(R Z6804 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3799,(R Z7455 u80 80),Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5196 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1650,(R Z5705 u100 100),Z1650,Z1650⟩,⟨Z2678,(R Z6915 u116 116),Z2678,Z2678⟩,⟨Z4259,(R (R Z7695 u28 28) u116 116),Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z5375,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z6062 u28 28),Z1951,Z1951⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z7121 u99 99),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z338 7),Z4830,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5471 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z6724 u99 99),Z2145,Z2145⟩,⟨Z3469,Z7312,Z3469,Z3469⟩⟩,⟨⟨(R u107 Z523 107),(R Z4955 u91 91),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1432,Z5614,Z1432,Z1432⟩,⟨Z2507,(R Z6840 u28 28),Z2507,Z2507⟩,⟨(R Z3990 u91 91),(R Z7482 u80 80),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨(R u7 Z720 7),Z5222,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨Z2832,(R Z6937 u80 80),Z2832,Z2832⟩,⟨(R (R Z4367 u91 91) u127 127),(R Z7743 u28 28),(R (R Z4367 u91 91) u127 127),(R (R Z4367 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4470 u100 100),(R (R Z7780 u99 99) u116 116),(R u1 Z14 1)⟩,⟨Z778,Z5265,Z778,Z778⟩,⟨(R Z1761 u100 100),(R Z5822 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6990 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z270,(R Z4772 u100 100),Z270,Z270⟩,⟨(R (R u84 Z1021 84) u116 116),Z5409,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2007 71),(R (R Z6310 u28 28) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3306 126),(R Z7178 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4857,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1210,(R Z5509 u100 100),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6757 u99 99),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3548,(R Z7390 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z593 u80 80),(R Z4995 u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5650,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2596,(R (R Z6867 u99 99) u116 116),Z2596,Z2596⟩,⟨Z4055,(R (R Z7590 u28 28) u99 99),Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z35,Z4543,(R Z7831 u99 99),Z35⟩,⟨(R u65 Z854 65),(R Z5317 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z5856 u127 127),Z1830,Z1830⟩,⟨(R u57 Z2947 57),(R (R Z7020 u99 99) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4793,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,(R Z5432 u91 91),Z1077,Z1077⟩,⟨Z2053,Z6514,Z2053,Z2053⟩,⟨Z3372,(R (R Z7250 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z456,Z4887,Z456,Z456⟩,⟨Z1235,Z5549,Z1235,Z1235⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6784 u80 80),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3689,(R (R Z7442 u80 80) u116 116),Z3689,Z3689⟩⟩,⟨⟨Z644,Z5036,Z644,Z644⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5685 u100 100),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6892,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z4115,Z7631,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4655,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R Z5352 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1911 117),Z5994,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7060,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4812 u91 91) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5453 u91 91) u100 100) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2083,Z6654,Z2083,Z2083⟩,⟨Z3422,Z7284,Z3422,Z3422⟩⟩,⟨⟨Z485,Z4939,Z485,Z485⟩,⟨Z1316,(R Z5593 u100 100),Z1316,Z1316⟩,⟨(R u107 Z2440 107),Z6810,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3824,(R Z7460 u80 80),Z3824,Z3824⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5201,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5712,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2691 u20 20),Z6921,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4305,(R Z7710 u116 116),Z4305,Z4305⟩⟩⟩,⟨⟨⟨Z163,(R Z4731 u127 127),Z163,Z163⟩,⟨(R u84 Z950 84),Z5380,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6114,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3104,(R Z7134 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z342 7),Z4835,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5485 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6729 u116 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3475,Z7337,Z3475,Z3475⟩⟩,⟨⟨Z546,(R Z4960 u91 91),Z546,Z546⟩,⟨(R u84 Z1438 84),Z5626,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),(R Z6845 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4006,(R Z7510 u116 116),Z4006,Z4006⟩⟩,⟨⟨(R u71 Z742 71),(R Z5235 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z5766,Z1724,Z1724⟩,⟨Z2843,(R Z6941 u80 80),Z2843,Z2843⟩,⟨Z4383,(R (R Z7751 u28 28) u99 99),Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4490 u100 100),(R Z7797 u99 99),(R u1 Z18 1)⟩,⟨Z783,Z5275,Z783,Z783⟩,⟨Z1768,Z5830,Z1768,Z1768⟩,⟨Z2914,(R Z6998 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z287,Z4777,Z287,Z287⟩,⟨Z1044,(R Z5416 u127 127),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6354,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,(R Z7193 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z5515,Z1217,Z1217⟩,⟨(R u108 Z2287 108),Z6765,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3632,(R (R Z7404 u80 80) u99 99),Z3632,Z3632⟩⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨Z1557,(R Z5655 u100 100),Z1557,Z1557⟩,⟨(R (R Z2612 u116 116) u118 118),Z6875,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z4071,(R (R Z7595 u28 28) u116 116),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4571,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,(R Z5322 u91 91),Z869,Z869⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z7025 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4798 u127 127),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5437 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2059,(R Z6546 u28 28),Z2059,Z2059⟩,⟨Z3378,(R (R Z7255 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z462,Z4892,Z462,Z462⟩,⟨(R u57 Z1248 57),Z5566,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z6788 u80 80),Z2401,Z2401⟩,⟨Z3696,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3696,Z3696⟩⟩,⟨⟨(R Z650 u69 69),(R Z5041 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1606,(R (R Z5692 u100 100) u127 127),Z1606,Z1606⟩,⟨(R (R Z2664 u99 99) u116 116),Z6896,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z4223,(R (R Z7650 u28 28) u116 116),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4670 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),(R Z5360 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨(R u57 Z3022 57),(R Z7074 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4819,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5461 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6713,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,(R Z7292 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z489,Z4946,Z489,Z489⟩,⟨(R Z1336 u94 94),Z5602,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z6816 u116 116),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,⟨Z3868,(R (R Z7466 u80 80) u116 116),Z3868,Z3868⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5209 u91 91),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2764 117),(R Z6925 u99 99),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨(R Z4315 u91 91),(R (R Z7734 u28 28) u99 99),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4738,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z999 84),Z5392,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6138,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u126 Z3200 126),(R Z7150 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4839 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z5491 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6738 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3500,Z7350,Z3500,Z3500⟩⟩,⟨⟨Z557,(R Z4967 u100 100),Z557,Z557⟩,⟨Z1447,Z5632,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6849 u99 99),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z4018,(R Z7526 u28 28),Z4018,Z4018⟩⟩,⟨⟨(R u71 Z749 71),Z5245,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1735,(R Z5773 u127 127),Z1735,Z1735⟩,⟨(R u117 Z2854 117),(R Z6957 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩,⟨Z4415,(R (R Z7757 u28 28) u116 116),Z4415,Z4415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4505 u100 100),(R Z7802 u99 99),(R u65 Z23 65)⟩,⟨(R u1 Z828 1),Z5296,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1790 u43 43),(R Z5842 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7002 u99 99),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z291,(R Z4784 u91 91),Z291,Z291⟩,⟨(R u117 Z1053 117),(R Z5421 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2036,Z6382,Z2036,Z2036⟩,⟨Z3325,(R (R Z7200 u80 80) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),Z4876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R Z5525 u100 100),Z1222,Z1222⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6772 u99 99),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3644,(R (R Z7421 u80 80) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z628,Z5018,Z628,Z628⟩,⟨Z1564,(R (R Z5662 u100 100) u127 127),Z1564,Z1564⟩,⟨Z2623,Z6884,Z2623,Z2623⟩,⟨Z4094,Z7604,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4631,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z5338,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1897 u53 53),Z5954,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2957 121),(R Z7036 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4802 u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1103,(R (R Z5443 u91 91) u100 100),Z1103,Z1103⟩,⟨Z2072,(R Z6566 u28 28),Z2072,Z2072⟩,⟨Z3385,(R Z7263 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z473,(R Z4897 u127 127),Z473,Z473⟩,⟨(R u121 Z1279 121),(R Z5576 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2415,Z6797,Z2415,Z2415⟩,⟨Z3754,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z654,Z5049,Z654,Z654⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5697 u100 100) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2671,(R Z6902 u80 80),Z2671,Z2671⟩,⟨Z4246,(R Z7668 u99 99),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4687,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z5370,Z910,Z910⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6038,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,Z4824,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5466 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6718,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3445,(R Z7299 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z514,(R Z4951 u127 127),Z514,Z514⟩,⟨Z1358,Z5609,Z1358,Z1358⟩,⟨(R u108 Z2485 108),(R Z6832 u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3947,(R Z7474 u80 80),Z3947,Z3947⟩⟩,⟨⟨(R u7 Z713 7),(R Z5214 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5740,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6930 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨(R Z4339 u91 91),(R (R Z7739 u28 28) u116 116),(R Z4339 u91 91),(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4745,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),Z5397,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1986 7),(R Z6194 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z7156 u99 99) u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4844 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,(R Z5496 u91 91),Z1191,Z1191⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6743,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3506,(R Z7357 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u108 Z576 108),Z4981,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5637 u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6857,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z4026,(R Z7547 u99 99),Z4026,Z4026⟩⟩,⟨⟨Z768,(R Z5252 u100 100),Z768,Z768⟩,⟨Z1744,Z5780,Z1744,Z1744⟩,⟨(R Z2876 u127 127),Z6970,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4431,(R Z7762 u28 28),Z4431,Z4431⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35521 ok35521)
