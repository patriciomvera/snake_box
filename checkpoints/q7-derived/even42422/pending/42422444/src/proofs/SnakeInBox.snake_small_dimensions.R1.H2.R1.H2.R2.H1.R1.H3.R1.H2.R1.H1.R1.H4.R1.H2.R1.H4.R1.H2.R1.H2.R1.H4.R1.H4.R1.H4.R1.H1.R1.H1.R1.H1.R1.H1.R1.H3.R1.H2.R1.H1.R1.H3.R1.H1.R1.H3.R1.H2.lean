import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s30808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 8412580083304722071596) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106338197510) (lf 1103492968776024076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 855785095276511268) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1400971) (lf 1144000075715018763) (lf 1400971) (lf 1400971)) (node (lf 7046750217) (lf 1144030862041055286) (lf 7046750217) (lf 7046750217)) (node (lf 1728595) (lf 122058139721822) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 972891881472655422) (lf 1728691) (lf 1728691))) (node (node (lf 5570224147) (lf 15301959780) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 128657088397396) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867210) (lf 999917873659625480) (lf 999920078253867210) (lf 999920078253867210)) (lf 3449251)) (node (node (lf 10671579283) (lf 1117021359777448042) (lf 10671579283) (lf 10671579283)) (node (lf 11732696719620923834398) (lf 1117015860944044118) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181475939) (lf 8191102047635353419796) (lf 7181475939) (lf 7181475939)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 8634031084182186917932) (lf 1335331) (lf 1335331)) (node (lf 972891882010476680) (lf 134704671146006) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315693613) (lf 828759099599880230) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 105557411676171) (lf 253969) (lf 253969)) (node (lf 15772000427) (lf 1053965465221333046) (lf 15772000427) (lf 15772000427)) (node (lf 51132995625029) (lf 6051198663690790535176) (lf 51132995625029) (lf 51132995625029)) (lf 17114800375)) (node (node (lf 5704425477) (lf 981901276328181844) (lf 5704425477) (lf 5704425477)) (node (lf 12953460881) (lf 125359358771296) (lf 12953460881) (lf 12953460881)) (node (lf 15101304989) (lf 828747003226963980) (lf 15101304989) (lf 15101304989)) (lf 3244303)) (node (node (lf 121506840682651) (lf 1053928081825644572) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 9371972930014716657754) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930162520101) (lf 8191246163922941165590) (lf 59930162520101) (lf 59930162520101)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 3020202019) (lf 8486511174787770613804) (lf 3020202019) (lf 3020202019)) (node (lf 1695823) (lf 1103489671851704356) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 8191264187117543702566) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433735) (lf 136348502523958) (lf 1433735) (lf 1433735)) (node (lf 11068532857727317475340) (lf 128655746220096) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 47834326425623) (lf 828752500516749320) (lf 47834326425623) (lf 47834326425623)) (lf 1007725)) (node (node (lf 12416376981) (lf 126452897726550) (lf 12416376981) (lf 12416376981)) (node (lf 11437512784544503578662) (lf 1008922871206690900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202699612367) (lf 7453250294686092181516) (lf 140202699612367) (lf 140202699612367)) (lf 3440925)) (node (node (lf 1302559) (lf 139648446742556) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 9150621013826612281444) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 7453340374375221149722) (lf 1892455) (lf 1892455)) (lf 3391829))) (node (node (node (lf 581639) (lf 954848891969896476) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 14227767350) (lf 6912532515) (lf 6912532515)) (node (lf 14966972619) (lf 134701315325990) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 999903583229689918) (lf 1007715) (lf 1007715))) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 5436219409) (lf 5436219409)) (node (lf 4228259887) (lf 8486511185782886891584) (lf 4228259887) (lf 4228259887)) (node (lf 51133398212635) (lf 7453277314084833198088) (lf 51133398212635) (lf 51133398212635)) (lf 140204310388927)) (node (node (lf 828750302433935496) (lf 1117015862219309152) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 104466222497946) (lf 8634103163766457532500) (lf 104466222497946) (lf 104466222497946)) (node (lf 123710025212121) (lf 6272586620770541846548) (lf 123710025212121) (lf 123710025212121)) (lf 3309867)) (node (node (lf 12819095707) (lf 9150620974244193681436) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1103486371437723656) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 972886381901168672) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 123708011454623) (lf 11543429164) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177349128326) (lf 1103512759985618956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288167125515646877738) (lf 118759605174308) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 9887580933094851559428) (lf 11543085067) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7046832137) (lf 126450683002934) (lf 7046832137) (lf 7046832137)) (node (lf 5704933395) (lf 134704671522884) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 118760544206918) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 15704342539) (lf 14161191059) (lf 14161191059)) (node (lf 3288719405) (lf 15033172054) (lf 3288719405) (lf 3288719405)) (node (lf 999919527894007962) (lf 1071931485487693832) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211529)) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575583) (lf 1144039658134208598) (lf 12953575583) (lf 12953575583)) (node (lf 7181459523) (lf 936830093333495828) (lf 7181459523) (lf 7181459523)) (lf 3244351))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 87650737709102135901454371) (lf 1008900880974135340) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 118761216049288) (lf 1103472079396962336) (lf 118761216049288) (lf 118761216049288)) (node (lf 69826438324271) (lf 882806693175001126) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647179) (lf 116557292929078) (lf 647179) (lf 647179)) (node (lf 8633859947400709554314) (lf 1117018059967332406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531274456545771540) (lf 666607518621007880) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 2039929)) (node (node (lf 117108525670547) (lf 1026937269984591883) (lf 117108525670547) (lf 117108525670547)) (node (lf 417827) (lf 139653010145376) (lf 417827) (lf 417827)) (node (lf 53332690034775) (lf 693631315408535564) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 103914654638229) (lf 8486367050803601473564) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389089) (lf 9150639022727563657306) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139018789) (lf 6272613645666841002010) (lf 57731139018789) (lf 57731139018789)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 85770966892555) (lf 13221568645) (lf 13221568645)) (node (lf 827429) (lf 8486529189186280128556) (lf 827429) (lf 827429)) (node (lf 7449747535) (lf 134704671260708) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 1071975469710950438) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695919) (lf 12885426183) (lf 1695919) (lf 1695919)) (node (lf 103915460059301) (lf 8043735284817523802176) (lf 103915460059301) (lf 103915460059301)) (node (lf 12618104419007622332438) (lf 8191093033839028895752) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2007261)) (node (node (lf 14563860617) (lf 139647037456470) (lf 14563860617) (lf 14563860617)) (node (lf 16711688377) (lf 1144030862041071700) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 118759604977676) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211553)) (node (node (lf 6375612447) (lf 981870486714236956) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 9372063007504822370404) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 828752502127362080) (lf 61029808365639) (lf 61029808365639)) (lf 3359063))) (node (node (node (lf 1630343) (lf 981870486713761803) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 15301640246) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845519) (lf 1103489672657010736) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 108864000032838) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 14228185172) (lf 14026940557) (lf 14026940557)) (node (lf 7449468971) (lf 9150611986836148224064) (lf 7449468971) (lf 7449468971)) (node (lf 104576584825608357357961242) (lf 855785093397463048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 140204243271870)) (node (node (lf 972878685320429704) (lf 1053967666459263076) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1548461) (lf 9150639019429028773972) (lf 1548461) (lf 1548461)) (node (lf 123710025179297) (lf 6125039689778361270292) (lf 123710025179297) (lf 123710025179297)) (lf 3506477)) (node (node (lf 14966841503) (lf 9372062967922403770396) (lf 14966841503) (lf 14966841503)) (node (lf 14295802051) (lf 1103503963624030216) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720617126) (lf 828753601907441700) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 106113677893777) (lf 126455380754476) (lf 106113677893777) (lf 106113677893777)) (node (lf 14564335815) (lf 134702523645972) (lf 14564335815) (lf 14564335815)) (node (lf 131407411765419) (lf 7305766427282834440228) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293082253) (lf 1008900880973791243) (lf 95118293082253) (lf 95118293082253)) (node (lf 1333122667527831560) (lf 1008926169741606966) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 102157552558725185994768402) (lf 1103512763877933126) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 118760812642378) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 16643981323) (lf 12013756563) (lf 12013756563)) (node (lf 4362477585) (lf 16643981398) (lf 4362477585) (lf 4362477585)) (node (lf 6241869853) (lf 6493920523659648335884) (lf 6241869853) (lf 6241869853)) (lf 3178765)) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 1144050653250650198) (lf 17114325167) (lf 17114325167)) (node (lf 15369789635) (lf 8191075027137100775446) (lf 15369789635) (lf 15369789635)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 1116987273641639980) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 134704671227936) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13503516619794991923246) (lf 118759605190694) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187975) (lf 5771804683) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1144042956669141046) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 8191029983444245594120) (lf 119311307415701) (lf 119311307415701)) (lf 25233924200)) (node (node (lf 117108525670533) (lf 1053958870366240852) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466515) (lf 139653278580836) (lf 1466515) (lf 1466515)) (node (lf 53332690001951) (lf 828750301761896460) (lf 53332690001951) (lf 53332690001951)) (lf 3326231)) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 8634103170363527299168) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134550210374361710628) (lf 972865490777276442) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3244363))) (node (node (node (lf 11074183301) (lf 85770967105564) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 9371981911925203976236) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 1103475378334548006) (lf 6375989319) (lf 6375989319)) (node (lf 1949872) (lf 999900283755282474) (lf 1949872) (lf 1949872))) (node (node (lf 2214731789) (lf 954868683179196480) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 9371900858127027437632) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777877) (lf 7305658325498614562824) (lf 1777877) (lf 1777877)) (lf 2089087)) (node (node (lf 14563942549) (lf 1035947770123173978) (lf 14563942549) (lf 14563942549)) (node (lf 12685041819) (lf 8634058127770183745620) (lf 12685041819) (lf 12685041819)) (node (lf 1843297) (lf 7674755338759085572108) (lf 1843297) (lf 1843297)) (lf 3359011)) (node (node (lf 4228112407) (lf 8486484144393913319452) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1103463281693196296) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 7674593220167616217120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067))) (node (node (node (lf 1187977) (lf 1026906486276390940) (lf 1187977) (lf 1187977)) (node (lf 126455045701766) (lf 17046683702) (lf 126455045701766) (lf 126455045701766)) (node (lf 1513262256791076880) (lf 134701986414640) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007267) (lf 118761215950928) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 704523) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 9150639008433912496192) (lf 11879702699) (lf 11879702699)) (node (lf 122610379350219) (lf 7674701293364533772296) (lf 122610379350219) (lf 122610379350219)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 1117018061242564708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 1026940568519524438) (lf 12684992669) (lf 12684992669)) (node (lf 123709622460577) (lf 972865490374623252) (lf 123709622460577) (lf 123709622460577)) (lf 3375413)) (node (node (lf 53330676293663) (lf 1008900880973873196) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295801989) (lf 1103469879031496716) (lf 14295801989) (lf 14295801989)) (node (lf 8121032807) (lf 747687705076613156) (lf 8121032807) (lf 8121032807)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 8043735273822407524396) (lf 15100813457) (lf 15100813457)) (node (lf 14027366537) (lf 134700107366420) (lf 14027366537) (lf 14027366537)) (node (lf 130857655943338) (lf 999917875538673700) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 774698310208405636) (lf 1053936877918584839) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745468587) (lf 1117012562409111606) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 16443441256) (lf 14698569923) (lf 14698569923)) (lf 8523800631)) (node (node (lf 1946329107) (lf 116557292945492) (lf 1946329107) (lf 1946329107)) (node (lf 12953460911) (lf 126458467762266) (lf 12953460911) (lf 12953460911)) (node (lf 15101305051) (lf 972858892767887372) (lf 15101305051) (lf 15101305051)) (lf 3293453)) (node (node (lf 10478164982626875817996) (lf 85767678771228) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356162593) (lf 9150593986731289870426) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 8191102048734865047574) (lf 15772442787) (lf 15772442787)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 8634058105779951190060) (lf 12013887651) (lf 12013887651)) (node (lf 1053955576127045770) (lf 1103475378200330276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 972881984257245222) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302667) (lf 123151745204235) (lf 1302667) (lf 1302667)) (node (lf 59926403915789) (lf 119859653066816) (lf 59926403915789) (lf 59926403915789)) (node (lf 9002984002601856041108) (lf 8191075019440519381000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905573990584)) (node (node (lf 10256632915856606773254) (lf 1144030862913814612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 20669825044) (lf 136355146301546) (lf 20669825044) (lf 20669825044)) (node (lf 140202833862875) (lf 720652913172807692) (lf 140202833862875) (lf 140202833862875)) (lf 3277083)) (node (node (lf 8117414157133615939732) (lf 125354795368476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305052832) (lf 9371981940512506298464) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 134155788370116) (lf 7453250302382673575962) (lf 134155788370116) (lf 134155788370116)) (lf 3244369))) (node (node (node (lf 1105927) (lf 864776894657298443) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 12885426230) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 1103489671985922086) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 972886382974910512) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 981890277923356683) (lf 3288473609) (lf 3288473609)) (node (lf 846771849111306380) (lf 8412697187890150195264) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711950553) (lf 747672311913824264) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902529086)) (node (node (lf 12416458889) (lf 1117012563684425818) (lf 12416458889) (lf 12416458889)) (node (lf 12819194011) (lf 8486511196778003169364) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457348688) (lf 999917873928060940) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457321)) (node (node (lf 10805829783) (lf 8486529180390187106332) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 1103472077786349576) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 891813892027105312) (lf 131407143526567) (lf 131407143526567)) (lf 3490139))) (node (node (node (lf 352267) (lf 1053928084040663068) (lf 352267) (lf 352267)) (node (lf 2617548809) (lf 1026937269984591926) (lf 2617548809) (lf 2617548809)) (node (lf 1843409) (lf 134704134553680) (lf 1843409) (lf 1843409)) (node (lf 2023635) (lf 130856380727406) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 8191246156226359771144) (lf 122610245066955) (lf 122610245066955)) (lf 3285391)) (node (node (lf 120407194837147) (lf 1117019160485757030) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 1144034160575987798) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976446263456) (lf 828752501322055700) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506485)) (node (node (lf 10625756950164884652048) (lf 1116987273641377836) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 134702523580428) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 828759099465662500) (lf 59930565173323) (lf 59930565173323)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 8633941012189639344172) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511622) (lf 1103496267310956556) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 58830516477995) (lf 891813892295540772) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1663115) (lf 1144000076588236828) (lf 1663115) (lf 1663115)) (node (lf 3288637449) (lf 119852807929910) (lf 3288637449) (lf 3288637449)) (node (lf 5839167571) (lf 16443179112) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 999917877283504190) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 15435874315) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253867162) (lf 118756383457288) (lf 999920078253867162) (lf 999920078253867162)) (lf 3547567)) (node (node (lf 120407194820755) (lf 1144042957541720170) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251527134608588390430) (lf 1035953265466703958) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6778806339) (lf 999900282278887444) (lf 6778806339) (lf 6778806339)) (lf 3473719))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 9150539918246993887276) (lf 2885984291) (lf 2885984291)) (node (lf 114362498449544) (lf 134700241584150) (lf 114362498449544) (lf 114362498449544)) (node (lf 1957999) (lf 972874287675736102) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 442375) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 1117015860944044086) (lf 11745452195) (lf 11745452195)) (node (lf 46734814781461) (lf 6124985639985762959368) (lf 46734814781461) (lf 46734814781461)) (lf 16712130791)) (node (node (lf 10182981046450943836164) (lf 1008922873824018516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864788446912544912) (lf 126458870415456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803997) (lf 7305604284502109274124) (lf 14832803997) (lf 14832803997)) (lf 3260687)) (node (node (lf 86322065875085) (lf 1116978477548355612) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 8634112174264247173210) (lf 106115691421881) (lf 106115691421881)) (node (lf 55531981545509) (lf 999917874599149590) (lf 55531981545509) (lf 55531981545509)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 6778298403) (lf 8634085127377715462188) (lf 6778298403) (lf 6778298403)) (node (lf 5436465227) (lf 1103490771363348516) (lf 5436465227) (lf 5436465227)) (node (lf 17114718383) (lf 936839988938145830) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695879) (lf 136348770959414) (lf 1695879) (lf 1695879)) (node (lf 11068532859376786243596) (lf 136352327729216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232641372183) (lf 7453223270889304653832) (lf 52232641372183) (lf 52232641372183)) (lf 1007709)) (node (node (lf 14563860629) (lf 128652189450326) (lf 14563860629) (lf 14563860629)) (node (lf 11437512784544503578646) (lf 1026937269984608340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202699612319) (lf 765688909446594572) (lf 140202699612319) (lf 140202699612319)) (lf 3490077)) (node (node (lf 2214846491) (lf 8412670146501176623132) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 9371981942711529554020) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 936833391868379162) (lf 61029942616135) (lf 61029942616135)) (lf 3424597))) (node (node (node (lf 1122439) (lf 954848888546885643) (lf 1122439) (lf 1122439)) (node (lf 3691372583) (lf 704566) (lf 3691372583) (lf 3691372583)) (node (lf 16040714443) (lf 1103512761730449446) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 107764488405060) (lf 1007699) (lf 1007699))) (node (node (lf 9731940489) (lf 1116998270033264704) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 9150593972437638709312) (lf 7449485359) (lf 7449485359)) (node (lf 52232909840411) (lf 7674638242969750470664) (lf 52232909840411) (lf 52232909840411)) (lf 140204310257855)) (node (node (lf 972865490509791368) (lf 1144037459715145824) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 103366039781530) (lf 9150611997831264501844) (lf 103366039781530) (lf 103366039781530)) (node (lf 123710025212113) (lf 7305604288900155785236) (lf 123710025212113) (lf 123710025212113)) (lf 3391789)) (node (node (lf 14966579355) (lf 9371981903129110954012) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 1103489669972656136) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846502) (lf 8191246169420499304480) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 119858310889516) (lf 10805813393) (lf 10805813393)) (node (lf 14027382981) (lf 1103472078591655956) (lf 14027382981) (lf 14027382981)) (node (lf 109412288176132714901618730) (lf 999900283352629284) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 9887652990688889487364) (lf 11543863340) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1333122667527847972) (lf 128649974693942) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 6107619411) (lf 134703328591940) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 999907975907491910) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 15704612970) (lf 10403111059) (lf 10403111059)) (node (lf 4362477615) (lf 15301640278) (lf 4362477615) (lf 4362477615)) (node (lf 1810525) (lf 6051198665889813790732) (lf 1810525) (lf 1810525)) (lf 3227913)) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 1117019159478976598) (lf 17114341567) (lf 17114341567)) (node (lf 7181459491) (lf 999917874464931860) (lf 7181459491) (lf 7181459491)) (lf 3277119))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1026915279752052780) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 134702523744288) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 891813892429758502) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647215) (lf 116553870131211) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 1144039658134208566) (lf 1417261) (lf 1417261)) (node (lf 12544200348022960848916) (lf 6124994647185017716744) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 206716307161192)) (node (node (lf 10537312389) (lf 1026937272601968724) (lf 10537312389) (lf 10537312389)) (node (lf 417811) (lf 126459138850916) (lf 417811) (lf 417811)) (node (lf 69825498701915) (lf 8781343810401557757964) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 121506840682645) (lf 8633941003393546321948) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691323553) (lf 9371999951612480929882) (lf 106115691323553) (lf 106115691323553)) (node (lf 59930162274341) (lf 828750302701420570) (lf 59930162274341) (lf 59930162274341)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 9060139019) (lf 10000375941) (lf 10000375941)) (node (lf 6778363941) (lf 8634103141776224976940) (lf 6778363941) (lf 6778363941)) (node (lf 5302214727) (lf 1103503965503078436) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 999890383721447462) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600842271574581133446) (lf 12886007872) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 8265096213702441074752) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272277) (lf 738665112659066888) (lf 15101272277) (lf 15101272277)) (lf 2007229)) (node (node (lf 14564139159) (lf 139646433148939) (lf 14564139159) (lf 14564139159)) (node (lf 16644571321) (lf 8265123246295321624660) (lf 16644571321) (lf 16644571321)) (node (lf 9371954918371161129118) (lf 101164465848332) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244321)) (node (node (lf 2080595991) (lf 1026906483659030556) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 9150639029324633423974) (lf 5570617411) (lf 5570617411)) (node (lf 56631493189671) (lf 738678306798600224) (lf 56631493189671) (lf 56631493189671)) (lf 3408215))) (node (node (node (lf 1122313) (lf 981870490002604060) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 15435874358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 1103490772168654896) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 1071965575314260038) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 14227767307) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 9371972915721065496640) (lf 4228243495) (lf 4228243495)) (node (lf 104576584825608357357895706) (lf 891813890416492552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140204243140798)) (node (node (lf 972878685320413320) (lf 1117018059967332359) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1548445) (lf 9371999948313946046548) (lf 1548445) (lf 1548445)) (node (lf 123710025113761) (lf 6272613642368306118676) (lf 123710025113761) (lf 123710025113761)) (lf 3522861)) (node (node (lf 8191210140627843104918) (lf 11543167020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369543875) (lf 134699302060040) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 7674593222366639472676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 128654404042796) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027382921) (lf 1103489670777962516) (lf 14027382921) (lf 14027382921)) (node (lf 129207851638955) (lf 8191210142822503530532) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 95118293049477) (lf 1026915279751708683) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 1026940568519524406) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 134703731245130) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 118761215295568) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 17046683734) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321749) (lf 828743704692031500) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 18143888187405) (lf 9371720694350722990108) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325151) (lf 8412724223781565628506) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 7010501420816051503126) (lf 15369789603) (lf 15369789603)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 1144008871808516140) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 118757994225696) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 999900283486847014) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302673) (lf 9328836662) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 1144050653250650166) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 675614717875765256) (lf 121510330671253) (lf 121510330671253)) (lf 136905708437720)) (node (node (lf 954848892909928580) (lf 1117009264881107028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 20669939748) (lf 128658296356966) (lf 20669939748) (lf 20669939748)) (node (lf 69825498701903) (lf 7305631306099873546252) (lf 69825498701903) (lf 69825498701903)) (lf 3162395)) (node (node (lf 121506572181645) (lf 10469687324) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 9150612004428334268512) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134568224772871192612) (lf 720660609754202138) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3293515))) (node (node (node (lf 13221666949) (lf 85765531074571) (lf 13221666949) (lf 13221666949)) (node (lf 94569074278532) (lf 9150638997438796218412) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 1103478676869480486) (lf 7449731143) (lf 7449731143)) (node (lf 15973613744) (lf 909820590197129258) (lf 15973613744) (lf 15973613744))) (node (node (lf 3288473613) (lf 954868679756480523) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580123812) (lf 981890277923536960) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16711885013) (lf 7674593206973476683784) (lf 16711885013) (lf 16711885013)) (lf 69826975227999)) (node (node (lf 12416360585) (lf 1035947770391609434) (lf 12416360585) (lf 12416360585)) (node (lf 12684976283) (lf 9150566961834990714964) (lf 12684976283) (lf 12684976283)) (node (lf 53332690051105) (lf 8191264172823892541452) (lf 53332690051105) (lf 53332690051105)) (lf 3260711)) (node (node (lf 6375596055) (lf 9150566931048665137180) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1103464381204840456) (lf 14161584323) (lf 14161584323)) (node (lf 108203214755541699262988326) (lf 972868789714862112) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391835))) (node (node (node (lf 1138699) (lf 1035913685262712860) (lf 1138699) (lf 1138699)) (node (lf 126455515504774) (lf 116554004594742) (lf 126455515504774) (lf 126455515504774)) (node (lf 15101206735) (lf 134702926594110) (lf 15101206735) (lf 15101206735)) (node (lf 2007251) (lf 114361558171728) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 14630469639) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 9371999937318829768768) (lf 11879702695) (lf 11879702695)) (node (lf 122610379350171) (lf 8191210127429340741640) (lf 122610379350171) (lf 122610379350171)) (lf 3195139)) (node (node (lf 10404368998033136959498) (lf 1144039658134208523) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 1035947767908483158) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 8191075026037589147668) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391797)) (node (node (lf 53330676293661) (lf 1026915279751790636) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543813) (lf 1103472078054785036) (lf 15369543813) (lf 15369543813)) (node (lf 8121032805) (lf 8781397866791225835556) (lf 8121032805) (lf 8121032805)) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 15101075617) (lf 8265096202707324796972) (lf 15101075617) (lf 15101075617)) (node (lf 14564237449) (lf 1103472078725873686) (lf 14564237449) (lf 14564237449)) (node (lf 129207784521898) (lf 118758262505508) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 774704907479523466) (lf 1053936877918584843) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129204361732267) (lf 1144034160575987766) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 134705073422430) (lf 14698569875) (lf 14698569875)) (lf 7986798679)) (node (node (lf 5704425491) (lf 116554004594699) (lf 5704425491) (lf 5704425491)) (node (lf 106114751766673) (lf 128657491050586) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853205) (lf 666609717644263436) (lf 14832853205) (lf 14832853205)) (lf 3326221)) (node (node (lf 10478164980977407000588) (lf 981870486713974812) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 8486529214475047567450) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 118759605059606) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 9150566939844758159404) (lf 15235113123) (lf 15235113123)) (node (lf 1053962173398212746) (lf 1103478676735262756) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 17114718439) (lf 8191210143922015158310) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433739) (lf 125351036895243) (lf 1433739) (lf 1433739)) (node (lf 11068262641749675245580) (lf 123158187999296) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002017000365523092) (lf 720650714149552136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507)) (node (node (lf 10256777031044682629126) (lf 119855827861590) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307680279) (lf 139653681234026) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025195679) (lf 738667311682322444) (lf 123710025195679) (lf 123710025195679)) (lf 3326235)) (node (node (lf 8117414157133615939724) (lf 126454307012636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194036617376) (lf 9150639026026098540640) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134155788370084) (lf 7453277323980437848090) (lf 134155788370084) (lf 134155788370084)) (lf 3260753))) (node (node (node (lf 73735) (lf 10470088732) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 105558888153142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 1103490771497566246) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 999917876343980080) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580074636) (lf 8486484164185122619456) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 2040025) (lf 8781397851398063046664) (lf 2040025) (lf 2040025)) (lf 14093884496544902398014)) (node (node (lf 14563942537) (lf 1144034161180262490) (lf 14563942537) (lf 14563942537)) (node (lf 12013887643) (lf 8634085149367948017748) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401457348640) (lf 118756651892748) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522857)) (node (node (lf 12819112095) (lf 8634103132980131954716) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 1103473177297993736) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 118759605141536) (lf 135805726941383) (lf 135805726941383)) (lf 3539291))) (node (node (node (lf 614411) (lf 1116978478555529244) (lf 614411) (lf 614411)) (node (lf 7046750245) (lf 1035944469373550646) (lf 7046750245) (lf 7046750245)) (node (lf 15101206673) (lf 16443441336) (lf 15101206673) (lf 15101206673)) (node (lf 2023603) (lf 122058139566174) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 15033171979) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 123159530176596) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 891787499989942280) (lf 122610245066907) (lf 122610245066907)) (lf 3293443)) (node (node (lf 10537361555) (lf 1117019160754192486) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956079) (lf 1026943867054456918) (lf 69823350956079) (lf 69823350956079)) (node (lf 1013430876934635680) (lf 6494001592850987663380) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3522869)) (node (node (lf 87046201075363972919820304) (lf 1144008871808253996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687883331) (lf 1103486371706159116) (lf 56630687883331) (lf 56630687883331)) (node (lf 59930564976683) (lf 7453277329477995986980) (lf 59930564976683) (lf 59930564976683)) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 9150449846254446313516) (lf 12953329823) (lf 12953329823)) (node (lf 15503777987) (lf 1103503963892465676) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261609034) (lf 909828290805055524) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1155085) (lf 94561624227851) (lf 1155085) (lf 1155085)) (node (lf 7046832165) (lf 123151745466422) (lf 7046832165) (lf 7046832165)) (node (lf 6107603027) (lf 134706147819630) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 118760007335998) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 15436177510) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 139652204838996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999920078253801626) (lf 999873891047030792) (lf 999920078253801626) (lf 999920078253801626)) (lf 3383707)) (node (node (lf 14698143899) (lf 1144050653854679160) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719070564040734) (lf 1053967664244621398) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6778806307) (lf 101165002719252) (lf 6778806307) (lf 6778806307)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 9371900847131911159852) (lf 3422871587) (lf 3422871587)) (node (lf 118760544960648) (lf 1103472078994309146) (lf 118760544960648) (lf 118760544960648)) (node (lf 69826438324327) (lf 792724800862027814) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253963) (lf 442379) (lf 253963) (lf 253963)) (node (lf 15772016811) (lf 1035953265466703926) (lf 15772016811) (lf 15772016811)) (node (lf 51132995510293) (lf 6493920521460625080328) (lf 51132995510293) (lf 51132995510293)) (lf 17114783975)) (node (node (lf 10537312403) (lf 1008922874092453972) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 128657893703776) (lf 1466419) (lf 1466419)) (node (lf 1008927827197329564) (lf 7453178237092054122508) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3293455)) (node (node (lf 121506572230797) (lf 105563585773596) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 9150621008329054142554) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930430971973) (lf 118757322981398) (lf 59930430971973) (lf 59930430971973)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 368677) (lf 9150593961442522431532) (lf 368677) (lf 368677)) (node (lf 5436465223) (lf 1103492970386636836) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485287) (lf 999917875672891430) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433759) (lf 139647037456438) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 139650862661696) (lf 97318390292645) (lf 97318390292645)) (node (lf 12618104422856248672326) (lf 7674584199774221926408) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 893021)) (node (node (lf 14563942551) (lf 136348502523990) (lf 14563942551) (lf 14563942551)) (node (lf 11437512780695877238806) (lf 1053958868151484500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1144037465621479630) (lf 7453277316283856453644) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522845)) (node (node (lf 2214846487) (lf 8634031075386093895708) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 9150639028225121796196) (lf 5570601027) (lf 5570601027)) (node (lf 61029942616103) (lf 999917874867585050) (lf 61029942616103) (lf 61029942616103)) (lf 3490133))) (node (node (node (lf 1237127) (lf 85770967367708) (lf 1237127) (lf 1237127)) (node (lf 6912663591) (lf 14630469686) (lf 6912663591) (lf 6912663591)) (node (lf 14966972615) (lf 134702523826218) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 118760544862278) (lf 1007667) (lf 1007667))) (node (node (lf 10805715085) (lf 1144019867529101376) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 8486529200181396406336) (lf 3154468903) (lf 3154468903)) (node (lf 50033349713947) (lf 972874285662470152) (lf 50033349713947) (lf 50033349713947)) (lf 140203773386943)) (node (node (lf 972878685320429716) (lf 1144037459110920203) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 104465551409306) (lf 9371972926716181774420) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025212065) (lf 7453178241490100633620) (lf 123710025212065) (lf 123710025212065)) (lf 3440941)) (node (node (lf 12819095703) (lf 9150638988642703196188) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 1103490769484300296) (lf 55531042021381) (lf 55531042021381)) (node (lf 1071983720075411622) (lf 118757994070048) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 123156845821996) (lf 12953329821) (lf 12953329821)) (node (lf 14564253893) (lf 738671711003901972) (lf 14564253893) (lf 14564253893)) (node (lf 131407411962059) (lf 101166076461092) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9887652997286160605194) (lf 954857684640038923) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1333122666856742920) (lf 136347495612470) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5839151171) (lf 134704671539270) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 8781650087062056714310) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 16643981319) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 15435874390) (lf 4362477613) (lf 4362477613)) (node (lf 6510321755) (lf 6124985642184786214924) (lf 6510321755) (lf 6510321755)) (lf 3260681)) (node (node (lf 18143888236565) (lf 8486276978811053899804) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117039) (lf 1117021358502264918) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504023779) (lf 118757188763668) (lf 15504023779) (lf 15504023779)) (lf 3350935))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 1035922479141011500) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1103489671583268896) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291503) (lf 909828290939273254) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044590002182) (lf 116557561364534) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 1117019159478976566) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531274456545656852) (lf 828744803935240200) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 206716307161192)) (node (node (lf 14295474325) (lf 1035944471588290644) (lf 14295474325) (lf 14295474325)) (node (lf 3691405331) (lf 128658162139236) (lf 3691405331) (lf 3691405331)) (node (lf 53332690001999) (lf 6125039685380314759180) (lf 53332690001999) (lf 53332690001999)) (lf 3227927)) (node (node (lf 103914654638221) (lf 9150449837458353291292) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 9372063002007264231514) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134568226422340206660) (lf 7305631313796454940698) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3162443))) (node (node (node (lf 11074117765) (lf 136348502523915) (lf 11074117765) (lf 11074117765)) (node (lf 6778298373) (lf 9150611975841031946284) (lf 6778298373) (lf 6778298373)) (node (lf 6375989323) (lf 134701181108260) (lf 6375989323) (lf 6375989323)) (node (lf 16040730801) (lf 8781650069469870669862) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187857) (lf 12885426187) (lf 1187857) (lf 1187857)) (node (lf 103915460059277) (lf 8634031095177303195712) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101272277) (lf 6494001586253917896712) (lf 15101272277) (lf 15101272277)) (lf 1810621)) (node (node (lf 10805747849) (lf 1008926172627337306) (lf 10805747849) (lf 10805747849)) (node (lf 12819341483) (lf 8412697198885266473044) (lf 12819341483) (lf 12819341483)) (node (lf 1144037465621381278) (lf 7453340366678639755276) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3277089)) (node (node (lf 4228112411) (lf 1116978477548617756) (lf 4228112411) (lf 4228112411)) (node (lf 6644359235) (lf 9372063010803357253738) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 828753601639006240) (lf 61029808136231) (lf 61029808136231)) (lf 3424599))) (node (node (node (lf 1188959098322862084) (lf 1008892084880637963) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95668720124038) (lf 15704342582) (lf 95668720124038) (lf 95668720124038)) (node (lf 1513262256791076880) (lf 134704671359024) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13651140118577370775602) (lf 118760813297738) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11879456905) (lf 14228217940) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 8634112159970596012096) (lf 7449468967) (lf 7449468967)) (node (lf 104576584816600607743361050) (lf 118759604944904) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 140203706269886)) (node (node (lf 1269787) (lf 1117018060974129252) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 9372062998708729348180) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961569) (lf 7305631310497920057364) (lf 123709890961569) (lf 123709890961569)) (lf 3178801)) (node (node (lf 1318945) (lf 94563771793452) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1103463281961631756) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 972868789983297572) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 123708011454621) (lf 136350985551916) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564253833) (lf 1103496267847827476) (lf 14564253833) (lf 14564253833)) (node (lf 130857656139978) (lf 891802893152731172) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 6346382602072256233604) (lf 1026915282369413164) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 1035947767908483126) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916739) (lf 134704133898320) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 122060287049822) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 17046757502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 123159932829786) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510321693) (lf 7305577262904345001996) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 51129505521685) (lf 864776894657511452) (lf 51129505521685) (lf 51129505521685)) (node (lf 1144019871287591070) (lf 8486511200076538052698) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15772475619) (lf 828753600967917590) (lf 15772475619) (lf 15772475619)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 8412697176895033917484) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 134700912672800) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114718443) (lf 101166210678822) (lf 17114718443) (lf 17114718443))) (node (node (lf 1433745) (lf 119855827861558) (lf 1433745) (lf 1433745)) (node (lf 59926672416805) (lf 116561118134336) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406084) (lf 6051252706886319079432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905708437688)) (node (node (lf 47832446984211) (lf 1144030862645379156) (lf 47832446984211) (lf 47832446984211)) (node (lf 20669939732) (lf 136354877866086) (lf 20669939732) (lf 20669939732)) (node (lf 69825498701855) (lf 7453205258689818394636) (lf 69825498701855) (lf 69825498701855)) (lf 3195163)) (node (node (lf 6936696433977169445004) (lf 119857237147676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194305118384) (lf 9371972933313251541088) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422339960868) (lf 828753601236353050) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 85771235541020) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642914) (lf 9371999926323713490988) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 15973613744) (lf 118759605272624) (lf 15973613744) (lf 15973613744))) (node (node (lf 5435957261) (lf 105562176667712) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 1026926274868330560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711950553) (lf 972868788104249352) (lf 16711950553) (lf 16711950553)) (lf 69826438225983)) (node (node (lf 14563844233) (lf 1053962168901124186) (lf 14563844233) (lf 14563844233)) (node (lf 12819259563) (lf 9371927890719907987540) (lf 12819259563) (lf 12819259563)) (node (lf 53332689952801) (lf 909804097522712588) (lf 53332689952801) (lf 53332689952801)) (lf 3309863)) (node (node (lf 6375858207) (lf 8412724189696705167388) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 675614719150833672) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118569510) (lf 8191102054232423186464) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3440987))) (node (node (node (lf 106507) (lf 1035913685531148316) (lf 106507) (lf 106507)) (node (lf 1035923583015338118) (lf 981901273039798326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712335) (lf 134703329247300) (lf 1712335) (lf 1712335)) (node (lf 2007219) (lf 122060287705182) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 14630469643) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 9372062987713613070400) (lf 12819243183) (lf 12819243183)) (node (lf 121510733439179) (lf 7453376393276635529224) (lf 121510733439179) (lf 121510733439179)) (lf 3227907)) (node (node (lf 87421711769747) (lf 1053968765702455398) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211759) (lf 1053962166686400598) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764448) (lf 6125057704176870785044) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424565)) (node (node (lf 53330676293649) (lf 1035922479140749356) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182341) (lf 1103473177566429196) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 828755800930730020) (lf 1925227) (lf 1925227)) (lf 3408231)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 123708011454609) (lf 8412670155297269645356) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564335753) (lf 1103478675795738646) (lf 14564335753) (lf 14564335753)) (node (lf 7315742821) (lf 999889284209819684) (lf 7315742821) (lf 7315742821))) (node (node (lf 774704907278172292) (lf 1116987274916986924) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11611234467) (lf 1026943867054456886) (lf 11611234467) (lf 11611234467)) (node (lf 981901281160872082) (lf 134706147213416) (lf 981901281160872082) (lf 981901281160872082)) (lf 7986798647)) (node (node (lf 1946329093) (lf 981901276059746388) (lf 1946329093) (lf 1946329093)) (node (lf 12953460909) (lf 136354072559706) (lf 12953460909) (lf 12953460909)) (node (lf 14832853149) (lf 6125012663782550487052) (lf 14832853149) (lf 14832853149)) (lf 3162383)) (node (node (lf 10478164982626875768844) (lf 1008892084880850972) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926223028256) (lf 8634103167064992415834) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731139264581) (lf 999900282413105174) (lf 57731139264581) (lf 57731139264581)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 9371927868729675431980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1053962173196812426) (lf 134702523777060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 972886382303821862) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 126452897726518) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786292772) (lf 125357211287616) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834291348) (lf 6125057697579801018376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1007723)) (node (node (lf 10671546515) (lf 119856096297046) (lf 10671546515) (lf 10671546515)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202833862863) (lf 828753600296828940) (lf 140202833862863) (lf 140202833862863)) (lf 3375389)) (node (node (lf 8117414155484147122316) (lf 128653330300956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869298094524989600) (lf 9371999954911015813216) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099004218327990436) (lf 118759605092378) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673))) (node (node (node (lf 188423) (lf 10469212171) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 981890277923356726) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040730831) (lf 1103492970520854566) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 118759067811888) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1026926277485690944) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 8634058116775067467840) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 7305676339897124077576) (lf 1794139) (lf 1794139)) (lf 14093884496544365527102)) (node (node (lf 14564139169) (lf 1144034160575987723) (lf 14564139169) (lf 14564139169)) (node (lf 104466222563498) (lf 9150593983432754987092) (lf 104466222563498) (lf 104466222563498)) (node (lf 1585320401457250336) (lf 1071933684510949388) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195179)) (node (node (lf 14966595743) (lf 9150611967044938924060) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 1103478674856214536) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 101165808025632) (lf 135805726941351) (lf 135805726941351)) (lf 3318163))) (node (node (node (lf 1155211) (lf 1116978478823964700) (lf 1155211) (lf 1155211)) (node (lf 3288653833) (lf 1053958868151468086) (lf 3288653833) (lf 3288653833)) (node (lf 1712273) (lf 14497022075) (lf 1712273) (lf 1712273)) (node (lf 1859795) (lf 130854232637544) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 15033524320) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 8781541966586139164680) (lf 122610245001371) (lf 122610245001371)) (lf 3318163)) (node (node (lf 120407060603027) (lf 1144040758250029158) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956063) (lf 1035951066443415638) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 828753600833699860) (lf 1859683) (lf 1859683)) (lf 3359031)) (node (node (lf 10625756967207516225552) (lf 105564659515436) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687948871) (lf 1103489670241091596) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076801099) (lf 972874287541518372) (lf 61030076801099) (lf 61030076801099)) (lf 3391851))))) (node (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 15100813471) (lf 116559775957036) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 134699570495500) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261609002) (lf 936849888569327652) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 80999653353768227677749252) (lf 11543830572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046733833) (lf 125351037157430) (lf 7046733833) (lf 7046733833)) (node (lf 5704933443) (lf 1103496271069052996) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 999917877820375110) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 15704342535) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 14630469718) (lf 1450033) (lf 1450033)) (node (lf 990912328639266970) (lf 8781650052977196253192) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178761)) (node (node (lf 14698111123) (lf 1144050654123114616) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 1117018059967332438) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 8191246162823429537812) (lf 7181492323) (lf 7181492323)) (lf 3162431))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 981879282807259180) (lf 6644097059) (lf 6644097059)) (node (lf 118761216065672) (lf 134700510019610) (lf 118761216065672) (lf 118761216065672)) (node (lf 69826438324303) (lf 855785095410728998) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385035) (lf 1138742) (lf 385035) (lf 385035)) (node (lf 15771984035) (lf 1053967664244621366) (lf 15771984035) (lf 15771984035)) (node (lf 1531274456545771588) (lf 7674512142180183867400) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 139654621749478)) (node (node (lf 14295408787) (lf 1026937272333533268) (lf 14295408787) (lf 14295408787)) (node (lf 450611) (lf 136354475212896) (lf 450611) (lf 450611)) (node (lf 1826911) (lf 972862191302819852) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 88521223348365) (lf 864776896133988380) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 9371981937213971415130) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430971941) (lf 6125039693076896153626) (lf 59930430971941) (lf 59930430971941)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 6778363941) (lf 9371954890327439704108) (lf 6778363941) (lf 6778363941)) (node (lf 6376005711) (lf 1103496268921569316) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485263) (lf 118758396723238) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695903) (lf 139646432886795) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 954868679890862144) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104422856248672278) (lf 972867688592605192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 208915397443676)) (node (node (lf 12416376969) (lf 136348770959446) (lf 12416376969) (lf 12416376969)) (node (lf 11437512784544503480342) (lf 1117009263874195540) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008928926708908190) (lf 792710507210866700) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178785)) (node (node (lf 4228128799) (lf 9150539909450900865052) (lf 4228128799) (lf 4228128799)) (node (lf 6644342851) (lf 9371999957110039068772) (lf 6644342851) (lf 6644342851)) (node (lf 57731273252903) (lf 6125057710773940551712) (lf 57731273252903) (lf 57731273252903)) (lf 3539285))) (node (node (node (lf 1368199) (lf 85767678558219) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 15033172022) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040714439) (lf 134702523875376) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 999907981276201030) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 1144019866924613643) (lf 11879456909) (lf 11879456909)) (node (lf 4228243499) (lf 8634103152771341254720) (lf 4228243499) (lf 4228243499)) (node (lf 104576584825608357357961290) (lf 792708308187611144) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140204243271902)) (node (node (lf 972878684649324680) (lf 1035953267949748324) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1581245) (lf 9371981933915436531796) (lf 1581245) (lf 1581245)) (node (lf 123710025179345) (lf 972862191839690772) (lf 123710025179345) (lf 123710025179345)) (lf 3457325)) (node (node (lf 14966579351) (lf 9371999917527620468764) (lf 14966579351) (lf 14966579351)) (node (lf 1459221259480481796) (lf 134704671031304) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1108012517094375590) (lf 6494001601647080685604) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 15100813469) (lf 125355869110316) (lf 15100813469) (lf 15100813469)) (node (lf 13356277897) (lf 1103478675661520916) (lf 13356277897) (lf 13356277897)) (node (lf 131407411962027) (lf 1071957877390688292) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95117487743109) (lf 981879282806915079) (lf 95117487743109) (lf 95117487743109)) (node (lf 1333122667527847944) (lf 139646433148982) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5839151123) (lf 134703462809670) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 999917878088810570) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 16644104312) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605713) (lf 15704342614) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241869909) (lf 6272559594774731063308) (lf 6241869909) (lf 6241869909)) (lf 3326217)) (node (node (lf 18143888236557) (lf 8633850931400998748188) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117023) (lf 1144042956669141078) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772459235) (lf 972865490508840982) (lf 15772459235) (lf 15772459235)) (lf 3375425))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 1053936877918928940) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 1103496268653133856) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538450182222) (lf 936849888703545382) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1187979) (lf 9060401206) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 1117021358502264886) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 7674521149379438624776) (lf 119311307530437) (lf 119311307530437)) (lf 25233924214)) (node (node (lf 14295408773) (lf 1035944471856726100) (lf 14295408773) (lf 14295408773)) (node (lf 1466531) (lf 136354743648356) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 6272613637970259607564) (lf 69825498701911) (lf 69825498701911)) (lf 3277079)) (node (node (lf 121506840682637) (lf 9371810766343270563868) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171361) (lf 8486529217773582450784) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134568226422340206628) (lf 7453205266386399789082) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 774704907143184412) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 9371972904725949218860) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731147) (lf 1103512761596231716) (lf 7449731147) (lf 7449731147)) (node (lf 1949904) (lf 792726999885283370) (lf 1949904) (lf 1949904))) (node (node (lf 1140957193) (lf 12886040640) (lf 1140957193) (lf 1140957193)) (node (lf 103915728511141) (lf 9150539929242110165056) (lf 103915728511141) (lf 103915728511141)) (node (lf 16711885013) (lf 828753600028393480) (lf 16711885013) (lf 16711885013)) (lf 16376365244)) (node (node (lf 12416458901) (lf 1026940571136852058) (lf 12416458901) (lf 12416458901)) (node (lf 12819341467) (lf 8486484175180238897236) (lf 12819341467) (lf 12819341467)) (node (lf 1144036915530023070) (lf 891789699013197836) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326241)) (node (node (lf 6375596059) (lf 8412697168098940895260) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 134701181263908) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 7305658338692754096160) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490135))) (node (node (node (lf 1122437) (lf 1026906483658555403) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 16643981366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 184723389923344) (lf 1103503966308384816) (lf 184723389923344) (lf 184723389923344)) (node (lf 2023669) (lf 111063023288394) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 1106006) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 9371981922920320254016) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825607806998102042) (lf 101164197412872) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162371)) (node (node (lf 10404098780955983101962) (lf 1117018059967332363) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559197) (lf 1008926169741606998) (lf 12953559197) (lf 12953559197)) (node (lf 123709890896033) (lf 7453205263087864905748) (lf 123709890896033) (lf 123709890896033)) (lf 3309873)) (node (node (lf 35736342749213) (lf 981879282806997036) (lf 35736342749213) (lf 35736342749213)) (node (lf 15369674949) (lf 1103466580496564236) (lf 15369674949) (lf 15369674949)) (node (lf 7047274597) (lf 8191102056431446442020) (lf 7047274597) (lf 7047274597)) (lf 3424613)))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (node (lf 12953329809) (lf 139649520484396) (lf 12953329809) (lf 12953329809)) (node (lf 14564335813) (lf 134704671129620) (lf 14564335813) (lf 14564335813)) (node (lf 130857656139946) (lf 936838889426518052) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 702640716170477700) (lf 1035922481624170540) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884478223274941366282) (lf 1053962166686400566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 134705074339934) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 1071978764487688286) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 17046683659) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 125358956118106) (lf 11879702701) (lf 11879702701)) (node (lf 6241820701) (lf 7453151215494289850380) (lf 6241820701) (lf 6241820701)) (lf 3260685)) (node (node (lf 10478164982626875818004) (lf 10469425180) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581121) (lf 8634085152666482901082) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 972868789043773462) (lf 15772442819) (lf 15772442819)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 8486484153190006341676) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 1103473179177041956) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1071957877524906022) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695889) (lf 119852807667723) (lf 1695889) (lf 1695889)) (node (lf 59926672416781) (lf 12885606464) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406036) (lf 6125039683181291503624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521802424)) (node (node (lf 47832447049751) (lf 1144030862041055243) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328146415636) (lf 139653412798566) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825364451415) (lf 972865489837752332) (lf 69825364451415) (lf 69825364451415)) (lf 3244315)) (node (node (lf 8117288054694580748428) (lf 123155772080156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 9150621011627589025888) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 125909316706469) (lf 8191102050933888303130) (lf 125909316706469) (lf 125909316706469)) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 864776899422322716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 9372062976718496792620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 101166210834470) (lf 14027448523) (lf 14027448523)) (node (lf 1704112) (lf 101166881767472) (lf 1704112) (lf 1704112))) (node (node (lf 2214731785) (lf 981890280943468608) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123788) (lf 8265123235300205346880) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1843417) (lf 8191102041038283653128) (lf 1843417) (lf 1843417)) (lf 14093884496544902529118)) (node (node (lf 14564139157) (lf 1117012563415990362) (lf 14564139157) (lf 14564139157)) (node (lf 12819259547) (lf 8412724220483030745172) (lf 12819259547) (lf 12819259547)) (node (lf 53332555735073) (lf 8781559983183671934988) (lf 53332555735073) (lf 53332555735073)) (lf 3408169)) (node (node (lf 10805829787) (lf 9150593952646429409308) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 1103469878763061256) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 747685506053357600) (lf 131407143526599) (lf 131407143526599)) (lf 3473755))) (node (node (node (lf 221195) (lf 1053928081825431563) (lf 221195) (lf 221195)) (node (lf 3288653861) (lf 1008922871206674486) (lf 3288653861) (lf 3288653861)) (node (lf 15101206735) (lf 134703463465030) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 14497022056) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 14630871130) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 14227783764) (lf 16040468655) (lf 16040468655)) (node (lf 121510733373595) (lf 972886380290555912) (lf 121510733373595) (lf 121510733373595)) (lf 3260675)) (node (node (lf 10671595675) (lf 1053968765970890854) (lf 10671595675) (lf 10671595675)) (node (lf 35738356211743) (lf 1117012562409111638) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714698912) (lf 6493992585651732906004) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473717)) (node (node (lf 10625612834976808796176) (lf 1053936877918666796) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276495052932) (lf 1103475376589717516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030211084363) (lf 765702103586127908) (lf 61030211084363) (lf 61030211084363)) (lf 3424615)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 8486457131592242069548) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118761216065732) (lf 134702523662358) (lf 118761216065732) (lf 118761216065732)) (node (lf 7315742765) (lf 828755801064947750) (lf 7315742765) (lf 7315742765))) (node (node (lf 139275) (lf 105562176487478) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 1035951066443415606) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 5704491029) (lf 981901273039798283) (lf 5704491029) (lf 5704491029)) (node (lf 11879686289) (lf 139652607492186) (lf 11879686289) (lf 11879686289)) (node (lf 15101305045) (lf 6272586616372495335436) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 88521223397517) (lf 1026906483658768412) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187619047604256) (lf 9150612001129799385178) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 59930162520133) (lf 972881983183503382) (lf 59930162520133) (lf 59930162520133)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1103486373316771876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 8191246172719034187814) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 126453166161974) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786292748) (lf 126456722931776) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232641470487) (lf 6493992579054663139336) (lf 52232641470487) (lf 52232641470487)) (lf 1007707)) (node (node (lf 86871553228934) (lf 125353654517846) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437260579116744491030) (lf 981901273039814740) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862815) (lf 747674510937079820) (lf 140202833862815) (lf 140202833862815)) (lf 3391773)) (node (node (lf 8117414157133615890572) (lf 136349911810076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 9372063005305799114848) (lf 1597507) (lf 1597507)) (node (lf 134155788124324) (lf 101165405372442) (lf 134155788124324) (lf 134155788124324)) (lf 3277139))) (node (node (node (lf 319495) (lf 10470121500) (lf 319495) (lf 319495)) (node (lf 3691307043) (lf 1026926274868150326) (lf 3691307043) (lf 3691307043)) (node (lf 13893198023) (lf 134704671277094) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 118760007991358) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1035933476740448320) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 8412724209487914467392) (lf 3288719403) (lf 3288719403)) (node (lf 51133398278219) (lf 828759097586614280) (lf 51133398278219) (lf 51133398278219)) (lf 140204310388959)) (node (node (lf 14564139145) (lf 1026943867054456839) (lf 14564139145) (lf 14564139145)) (node (lf 104466222563482) (lf 8486529211176512684116) (lf 104466222563482) (lf 104466222563482)) (node (lf 1585320401323032608) (lf 6125012668180596998164) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244331)) (node (node (lf 10671579287) (lf 9371972895929856196636) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 134702523547656) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 972881983854592032) (lf 131407143297191) (lf 131407143297191)) (lf 3375457))) (node (node (node (lf 1269899) (lf 1144000076319801372) (lf 1269899) (lf 1269899)) (node (lf 7046832167) (lf 1117009263874179126) (lf 7046832167) (lf 7046832167)) (node (lf 15101206673) (lf 134705074077790) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 972886383914434622) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 15301640203) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 936823496263729160) (lf 120410684874907) (lf 120410684874907)) (lf 3416479)) (node (node (lf 14698127515) (lf 1117021359509012586) (lf 14698127515) (lf 14698127515)) (node (lf 11732417495893667069982) (lf 1053965465221333078) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 7305658332095684329492) (lf 6913040483) (lf 6913040483)) (lf 3408183)) (node (node (lf 10805829789) (lf 8043645201829859950636) (lf 10805829789) (lf 10805829789)) (node (lf 12027664488512300269574) (lf 1103490769752735756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076801067) (lf 792723701350400036) (lf 61030076801067) (lf 61030076801067)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p30808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cea7ebc1c31fad09b6033826c9ef31afc7bc46db8d761b6a77ac0811de93bc60408ef0886f020c21b409d80fa02722ddc6870b7510e60418438887b020c21e427180ce09c2137c06704dd09ce03382728553020415444b78d1212da09fc065027d025603e8094813701f404d45bf8d0e16fa2dec6870b7912f634484bc89731a2425c44b58d1212d225dc68909751ad634286b49d4701fc751418980fe06227edc6a31df909d603382749fb30c0c3ae4fd780ee03ec0c6816e9fab165c0154d6f8eee1d9e4068766836f0db416941b5836e1b340da4d179ade063c0c68d169adf34d40c88d6e9d9315ac764431385c20c4a204c06908111e2639687889fa707742a64fd18c6a1bb27e7c52f144d3f36388873390521cca12ec25d04d53f2e07c81389f9316a45bd4fc7804e0fda7e2c07f03c63ed27e1c10500553f061248eae9f7f07640654fbd80520fda7ddc0b3016e153a7dcc6991d61139617e864a89c313942708eb08e47116c32940ad8e4602b27a5c0d11e953ede07a845901953ed607a845b01953d267a4808a8e53201c3944fb3873207da7d8c0cb01ce03c40df4faf8f461c1a21dc08308753cfe3da84708f5f20ac3d747a781020bc40654721863e032a38ec0ad1e7e04ea002c0ad0e3a1c8441488190e0e1e9c036800507fd10fe041843e9f5b019c17980ca9f37016c7cd4fab88b6153a7d4c4690a9d3e9e2fe8eb09f4b1a7c758443b88ae10ea7d1c02f01153e86221805b079210027cfc05b08011bc605686f10e393e7617e85e70c953e6e002806c8e4f1c9c0564f9980b604ea7cbc5551d7d3e5638587b89f271c740564811906220443364f91863a0ee27c7c05b006a01b27c6c55508e11e2e403878a9f171cb439b471f801602b438f86f28ec31f743b04f8985ee192a3d0c8190f413e1e11682d68f571e343d54f499e9202b27c2c22d04a53ce60568f3902dd3afe05684711d7e1c727c1c2f70c9d3e067b783a09eff3d5c0fb4f7d80b6033c043806d1ef71c2c38a4f798a1a122c29484e89eef14a45da4f2f80ce3cba14ac07905293dd618683a09ee71ef43c6871a9ee3039c16883229e9f01f407382d11e9d3dbe40f879284db0bcc13646ad8d5a3db6363881d106220ba3acc80d0eb13cbe1798f2e9ed73bb42ad4f698d1a1ab27b3c83f0fa720c43e94f658d261ab41a0827f07353d8e1838f618c46194240fc821103d1c9639280ac9ebf11e42bd4f5d8f9e1f9c42247c190621f0236dc6970a5e1b6a37fc6ff0d8d3d6e2f68eae907720f441d8f209eb31214758475d88ba032a14bc297015a1c7c3ae4f578e961c2e40c870a9eab020c21d4f5386663d4678f86ac813301f404c471390561c4a758c66d0d8e3ac440747058e0a1b6a7a7c04d01293d36415875c9e97070c0c780ad01123d2638e88290e2126364c6824b13b13d1e39080ac9e8b20643d34f4381063d0622b80ca8df31be4056472d90321cb279fc72d10321c8237cc6f90e451dbe056872506261bf637e876e8e5720a43954f33815a3ccc3834f3d80ce09b239cc8070e711cbe3d187468df31be43978138812f01f404b4f3b839604e239ac82b0e691e8e41487a29e731cd438fc82b0e3d3cde3a381f89e6b02cc19147538e5e201c3a947fd8e5620a4383475590621ff212ec755015a1bf4392425584aa004c12e4f3390521c72798c06705fe3cbe115826c9e5b1a3436c8f2b9d4e1aaa794c0150052094a793c6950db21c1641d8705105b20b436347858c761ba2381c7030f093c9611a82370d051ade1328d968d67134c34283490d6d133e34284cf0d653c8e08b81629e431a347874f1f903a1dce41887728e03207c380879307353c76183839a8de31bc43da846e9e3703242a64f199da200aa78bc22d009a095a78ac6990db51e3e3c7877d907a1df2789c4db1df93c460f9839c9e1f1aec36d47758eea0e7438087929e1b20ec41e87709e170cd4769c6c71da61dd2784c46b0c9d3c1e19382650681204e409866c8f8720843e147d18fa220f439e4f058d421ba2781c83d0fa13c063e8883d10353bfe07883229dfb1a1435947c9907a1f2277dc35f06c20cbc1544ef990421dd277bc3210632032a77ac23b05fa0aa2779c36f0d9d3bc617c82a89ddf1564776c81f10421f8a2dcc6870b713bae34c837906813ba624184a69dcf08bc11683629dcb0d7c1b18081045a0bec1544ee387160d7a75ec3d51d793b86041845f07aa10fa76fcb030be62bf276ec36906c51e1e05980b70a8d1db6170831307021db441487869db70db43674ed9900e1cba76bc0bd018600aa76ac6c70fde3b4e41088329da308bc11886829d9f01a435986a308113b36327865705ee3b2e23480ca9d93116c763c1dd0a8d3b1605880bf043d1ae626a86b89d871a1435c4ec1818a087a75fc8290f693af6041845f086d3ae62b786ce8a93020c1e88eb88a8b152406385449d7707742b5845b0a953ae622b84369d6f1b1c1cd882f10621e4237fc8330e021dd441786ff103a3a7275ac4e71d671b1c3e88eb1907a20b2757c6ad0b5e3ab640e87ed90621fb2755c50d09d111ce2398ea988f6032a753c81b1d4b20f441d4ea382260622750c67d0cf2179c2f0830104d93a7e34986ae892f125424b802a9d3b1abc32f833284eb08cc17c82749d37143435f85290916139a74cc2650515) (ReplayFast.packedGroup 6 0x201c4205089a1121efa88fd0bd094d447631a86529a6f064469b511785e6445a15cc7730fce0ae419c4f278d76187c3128f26a2371a0c11d8362a2333a6c29487d30fc2156a88bc22b04dd3d267a48371012d445607883b30645444e03d844d0f5944461448e34a21f039c1638098a21b1a5436c510b81e244260ed80caa20f03c4882c1dd0195440e1788615055144066a580371b0920ee41d881aa1ff3ab435550fd8b0216ca87dd0ef019601fc1b150379eda3a7a7b3d03707fd0d1e7b384e8867f0cfc32f8346a1f3138c21750f7839603fc0b750f585ea0c8a879cf9508dd43c63f28816a1df020417d80caa1db14740de50eb8aca06bc10f50e98f220e7238ec05d0e393e2e0e5816f1f1604ea873c4530b861002872c1df021604fa871c65b0dad438677c8792a1bf20fc2c38810a1bb15fc2d750db890612a286bc48321ad43663f28844a1af1b6c25487c31081435628f86cea1a7147c25a50d186e60eda867c2fb0729433624984b4a1971d140cd50c98d0a431e1b886cea18b3bf4861c6770b75430619390bf8ef60cca85ec7c5102d42ee0f68574a1730c9c1bc90b787363bac13b8332a16b14ac859c50d0ab542c628d8493096d417e30e905ea15f1f043f685ad0cce129a277c53709dd42b624984baa15705fc0de50a98a5e156a853c0f10ae6077476650a5864e0de41a150a3901e200430450a185423b7284fd08b095142761b586cea137163c30a50998cea1b3a84bc215076d42561b9835ea1271474847509187c212d2847c17f0a0542361f785b889d714ac275508b8f8a209435750898f8612a2843c68d0d5d421640e86aea107207c254865d0d5d42062c985910055415e28a9056a0ff124c2804721862e1c8283ec3690d9d412e287904aa0f7190c06542139ede0e72101c2130406032a83cc81f1d3d41de2668572a0eb04b425b5073823e066a838c801101d41be1508616a0db055c0dc506b8d8e196435750698b1e16ea833c2a106b9419618e8652a0c718d43745061845a0aa282fc07b00f2413282ecf6d0d5d416e8278740a0b31b8c1af505780ee01d482ac1f30331414e7bc90518faa413e40f86ae9d53116c754504d8b021822825c48509d9412603d844f0f59411e03e80e5019541160088252a087013c04b504180a2096281fc193010d40f63438258a077165430a5039806a100481bcfaf00d940d603f853d0a72032c00c81889d4713ec751503389ae15e2818c1d1067a04e2817c0d50076022a816c04f01313f562cc8fd4a05713742a3502988b61532813c5cb1021176e0138107021210242ebc5d70bb61a0a1ecc5230d9d0f5e1ec83d70d053ce603c82e71e7140961d886cea047190437350218e721c5c044501f888e1eb2769ced3066d405e0179016a03b01940f280ca875b0eb4367501b805e403280cc70f0f7a11c280bc18f011140560258098a027163c2dc50118c6a1862807c2f706453efe0328fbea01b3fc4036500b8afe16ca804c2e91e8d05ce26e8172a00f012c04b4fff81ce01347ff47498e6a1d240fb500586e20b62801c3890195400617a81e91f693ffe16880989ffb07a47654ffb87820ffa7fcc63701953fde081813e9fb307940328fd89feb11942044ecb86063b2a7f9c58f0c353fc6384871301111d4e19987730f220e6a135c75304d53fbe09d8fed9db21bda0d8c1b10d9d06ce07481b3012d3fae34286ce9e6f1eb479b4729831604ca091c1230e521bda7f4c3cf08113f9e02680969fcb3b4412d4fe38df61dc27f0c3c10801116622c84089fbf010c04b4fdd8f321b1a7e5c4790cad3ede372830307293e8e76a85b29f3f039404c4f99898a1f3c3a84f93809a3e3607480969efb1ccc0b74f4981d20262796c6c71e2b1e641ce41ad835a06bc3674ecf839e1eb2755c44908dd20f63be87709073205c3f28558906f01d47a447058d761c1241ac0db08d920ce2238f8c906301d47be482f8d0a3b3a415c1c51f9520a60348fb6904307147cc4819888a3e7a40ac0751f45204e0288252901b1aec796480b8d763c5235cc6850d7101b602d806c8c171af430546098d7a1822303c6bd0c0d181635e860489df1afc27744eb8d7e13aa273c6bf09cd05be03b816e811701d4045417180ee05c20b9c07702e510060308400810f01d4043443180f610c21ffc06107fd100e030840284d7017c135413b80ba04ea09cc05d027110be03d842e811301d4044408d80ea023236bc6bb0dad13b635f84ec89d31afc27448098d7e3aaa36cc6bb0db11b7635d86dc900f208440947f790421fda3e6c8210f991e0641087808fdf20843f747e7906220523b1c8310ec51cfe418873e8deb206437a47ad90523e4a377c8290ddd1e6e41487ac8f331e6c3cc477b8f361dea3b5c79b0ed51d6e3cd875a8e8b1e6c3a247e58fce1f923ecc7e70fb11f3e3f387ce8f8b1f9c3e247438fce1d0a400c80d10011fe640687f88fe320343f846fb907a1bea114c83d04511fee41e87fa8f1b1e3440547bd8f1a1ef23eec7dd1011124640384908e9b201c3a646f390561bca3cfc82b0f3d1b1e41c86c6902f20dc3634815905e1b1a407c8350d8d1efe41986c68cdb205c3364751902a19b237dc80f0cd912463df849084531d44114400b8df6002a37bc6f700151bd637a800a8de71bcc00546ef8dde002a79dc0ff00ba)) (q (ReplayFast.packedGroup 6 0x49c635086eaa4df075c10f526d986a326c2aa8c94a4d70dcc1dc52658d7a187493252698952499e3358334a4cb16048514d6b823e35aa931c6bb24c31a3482e4f6d9eda1ac292fc34b18f548ee24191608f67113c3d94f39839a3ce28c0c5ed23013e6e06d8f9aa2cf17c48b3503583c640d22edc4670bb548e633f923aa3fb03c491c4ecb80fa3b2a01cc03923f9497606a8088a1d70774875510b85ea442a7c5c0ff1f1540fe01b903e89df122c27744eb8a1a13aa80dc0d5203520ce06f8832906300bc418524d8a3a4932921c51b2485496e11a8270a44b110c912521f83c6487a92cc1e3241d47fe01b91fea1fb187487e525786f2202a7dbc1e91f6d3d2628990da9deb03a47a4482b80ba20aa40ac0cf10293b8e1b38ee29d47078c75141b3809606ca307c60f1de949566fd92510131494e7aa843909260f4425d508f9eaa10e41ed908ea4a3004c00a924f8552032421c524d82fe1412925c17f2493140c34083629bf702d405b82a9005210e2670c46905fa032a661cce1198609f46fd4ce184ee09e46705247825a12ea922c67b06b9490e0bf9226a48308ac79e523f8bde091c31090dca47b0bcc1394007804a004412c4005800a00040038f66a4770d7c1b283691de948e61d9821ea46f08ac13852358cfe179a919c3330cd6129a3fec7fd00d93fde7fb816a9b6311a40f486e50a9534de02881329a4f349c69b8db0a463147c25b522f81ea03c42bc522d86c60b14772522b823e435a765c06301c63b2a7efc0e31fbd48a61168256a44f124c2814f2b8d1a3cac36b5225878610ba911c39506ce0d8a778c2331de1488602085a907cd487e23084fd0a95487612282491315431e29090c6a4370a84169521980ee03fc0e5871ea3031a3c2bf91810d55485e1938eb0a42b143c24284a6a4271b5c75386aea42318cc2f2520f89fa0622906c1c501ba1c72905c2530b79349e0c9818d1a4d482633c8efca40f01940b3520583a6130c09d52038162003404c520180d2003400d903d188547fe0c980d101113f3601f8fcca3fb0acc04551fb85da20da8fcc77b067147de34886aea3eb006400681329e3f1aac78f8334a3e709e472351f190763da28f7cf51228147b62f58940a3d7143c89e51e9903a479e3b99140844b089c11286faa3cb1ddc3ac828ca3c7160430e85aea3c316342dd4ce799ce33628efc87b03e623827a5c0771e9541268248706a3bb15fc2d645e98ee60ce22f2c5e90cee17926d6c501031134ce8ee8dad032234ca8eec193031a348a8edc6870d9d476634686d6a34b1a948d251d7879210ba8eac13302c1474e40e91d18ee60cca8e7c7c1239b1f848e5c5130ab547261918656a38f0dac8d851c5806a01b41f3879f0e11470e1b6831d07791d4e1938752a0730f0481c51bb9fc60cca745d1bb09b63a2a8e0c27704f233928dfd14506653a2e7458efca37b24b413288a89d17030c05f8e8aa377136c0338e4523720a0474a51b980c6340271dc3791c753a5e3508efc9d1b250413288ae9d171a842a64e4d9d16392c71f85c31c993a2e74b8e8b0b8a3a3274bc5c70b9a3a5a8dbc379101646d61cd91b38f32211a673c27719cd46c628e817f037132fe13f8cbea35f0b1419151ad871646ae1b383b8a35314743674deb9bd60a0466251a784fa09e46fc51a580d2019c31d85e8a34709e467f51a180d2019c8cfc58d0bcd467627b84369b531b2c6d44f9b8e1a1ea47cd83fe8c27184430985e0a3270da41af4fcd81aa073c0c884e301123f348c9519b8a3a06fa8ccc5230969465e3d087b0a32b0f4421b519381f606440b851919e4a3cf23d9c4310c621f743d9472580ba074c392518f87ba1a0a8c6c4fd1d7912c602983f70962109a8c5c10f027d462610986b0a30f1a0c8c2c4630c1a0f7421c5183901e2004302459d8ee21dec37d88270b3a1aaa8c0c81d0fda16b20ccc7d1033145fe1b386cea2fb18ec35286e6a2f71a3c3554459884a116421451798b0216b289dc65d0cbe44ea8bbc1db21dd45d633384a30b65435e28990d6a02b40540dc51738b1a16e28b8c50d0a56139a8b7c3eb07e600aa7e3c0111f8d0b0e3108247061a0b0a8b6c379073945ae26690b0a2d3013c04e516784ca38d28b2c7bf1df20cca8b1c7c9098d458634e85871d611e163528784a2bf15fc758515d8d421ad28adc6a30d6945660108f3ca1e343c42ad47518ea21f1425351578106020430f862110f23fcc43851558a8e1bb28a9c6330ca134be28c8d2ea2a30cd43bd88270d5d453e28888f6a29b01f400780810042452e12c82d8a29301f404082d6a28f16bc8a2c7f10eed450e1b6807d01020c7416b5141864e0cd289fc36f00fa01fc89f50cb822e06f24b3c5f10be6259a6b5d0cb0d8d35862c085ae9a5f020c03f85390a09343e0408d611a1e063c0c88d6a9a1f358403e80811a1e0634697513f8a4208540dd50838a26205c3df87c5210544be04180810c3e1884897513d890a12a289bc08300fe146c89b513b89520cd489cc77b0f8d44de2498506a26b003c01082529b5340f416c4d6180fa020403f8d1f1b52064c6b0513385b244c6007802104b141c68388606a25344a4355512f92163fcc480512d81060204808512b8d260d0c35791298e06209a893c52b09d13dee017806d1ef62052892c20d076d448e10781baa243) (ReplayFast.packedGroup 6 0xd2c19385ff134d4cf605a80c9062e10e416b8e51802a025a2ffcea50d1a1af4241852f0df647642ff8e50a6770c7499bc2d305ae013404b862981d2195a313c9bf1382217434686af103a206c3b98ea5132e0c9c1bc92ef25c20cd489586db03e207d4314862702361c7299ac4f5266a4cdc5615339847e16fa99bc11f265a2b1299ac60b023e07cc59e8a6f258b0de4962460b86d2182a1cfc7450f3207cc1b48edd06ba05b41b99055073e021418382d6a6674cc435e83690d8e047c3bd8339066a08fc19282d91dba02140b68d6aa663187459051cd95864c7c35e836903e61b1c08f87990e8a49e40ce816d010a0d8416b837323994c7e30e8b2ea54708fc16c460ba63e0c1c305932aa39b0c1c1cf51678c463c22841c6c7102e1f9c82e877b0f8a207432e868d0d623a7425385a913bd3e7630e89b8938b1af455e861d2105182e11f82d289eb0a4c5b4836908563e743439323239a45f427a931b20fa13dc951837322ce271457d8ab513622c0c78887910f261d5440f878115fe29842c3868f064e182c35585c50681459e951933122ce27945dd811f258d4cc6149842b22ce26fc8be811f15862c9c59a8a6f03e6161c8a087770ee620043c8860b26530e7431183730dd9459e8be827526520d2c8be899722ce26ea994d17d023e4ca41839333157e4cc452c5333823e4c7c5918a6726631a3c2f891eea6530a7494c8439003a009c99451cd9f3a0a748e6532f88724c9622b84630c9d473699291cd058a16ec1ee91850872115c327532d8d1a4b4298fc11f22764c7a995c11f22764bfa994c08322de16e42df83dd04a200aa993c23f06654c9699291e1004e0b1494c8438a64b16342dd85b904a20f4476b8438a647146483e531f83e63e0294cc45725314a5624d81870a05461e12490dc9f3b3e7494a8b01052610ac9324f9d86d2461c98d831d053a0a6498f8f9d23994c7e94a8369230e4c6c1498b690856499459d89bd1672047c346931f14d94c862c086bd137e27043468997064e201c24189b2a52b0da48c3931b16d24a545b08bc713b6047c553869926422f147f58519176245043bc87c51e922e12990c11f263d4a5657e8369230e4c6c14e829916d210ac9908f9d13722cc4595811f25293e7698b8f9ca6430da48c3931b16d22cbc4dc8b310d1a047c534931f864e454294ac293252a1ffc77c931da28229a298dc38b253a1bac27b92b78cf63b8a7cec6a31f3a4ada989c45708713e7623191851e7a3e728e6c6570ca2115c272518785262da41b4842b239a13d48c39265263e2c028c0c7790ef61f14363866309552bb68c08aeca30f4c6c57e44f58d0a1a849388feb0dce0d5427a9186a623499c25551cd852610ac8e68afd24ca2c028e6cb6906d210ac98e8feb0a320a4c9889265137a2b049328b0f164a473459d531185264c445738b85178e2ec44ed91cd890607cc297931323994c4655e82932642275498889cb13be14bc41f9257133d4c8608f8b2116162cc40f991cf8a5e473c7a4531d85262da4215931d263f49944de811f263e2ce285ed0bd09594c7e89d86af103a1dcc9339312a63b0a4c5b4842b26374c6c08f89b8a6372cbc89d86af103a2c2c2419312a63314bc878531787aa117c21c53158d02464a989c7c10952047c4de93118eaa41344dc4b698a3a05fc5b44f159e2a211a922d2450dd54c3e30e87e6a61b29d41bc8b54a617075c0ed8360a6131a1c83e514b801a006c8a5530786960582982c6bd0b02187476aced50b5d4c0e19391d2a3071af42c0861d23054c0603b8075120609d42e68d1ca5ff4ac435752fd8d1241f2963c9e515e207cc96352fba1b2156297cc0c707293bb62ad8eed0d553f0e04184b5096e0f447e152f78a5e2dc2979c3d125e54bd6346904ea5e7134c25a52f183e64bbe1bc8212a5db1a4482e52eb822e0cd2974c483100d4b9e19383369f033e0435752e58d222e22826c61d20994b8e3358332a5c31a641bc86d8a5bf07fc06552dd81e606ea96dc7d9108a1b5a961c6bd0b0e1a3c40892c2a5b30f7496bc3d10b714abe11d822d0b7541463469051255d4b561938fe322810dee1bd8836a5a70f842dc52d18d5e4b3e40e87730f8249a2966d13909513dbe1b98f6f0d5d4b2e11f83e10b794b268e986b0a58f0dcc55792c58eea4502961c81d0d554b0640e86b0a57f163495a52bd8a6e2dfa95dc1f303394ae685e84aaa56f3cf42f252b58d461782959c77106652cfe295852f167d4ac62f4881ca55f12148b852ad8d42408a955cea50db54a6e94d902296fb14dc5be52a98a5647c2953c05504b14a960f9914121c20e82951c6eb0cf6464a950c39325393f062f98fc0968b120c5a2529f802a096294ec6eb253719bc367529988c6194a7fbcff702d14a5e18d82da9fbb3f741cf483b90761aba94ac5870c4a182a949c6db21b2472a84fc11f1e912d1608f8b449edf3dbc7884b698a0619cc83e4b458d22427a4e2cb5b138a2b345b48b451e221a448278792a52307cc10951e9a3d23a7a947c7c70ef64502109c2131d3d4a3636390a30ef619a419a528b9df20cd2944c327250f201c3ff528583ae032a941c7bf25033be48a04f2b8b8e3caa851c6bd214549fe35d87e7103a3da293ec2fd0ca949ee0b2841b02c149e60f98196a4ef120c90b527585fa1942939c4110bc9))) (q (q (ReplayFast.packedGroup 6 0x18a47b186bd0f7e3be493a898893cf14741b5929b211d26c61a789a1032e279c08f8517165a45ec0c58a6d1426450412589b10ef610e43638029004e005412d81331819279e0cb834f085626cc4f34af78c46193a27ac4f50eed279e7b186bd023e145c363877b13ce460c31186e70d42450453749e7823e4c724ddc4d51df926ce08f8517135d26861b3931a89eb200437386230c090d3e0cb89a10a1626ec4d0819709ea26cc5828a071602142c98b8afd0496279c58186851fd645fc55a89b1087200a400a83db04b6140c57b834f14c243941bc8d931c26130c70849e795fa092c2c086c50d521a3476f8eae9367142c4d989bb8d0e27148bf91229367473428b89c1137a142c36186c5085626e42c089e7137e1a147f5917f136210e41ed83dd0a0626cc1a884830d2e1a0c3518997251226ea4f3c517137218a62c086290d8a279c3ff86050c461daa4d0ced31602065c5b48ed3032e26827dcc04d0139268621593171ec61af4582880f1002268457e91830c46193c3288457087200a413685e515fd3b4e27a91cd1da626f40cb8b691f7126ee4e089a113753ee60cb84f5239a3b4c4c486bd1f3a1efc3f789b9138242e44cb8581049645d41938fb8a4eb26e44cb92698496492e1938332a39b14741b5924a9da7065c5b48197239a3b4a8c7c3db231d47e68fc86c6a39b065c5b491cca41747842f28f2f0ca947360cb811f2171448e4d88438a1731af47b188170f8a1b1c3bd92689ec718748914b69a65e27160148015138926c606480b71ec526862c386250c09263e07a83228ed711e432744f5832e10ac1498b6909ea263c28589a10ed626c4401d2550106423c1b5817f037603240638efb041a0e523b5c6c515c62c045038afd209a092c401876b057a3d961838fca9343065c4c7850b1eca145c85c89a1210626f27b2c68522fe3d9285cc9bf21070dac0bf85030ce61b3a4d0c42b0526065c92a8b6909ea263c28585130a2e268482687ff0d52420c93a9320a107142c04189e7211e0dac0bf80c9018e0e5477d49e7903e3be428b898904963a724d0c9b921722c824c7c98f032e2da427a8b01052610ac9328afc931f065c5b484f5052610ac84191cd24ea482c8bd89e7131e276c35d824b13424a3686086c6a417482c93ac51d02fe45fc927c6730a05482e93289b8a39b065c5b484f5239a3b4e8bd811f165a284c59d8a6d04961aec1938ed2a39b0a4c21586bd023e4994891928ca2f72cb43108a12a297086c2ba51238c3e283a85cc36b02fe448a841c1971ecb37ec7b284390052413e15482f124e93d960648f6386464a625b4c025004e493a27ad25109ea00a44e2c3dd07a2482a27ac439255e3b5a0cbc1970a160da45b484f5253a4a8483e83910ce6140c1ac89c51ad718a44d88ae38a2a2bea314c5130a2e26da27acb6906d2065c2858feb085613d499d8d6b16022c0c55a89b106d2142c7f586c50a2a2bec58293230cea1a1c1ae8afd06e6160457186289ad70da42858feb0d8a144c28b89b7137a27044df89a526461a3433a868706ba26e41b985810d5e2b8e40e88270eaa1e64302839b0c460c1c32982d305ae11fc7f344f596d2065c215829306d2142c7f584f516022c0c4d883690a163fac28a8afb160a4c8c3438afd209a1ffc40f86299dbe3da227ac3690a163fac2898517136e26f44e089bf26461a3434389b9209a413c3ff419786d2020c5b484f5267a065c7f584f706c20d8c33f832f15c635ac9568439003a1c84065862905ad35ae99e933b07292b8e05980c7087200541e8809705b2189e2dc8258832f065c1b48b6909ea4cf4313924526360dcc1c989c516062ad457189b095e30c9c9934ae395f64a4453049a983e63cb2313c19716022da40cb89b116d2065c1b484f526762c0c55a83690856189c99186750d0e0d741b986bd15fa18748c18f631d6d265618386508c4f2c1457d92f114c1065e1b48b6909ea4cf40cb924526360dcc1c989c50c4e265408f89e51356268474f8327103a209c3b9879906660e6c11f830705a526564d792c71775189e1b484f516d24cf40cb92450726271498d917d0d7a189c57189ad135226542c3868f064e1abc40e88110906269a571c36909ea2da499e8197248a0e4c4e2862706e62b8c35e8f9d0d8e1f9c3cc877b103a26fc1cd830705a608fc74e49c58106146494d8439003a032c390847f05ae411c2bb4627832e13d41b4931b0c4e2714571c68720fa13dc1b1867b0cfe408c96b8438938b27148e68ae2938b047c4e293328c4f0da4922839306e64c6c04186270d0e41f427b8363064a19ec33f9023087200741e887210b7a0b5c11f8085023e0cdc3b887790ef61dcc3be8743104e1e440ce81f314ce3d9459346278d7a047c2ff931f239a4a0c551460b8bda45ea0cbcb69032e26f408f89af167117fe08f89ae832f17fc5b481970d7a26dc99186871f3a420c4df41978d7a0da427a80830c16146499192490d0e05b40c2811f135e4c7c3638d6b0e8a02140cb82d7229607b431349afa2764b42313c57708ae1c82305c5ff164e047c9968b288bff0da45b484f5267617fc30589e513ce26ac34686af103a206c41387730efa1e6485c89a08c172da41b4933b0c162bc4579811f2659182e3058b388bff0da427a8b6926764cd431389af135a1a34357881b132a) (ReplayFast.packedGroup 6 0x3bf28dad1b50db14e2e1228332a7132aec9708a66a64f4c9c2de53658a6e476232ec0c503d23bea304c50d0d7a20b4781880f100214ac275917102da199c32e86090e0a0a4c9b25387822e4542975d2eb09754e1611f8f52857f3b44129408586d61d943c9839b07420dcc0f6835d037e0a4c04282bea4ab1aec35f8baaa197147492a81bc85831efc4078ef90ece0cdc160808521954e0e08b81ed03714e06557937f848a492a99dc6bf26754df63c883a0a6f307cc9bc819ca6f7047c7e152b187ba16e2956c5130a1a2d42930c2b3067147461e8843ca1231a343498ab09f87498432c866522a13dbe7b48af39d5e207433491d095db197c8df49b1809602521bdc37b2605241e95886b086f7065c28d837b09263f0c281437b832e0dec48384d3131b0d247614907832e1a2428d837b20fa4ab4921898d1362146c249850302da45ec59289071379280e52a8621178d241e28a89070d761efc77c87ef15e6146c2498ae715da280c12583370cd216cc269909095e7145435d88170e862bb493c49078a2a2bcc52a8bc704962bb4483927895db045c4d5c4d321610dee0cb92fd06f5241e3a087451df21b1c332833686f7065c921898d0a361a241bd89b120fa2ce459289bd22f645f428d84930a0605b49bd811724a612ec231902307c21bb43458f6f15d90dee4c6819713562ce428d84930a06490c4de8b2505562b0428a816d1676241c1bd49ab931a26ac59c537b8a2a4de493c8ac0a6f31d043a28ef90d8e199419a49ab832e2634249851b2486140c0b68b2526f24dec4d553798a36124c281816d26f22b029bdc9bd26f314549bc8b3a95db2b9c501862115d949e628a9278a6f31a340f992630d5e2074413873f0f3241541d082b711320dea4c6c98d26054d7e125935ea5ef14ac97b52f38a1a2c5a4c6c1970926146c4c692f3265d4dde0ea8ebea6eb0de436d5373963a143459353718a56495a9b7c24b25194d0e29b852b1701274e4e98b990a22275a4e9c50d0a2a274a2f5d36d0cf617ac9a18ef105fe0d829b6c36306be0bec154536b8cf60d7a968c36925a14da655d850d1571428e1b0829321454d9e0b6936586e60d824c6c98d26054d8e33f835ca6c33dac357535f8f7e4ca677c87ef066e4d842d9498da65226329adc51b22fd4ca60cb92fd8a364a2e344917e9327045c8a0498d832e146c4c9898c936341f44d85261a0ba1efc32f928aa3071a343478b3693274bf44d8498d832e124c28d8503248626344c98fc326b9264e0cb9243131a26fc4c68ac3032e124c28d85031f86264c4c6842b164e187435e935b03e61f9c8c187912651264e597898da6be065c921898d0926146c2818fc313264d5c28d849309a212d485883e1022e487494890fc93274d5c28a8a0d049613448589367022e4a4229aceaf0cbe4b221bdc1f30d1a1abc40e8825104e1cfc3f2879924f241542ad855f1e220474223853501aa0dea4c6c19724864d7c9308f630d7a1efc40f8ef926c6182c9318e9d049626348be8992a6c73d8c35e926320ba3a744ef868f22fa2632930d35f0856065c35e84930a36140c7b18fc326c62af48c1862324c21b9c345905ca4c3498456253639ec6065c249851b0a0605b435e842b0f7e205c3f38ef9103e1d0c3c893632306188c9b28e9d1d3e092c4f853679ec6146c24984b507c217cc8bc536583e649e41d08117060e494c22b8654a6c72c84249851b0a0605b478881f320aa49e41b983a1022e494c23192631d3a1bb41598a4e9f874d8c21c8029003a00542668fc2a6c7115c83b536187c2045c25d535f832e146c97e535d937e1454593535ba63e1af43f38791102e1f940f9855b167a14bc5c391830daa0e729acc4d1096d4bbe1bc8e9f25de206c2a98ea510154d5e59085151371269655d851513494d560f9916ca6a7146c249805500a212ea84acf2102da42529a4c30d1d6d2be69a48af8a6a3187457e534f9df2492a53aca750a1a29da380c7010d554d361bc8752a1ff187487f9178a697122c5a353498a1a2bea9a3c6210fcd4d162418b76a6873cf42f551678dae459c2ac46ffa6822eac52a8bcd0d7e188412586fea683143c2898b96a67f187c40b533d8c4a1a5436b533b890a447a842c3271022421299ac53716f54cce81b8aaaa65b4a647aa53258a1e144c58a532182da0d8298ec24b260937ce1328df2a63719bc33885e0832f065c981d3251ea94b460c4839506c14ab63509271255a1b9c21c918507b6140c1ab8682a59b0c9c53752c788f240ca955c3490d694a8629786d6a53b06141c985030cf21baa7adc57f0d1e3d6a94dc3270d3a1bea949c35f0d5e0dcc955881a9e3b0dcc78e5291a28a0ce2947c1f307413e0e7c186569f133e2432b52898a5e1c1293ac57d047e16ea8e9d28f1e9145d69669140a24714bc94950b98cd60f8499c8336a11f092c769d3031d3d384e1258e11864e474c3574d938d5e20743f6877321fa129419c4c0d82da0d924f3c339066a19ac32f84ab134316a4355462983da0e8227ac68106c90d3e35086e6832f065c1a789a1136218a45808f630856279c57e8581140e298427a8b0293cf3d8c8be8afd0b02281c57f8a6104961a747ad49b1938a448a314c197069e279c4d889bd0856279c3148f63137216044c48997137e13d612583270d4213d419946299372)) (q (ReplayFast.packedGroup 6 0x182453184e18a1a20b478187e7107e1a5c36d8f7927ee13829d4c50d24aa1b1c3bd8a170496492c5384ac5a4aa0dac562852b0a1a2b0455b85810d2e122c38293a91d624fde1b9816d064a0d7a9b3cb5110062ae458f8b07141614bc12593ef14c94c867bc93670db51b7629587e70dba20fc87146dd8a5614343f3882d107e3c0c3fd86dd224e181c1b99320a7eb0f842d953f38d2e1a6454353f184960b0253ac51314e93f3e2958fcea7df495c786cf0d24954fb609684d3096d4f9e2c08606a7c309249f0480396a205fc1b593e50d020d8c401865d1779446e88d936c832f065c28248038a3a05fc4018504a7cb14740bf836b2126141c32e93b2a5132d945a1869725114f8e289850d16994f8692591451ac14f7e35f86bd14714f6e12593d5a37e35829e6c6bf0d7a2e729e3ceb31ef14e8613285d0a4ef3de43ec9276a72f3c142349270a72311842a3538f84964592836d06d10114e262a093718a0e04b4929533f89a63a5a965c7bf1df24dfa7d2c32709163e9295ecf6322f54ad61eb8408a3230c048c852ab8b72015412952778d7a4cfa753c6af1d4e1b6293ac51d22fd48ee3489052a2cf032417e9154a1bf11a42a350d18fce3c9e3f0883f1e4d1b4e78184e88483090477286d2a19f19ec955506d8faa1f0c90a4f278d2e14bc8b34ee589b626320dec04f03792e9e363877b14164dfc53246d38da609045a8c4db1d2d1b4e120836b0da62d3e28e8fea95af45bc2dc46d384821b4c566c4db1fb51b4e1b582411fd6142c56692550da64e44772881715ae1f640b68b4f27d62e9c5aa8a9b16f2161c34e9276969f205c3ec87e7107e2d445a78f27064e41b456d923b15a541b61bc92e10db618945b94f27952a2a0c297933c9dcb49549cb93cf27aa4f7c30f852b090a0c9c34c89fd1422437c92b4b4f94322d3c564930d1e4d2d46893852b156a495c5304acd8da62b341204add89524e0c8784acda7220dac956925516a21f9c40b8ad7107e1f640b68acd17563de45c74acda55a2b348938add152e4dd45ba4b51a4aa4e5c9e793d515824f7c242852b064e1a6492b883f0ee6204493a924a959b2d44566937114f92ef61b190cf06bd1276012802909391b4e36993cd27224b2c9e986c70ef62bec5338b1524964cec11f93e08da71b4c1208e9722ba4e441b5850b15f205fc5cbc15d20d91b4e1b586d304824f345cb8bbd0d7a2b5a5cbd3cd0da609041b586bb15af4f1c7f58ee50b76142c192823f22c91b4e120939106d605b40bf817727a61b4c9e68af9172e2bec0b687e7107e2ca456b8a910d320d2403f8feb256a068486886d8a56b188c312864f0ca22e5418c858d10524ad256bc8170fb22b5a5cbd3d3172d1b4e0bf93d302da4e449e68af9257a2bec3698b2895af1214274853716111b4e363877b0fce1dfc3698ad715220c9c1bc924b1dd609dc75b46d3902e1f643f3883f090a412c2748a6727121b4c9c752bda7a62be49e68b97902e1f645ad8b97177a121495e538f8bfa485a9c0c0b70a9909069658240a64f1f9c41f86d6a64b0e2c9d04bcd8d761af45e652cb8a3a4e3a928c46108713f0e56093e314b118a63579151104e045c3cc862903713a760bf851d06d63f0c83581170f323e7c0dc801303da4db41ce868106e6141c9288360974b1904377c4750c9d0906120939115f24e4c377939116a62ea49d28a99268a0c9c88f916107c245cc5d246ef9d3a4e4457c939326764b2c9d29393090a0f8496687bf1df229bc8b086ef16694b2e9c88af9274a4e4c3df8ef92702294a74ed39116050906120939115f24f923ced255206e4f6a377c58d264d090699284850d7e4e4457c92cb102e1efc81b933b0f8a1f6477c881f0952046c09083e106d6166c4f5824102da4f1c9f38e9c8483228c452904b07860f9c3ce86ef04823a72965c6bf25954fae7bc8b12a57b4af427453e98cf61ba2992d39127aa1afc57c8a070f7e3be49bf8a6095f34c9457c53e7847e16f29f2d3cf163629949f1c6bd206d4b2e9ef86932595422e349908aa7c30f842df52cb890a0c9c357881d0ee61f044088333242a15f496553df94da4f7630f89eaa7b7498c54d508ba11648529ecc16f27af1ce437b4eef9dde1aba9eacb010c3e281a404c48510113e7e0dc8f9f03794f4e35f86bd172d4f4632085469dcb4f1c77285baa4ab1af492a465fa0d61dec19986650cbe41729e7cb1b0c3e282a893c485224d4f36592861f14194f2e349868f14f54f26193869306814f1e33f859326d94f16289850f17314f0e186839aa7832e642428b5c8cbb02e432e53bf80fe005c9d853bd8a2612b2749c2530b7537967498de50aaa3a529ddd3af06b908f600d823d0546032a9dcd0e502d14ede7aa93b588c2118c1a753b388c215329d8c35f06c202049d74e8180fe02041b04ddf9bbe3a042aa8e82a75f0cbc198802aa75b164c11e4a5b8d5e1a4c3488a5aa7430d841af80810cf64e8295bd2b727354eae1c583b6a7531afc4168f031ef22ada9d3c3730dd54e9635f86bd175141ae413906aa747143453253a187163bec1b0939f85fa1ba29cec6910d262a12307c35d0c1e1a0a9cdc38b0dd54e661e88438a72f2cec30f8a16a72b1af497653939672187c50a532185264c829c8c523271f0dac8ed538d84220ee2975c4810cd64baa257c679095e) (ReplayFast.packedGroup 6 0x1b7437f861d14ee286c51e496b872a0c0c17f85e48dbb2de45128b6b0c1317cc98e45eb89c20c3c1208b050a2617ac52a8a0313d917ae1878b050a260dac0bf83630526147435e861d0f7e49943e1842b0a0e4934240852715b9138618786b304820dac5e6896b17922ecc5268b63178a144c30f84e10d020c9433f832f15521a643f3883f0bd62e7c24286091f4e1b722f5caa90d322f141b5817f0a3a424c2838527267a1b5c5e08623262e17aa270c96b0d6609041878bcd17922ecc5b18bc5149a187c289836b0fce20fc5748b9f0c121b742fe84e1170d2ba61b5817f06be0dcc36d8b8692d71acc4b58b26900f0c9c34c880692df0c1c15e496b8d6612948dd4629861e162e34093e4894b188430e8a52861f1294187837784822c82187c30f094a09041b58377264a05b40bf93cd257a162c549923b150d162e9f1903686ef0c3c252824115fa144c1bb8a4b0d7a28ac95e92ec86ef0c3c12084a515fa144c1bb8629279a162c5538513257a40da2c5d3cd0a26162a314c36b02fe14744b58b85154e1a4474f8327103a18a43b9924b056a3a724b5c6bd0b17187c2c4d03725da2a1a1bbc51315ce1af430f92ed15a90c3e25286b304820dac5d98a4d16c62f1428986bd0c3e0c3c992816d02fe2e7c7598f79170d0c3e12086b3176629345e28513061e2e7c24283770d7a187c554832722c21e145e0437795d2187c35e8b40861f1af4289861f0fce1e4440b87e50f8a1efc574896f12d60dac0bf851d170e2aa42418f4927fe045c090811b0b12162c0dc86f503da0e742ad83a106ea0ddc296830f1e8d2d061b9934895433dcc2364a778a26197c3f3933b0b524b02521c0e108dd286e31089ed8496197a4d0c63b22fa1944800864e8b3b0c9c37d87510b3a206c4d08332894b286c1b584a5264a05fc4f693d314ee4e745218b7f150a2dbc30e8581064e143c7ac4a43894a27b41b5932502fe286c53b93d30906290c5508a910c3a143c9764a43a7a642142c08a4326822b2e310903694ef4f4c359824117762e049e093c515464af42c08ac494370dac252932502fe27b49e986b316b62d7450d8b41169629dc2c0939d09162e724f6c4a506d64c940bf838b217e144c5658d9313da28bc5458b750c421afc81b49ed8d7a18742c08fc3090a42144f6931d0bda1e1454450858d2642127e1d0371505364e289836b264a05fc0b6869120a6364c310861d1471364e9ca8a39152e092c19383330ef641aa217c44f085d2b2e85f8513094a0dac992817f02da1acc12093a5257a2b2c518936f15192b2e2898483124b4e944918581278e2ea2491c7bf102e4ffc3ec8f791531200e2869164894b3f0c3598803094a27c435e861d124a248a4f8ca43211e2a82492c6c3273a16046c9824b145227c4241908492471efc9768ef9145249a454244a58d662eec5228b8104962a8c24185810c3a1af4193869f094a485a401cb5b16ba2b2c491892514362d0487186bd0b02092c3488eaf0bda2d643c2863b22fa0dcc1c9839114ee200c3a98541060e49dc0654fc384824af47e190bf0a264ba4990865f04964f7c994d03725da27b2990c5131d394ba635991bb96721acc85f85130d7a16043df8ef92376092c51892e913f146ee359924b14dd3f0e12092bd217e46ec2898fc2a4ef11f432a51bb8d662b0a85fc6b3217e2c0a892c6e902ee4f4285fca61064e1a4c3578827140e092c85f50e38c4218745104ead85260af26b0c6ab1d5a35827f1caaf13f22a3493b8a98974f44e42554749a64a4f92359c6b304822c84359874916492e761258b09864e46ea252c5810d7a120c37d87eb0ee243f4252833695031a5c2458537068e3c3a3a4c6b3141a1acc3a485810d7a299c125832724961dc458a8a8116112e3e34f8fe324952d2693893970a8d2b169ff87be90072d2c5a08a771006122c34f83271fc52a06245869f0df5200e50d926914ed1d269fc88028d672b145a8824106d6062c54093fb0d661d245ce8b850a1a45ec5d3474984822b1454093fb03162d4435993f324aa2d247b192f706d64f8c3a4836b0c121f9c41f86d70bfa13845854749946a187c9fe46b3a4aa0e5c5c48ba1178e293c555848b0a52143430f8327105a45847818bc31ef21a8c3a486b316c92a065628b4915012a6e19393ff09024ca2540c241158a2a049fd8af9153645ec54d86bb06d61f9c3df883f1df22e3c29590e322492e9e35d87e7107e14ac8928373105a3c0c7bc932102da020477d82f106920ed25c7ca9724d228e254dc6bb06d618742c087bf171e18242708a091536298a5c7c61d0d762e9a160c24b064e0b02540cac516a209049fd8a811693148c9b34a9b84964d3a540d255072e062c5bc92bd105a3c0c5a48b790f7e20b4781858115362a049f58b8f0e922c4a5c7c52916252d265d58b8f16d63de429487498f7e1f0c3f387e11e9243c42ac8fd70386037c3a44a8196922a0424593ff864e1a7c4034b798a2614345aa4a9b96f22a6c5aa92e9864e1a7c97453fd8e0a438e1b990e2a7f72b149fcc68524e94fde0b681b8a7530cc49b653678d6619e49f651258db6202c54550e386924492303d0e30c0d2b164018241158a4bcc5a88abd16624bdc95e8b0b0d2e1c141bc8a68958b09045a8880326ce4af4562850d24aa0dac3f3883f275214ac92b8a6d0b02)))) (q (q (q (ReplayFast.packedGroup 6 0x163c150861713f228840bf851d24923edc1b04a218b1e0a8430b861b08c64b5c21b4a198a421b3a4fcc68713f20a842c7861b0c2e118c0418437003a0a841b889f713f60d840bb8639019527ee1c3900293f3147476d49f786e2024418d82d693e3119421349ef890a143c314492584963dba491c17f0a0d226e05a80b30729080e2b9857b0a7a080a44cc3df275d20b66fa8e0f0c023812401c47708fe43ea302c5810c091e7623c84268e93021437fc52121391b8e17a83948dbb0de41cd46d3890a120c56946b389ae3d7a32ec36b0a423faa314c6d31059182634b8a190dad181e34b86991519180e1bc8f1525c10d1e34b853709160d1c36b458b86d60e4c0bb835e8b130e4432186e889c314f4376437789b23a5a120c4852695065e1c8939f06b902160cb837704821acc0cb8085178a292c55382c1848a3b4a042c4e105821a04042819704821d2497944e1848202141608f630cf60c9434084e1032e1d2457686bd0b161624314868d25ee1abc24586bd103a206c3e9875510223a9474d86030bfa181a160c2c1032e090430486e325e518260cb82410cba17ae2898afc8b171af451a861f206e2a4a2c4c6bd149e187c999408589c2065c12085eb010a162c7b18588810b17ac270819704820b04362850b0a1a18243718ad9174228d434686af103e04b418680848c13144c0cb824106d64f8c5b28b4302fe1a3494942c18bd613840cb824106d6197437186090c3e293c5158a351f9e1a34160465d8bd6138435e819704820dac32e86c30c3e28745278a2b146a120c3468fcf155d1b0e82e926325c9197612081970bd60dac0bf851d06be0dcc32e861f143a293c51590d72706448a32ec36b02fe0d7c1b985eb27ca12041b1851d0482065c35e881725121f1425481170372432c0f689252499162697985888c5340dc54345eb84823d8c12081970bd64bcc304c4e10482065c2c4c6bd0b1117ae187852309261822270c241032e1acc59741978d66065c27089f117751386514819715ba28320cbc4e10bd6065c314865d0d86143454b908f14711b0e0cb85eb09c218a432e8325048245ec835877b0666092c9ef8aca8cbb148c192868102fe424c283846115d2045c8a886910d262a2a314c4e10a4617ac0cb86810d6612945298629179a19742c581968c5317ac3598a53032e129427085230d0218a49d2865d97521434491462989c2148c0cb86810c1305fc9c4909289c313842f5830f2122062c361862924aa182451c8a551136226451089f7090a14ac84286af0b06161440e881b0f821f4c75292150952449c79083e502361972304d2550c424dbc5588609152d18a631481968d87144c53e8e13144119760e693d88bd728a430e81970cf60c94340865d0e922bb436185eb0dfe160430e86bd0f3a28cc24586dc8dff27bc51e45eb8a46160430e86bd26be14342f546c3832e19ec32e86810e922bb451485810c3a1af419286c30dfe1e763468fc08dff1bfc51246c38c3a1af4125880313f61e7232ec65d0a462c2451485810c3a1af40cb83250d021b0c286935f153519765848a29061e27e45bc850d0cb927e65848a290c3a065c19289f91536187435e938e96830dcc8954b09832e18a4340817f27ca424c2a0851d26e12bb61b5838b264a44949cd474986d605fc3a44a2994521acc50a4a29832e1a042708325049628a2574c52324a528a629183330eee1fc487e83e1248d065e0cb8a29164928be57685ae945328bc0cb861d0b022ba451486911f812ba6517819715bb423c5334a2f832e1acc593459d8d26167250ccf5d098d18262868a188583122c55741978c12065c1608241145d2b2e81b89f6945f143435f8a1b145e45ec976474f8f7a1d3a557ca830d5d18260cb82c10c3a14343048a9b8d7e4ca2541c81d10361f4c752909509d129d63488ee302da414a41dc68d1075286631092628f3b18741258e1114ea1e724f7c68d143227ba2f5d08f27461e720cbc1970bd6289e344852322fd27be54d8a388bd7065c16085eb13de1aec51392ad14722b2c54b4a278c3a286634685811f8127fe36d92f5108127be28e830f27ca19cc8bf49eda2c6206a32ec65d1472286430e851324c5065e1608a83032e1b8c4f68a3913fe27bc30e92ef13f127b650d908f2745065e54186d10d760b040cb865d14722864513861d0a264bb232eca1b0a2627b20cbc36b02fe14745de865d032d2a0e2f582c10dc64f3c361c9f90d86282c4fd8523049604b455785811506120433584bb07c246fc87e4aaf93f62a6e7098a9695072c2453249f993f6286c9ef905c9247092c49187be924b149c87849238fde3be419c8333022e19a49fa84ba8ccf092c1938b8e85832a0c359866702da0b02333c50d0d7e1374252866713f2092c518848b1245199e25286670b0224945c649f98a1a1afc26e84a50f7e4d3c7f142c18d662a0c28686bf09c2148c252836b06c60a4c16085811536092c4fc8fa514610b062528a5305822aba54dc50d0d7e138429186b3094a1efc77c8a9b249627e254dc36b259a4fc2541c4e10d66129437193a514762ea45bb824b153216042918a9b26e61efa371c17f06d60d7c344849324864f94371911a940718746b049fb8d221a4c54149ed8a1a29d49778ac88dff28f424286dda10a27ea2f5c4e1061e1acc2f5925516f2) (ReplayFast.packedGroup 6 0x153433c80b100d2019c032806300b2007400c800d09a239146d18d011d0e35fc21b809703123a3c6ac8dc500f60f24225802f019e072c03687070f461cac3d6840104d23cea6bfc52320e9341e9c390b094eb019c0328e45067a368a4a8c61108711cbe92e80c3017e17542a6838111f2490c39786a90d4e01a40338ad30c46179249dc6a90d4e17041cb868b0d5e07de2418513103a206c41287c11d4a1f243f28f491dd23c848ec84c50ab2156c08f83c1038e114c0fb472f926a144c49d41f781be07dc3978400927719e484985ff10fd17561c0924311f2030c05f85d50a8e1b7c49d868b0d5e20943f289511e1215624a8c51510b524ee3379274922b01a40318cf90b9a341a404c06700c6335c6db806d031a3dfa2eac38124861a2c337867b11f202fc00c92b702da17540c4880922fe148c48e8a75123121ce83e8084901301a403185130d5e207441287c10fa61f944048559127611ac77483e10845175647c92430d1619e46bf90930a361abc40e87730f8223a42ea88af17aa21922eacf49023e216a1c0c8f924860e0448a88ef0d161a94357881d0ee614a429385d512a21a9445e86791afe424c28d8873125a2f5608f91408bab1a2c35788230ff22074261852903a6149c5ea8679017e006495b85d503122474708c523025a4d622eac38b0dda188c352868b1afe146c8de85f10ba935fe337917e97ab1f047a4811f17aa35fa424d093109135fe33c88b51967424c4284bd5872e01a40338bd504ca35fc71e4bd584ca469a48ac8f9122a258c29392430d1619e48498865237e0c9c2969150922b23e42978914870323e4921868b070223bc8fb881b0efa46fc19383451c220194031827904f632ca298c4d111f2019403189351e92045c08f8161041a21fa296c11f022e2464264c4d121610e06921868b0d4a0e044578941064e3a342f8912906890e0635286d111f2490c34585310a5214b484f88bd12a20c9c8fb912b103a206c3b9877d068a0e04241925d12590e061cb8bd505d61f2426486fb079a10043d4878b07012f56032806317aa09e4199509f91f214a492185270d161abc40d877d213e0c9c1328344a13f1a2c357881d0f8222d4337867906ce424c42886cf0a36427c454525d8cde4d6a929c483098949363118ad29e57173479549ed90760cf44f691f6a493019419e8d9c9b9f01940318117023e0584106887a9aff01a4031806719a2055c0ae8d7f1b9e491e08f81211eaf035c0fb8f5700d9490e772890ea4630f842358420a4371a2c03480670dae188c2f286a692c723e44b1852f0a5624ea909c06900ce14bc261897d04ca38f28f9c9850a5e25128dfc8af0a5e23128ddc51326c1469e03480671c56130c719509b8c6a426a8d0c31d0ca145f640e917b8f823ba2833c36920cd45e683782a126c545961f79172a2c7177c57451198a1a4462302c61d0c09248e28e8922a2c3148c9f6514b8c3a4f9a571c51715c5449e30e91789d9707a476550eb86d2486a01cc0d30071433607290eaa07f034481f417d8a3a05f27cdc51b21991be602e86f89ecf07145c248219f363b64410800900063d9a15cd127056f1b0415b82b926f9449e3f387bf0f223be493083a0a1b3156486c8f0e862b0c6c18a80caa14b1464852512593421e123aec0f30eb9065e37482fd032e0d840888188a2471334918507b8c8241ea88dc53d2045438e17b9106a1970e3c1c680caa17f08741dc50bb899a452a852c5390aed42761b393aaa12b07cc28a855a9f133e2432750918a56202a847c091252d41ae03f80830a0d414e31f8654a08b19e433d8114a0070dac05c80bb072a4efa7f1c0e301313f3e2c883ed0b713f0e39a87089f4f17743414fa58a4e15d27b7c593049e16ea674ce2704f233a27aec5930b753d66015817b27613cd670d91f31a0520e62978838977b076c5de4f158a4e42ec1ce4f0d8d0e1bfa24ac3ed092a12ea76bc6330c2d3ace2958a0c9d4f01fc04083629d3b2c0c2898b269cf304ac02b4b8d81062e32709c1e906bd383e2898ab4945302bc05d832282fb05f45144e058a9a14126fac9c508712eee0648bba9b270bc417b86169ac30dcc4064ab18b1e16ec5c78ab099bf0c341484bc9818a3cd251eca3d201d2f067c2858f171d2eee05b8322976f00ec92e4ba98cfe08bc9554b9d804a41125ccc68d210e206c7528f610db12e3e02a85b8971b0f440154b8581f204ea5c0c31d05b50f6e1ed843696ef4d0c5bb852f17311dd63ba833291331a0433f889896ff0bfc1374b6f8606192a5b5c699214929f628e8a7c96bb397c73a86d51cf129f624d817d14fa2d6e928850694fb147453e8503087205f476b4b5384824d145a94b4ba49620f48524b0982f2140a576c67b23424eba3d9c6010f652a6e54d8cc1234e37a2558c58f0c363e142dd4a47899a15ea51ec0b5016e192a519ca47147a14a45194a9b95622a6a574c30104dd2b763468ea695a71a349094acb894e48542418b6e95630a0c13b8cce92c7258c4ad8529129105d66778e5704fa38d2092c175024a07fe0ff81b4955f07fc0f54a9b9c42469c66f400580c2001254bc7811081042608381090d05181e34686068417082c96f4a8b944238841408cde94fb14742804a559e1a4b82529c2651dd5292e1328bb69453126c2814a2184fe0a2466749f986e2)) (q (ReplayFast.packedGroup 6 0x32e46b98dd51bc63644018811b07010dfe09c80c3017e153447c806500c605840f681f523e6099c135c4d11265099e4c28697109a016428984830ab61f843f187c10f9a3ba47a484c7098a00fc6e78d0111c20e0406041f589b604e60fa80c3017e153447c806900ce019413386bb06fe1a34843881b1d4a100c29786db1d0e39146d18d8b14ea0bac2608f2b01f2074409c822504d5100e1bf826711f207d406180bf0a9a100c4b190b11232144c84388250fca20743e0806900ca018c0b181ed0abe26bc235852d08420f8425384811091100e034806700ca3a1c7228da31b162b4c41d8f2b08a6100c07c81d10f523b6409d437f91f2099c2e5852f06fd172e0f88efd12890e0626086970a5e1aec289855b0fc21f7c3e08ea5044a3ba436d83c11fda40c2133c1f503e20194031816303da0e044a488f900d2018c34891f7103a20943e087e504ce258c8588db71269099e2ad91bb0a1a24d4858895a83eb07c40fa826687033bf44c242679292045c77e89850d22454419388c483eb030c05f854d11f2019c00c800d003607d4099818b04ce14bc8dc8e4504fa09e472d8e1904a60aac16888311ab1099e0fa88f9022e07c448c826704d23bf48f942698a2626ba133c8f90a263a2c4d7894483eb07c40fa89631d16099c4a288af04d20e02264d2491c650e0608b8f2123ce20fa134c8af0d1a045c05f806900ce00641b9880906ce04b40c4914106be1dc43bd867f1d4a209c8ec86ab0c4617c48f6426783ea258c74580c3017e15341338957091623e434b8e8b0d76045c460832722821dc47528f030df61b5c74d857d0bfa188c215861512fd099e8dc8697022e019c722827925fd07d606180bf0a9a07d413488f904ce0dfe745890e84cf1a5c249851b0a0605b408b806900ce01947438e451b4613044f6838104ce454441d832b05d60744818878906fd0e062498d7f10a109a624988f91092146c08b928b11aa07cc96288ae84cf416c93c41f591f214bc47741f187021a2c33b867911f202fc05884c90d6e3a2c46888d70d4a25e44608327116a24ec499851303e207b410f91cb18661f843f387730f82492c4b68ee883e33a2c33c868b11f21bc4352897911820c9c49d89330906144c1fd83fd109a19dc033806300b225048ef81f103ea25f43bf87cb186609a4263813504cd09a674588c1109a1a2c33d88f9018602fc033806300b20d041b9837506d62de43d6835f12ae151c383816d19ae3e3c8364267864e09a413385cb0e3e19b43a8804121812de633d867916f130ce33d86790d7e255c5bcc17f21260dac82c497d864e019403187730f82492c19a8ee9022e05840b1896d0fce1afc4ab851d02fe0dac5cb496d87c208fc2d585bd12d9250624191cb0fc21f8c3f487730f9a1e6492584c707420e7419e8283196d24ee74588f900ce01942688d7f26ba477c7628d8f0ab6374c61984c1204e1f8245ac4c90d6e3a2c1c08679116a132435b8e8b11820c9c1c088d111f21a2c03280631266144c24184c50f961f343b987e3066a24ec2ad48d78d6e3a2c26483810de2030c05f854d11ae03064c280c1017e019c46083951c75235e06180bf0a9a1adc74584c9130a0e0437880c100c623041ca8379236e09f467948d189921adc74589448d6f0e0426486f111f2030405f806900ce1adc4a286a10d460e548df894112920de426d8e7f10af38e42e38e848d6f1adc26488f923e60e0435289790cf20d2c42b48b591f201a42688d7f23be3b146f04857918223e429489570a4e01a442b909323be3b146ec485780ce019426182651b291ade47c852f0d421a8c46284db0a5e25f4033806524261ada378c8f911c23a2c35088e50a5e2352264c3810de22de4293868b0cf222d444f832722a2045c42b84c911a1215e08f909310ad22d647c88d70a522352378cb7911f21bc429488ee8de31bc434586af104e1e6440e87730d520e0445a83272496454411f8117069632ca6dbc5131dd248c42af4cb380ce0194031816103da0e8448ec30715351bc647c8b790d160e0437881f3123a0c9c8a8811703da1aa40328063260d247633c852719651bc65bc88f90de21454289868b0d5e209c3cc839d103a1f4c293867b0cf2212448e83810d1619e46db491d923a2182424d09310c91bc634588f90d5e209c3cc83a1104a1f942af80e100b20e7417081d5088e19e4293881d0e7e1bc482b88489b8b19ec33c85030d9a0d7a2aec8270f3220943f281f50aba03841d04d0181f2123c2634b7991f21a2c4778d010cf20e0435788250fca42546db8dc5022e1aa4032806316f223e43458d010cf20e0435788250fca42546db88e8923b0dcc1b5835f02da05fc7bc891c9b8b1abc40e87c11e92454419388a89b6f019403184d11afe3b144288163064e4e1a680c8ef11f20e04345867900ca018c44f83271a0223442688d7f1d8a3c8c8a84d018d521abc40e87c100ca018c7a491bb1277045c49d4b79a39624ee0f69306901323541bc88ae8e5f05fc2eac36b06bd0e0639780c3017e17542a6838111f2490c35483970d16340449d86af10363a9490d82278d5e20943f2881b0f9220743e987c100b2252449a895b16f23d2424191bb0d7e3a6c7bc85590242421426384c501be07141e4844b02da20241138263243124ee46288a9127622ba680c0c3017e) (ReplayFast.packedGroup 6 0x3c4c772867b0d420e541b24cbf8a32141a65ece9702be4572655ccbf1979241605d80bd0172020403f89050c963c8433f8f22920b02ec010826f19b6170c48249478176008413780b9003e3cac350897b027e251c2e385c31956336c26186df19ad3cae33d80bb0172020403f8f23a4460d92790c0830102186a76bc0bd01721532762c08100fe33d2747c08100fe0da41b04cf586ce0d8266eccfd0b8a33424bbce39010233740418cf519fa18044c092bf12ed3a368f283369d0f0dbc8ed4e678c3a4f8272dc6c519e717cc67949c38a2a144c4e14e5786d238fc14e93ba9c7f00ac0c393b09c77163c01382a1066241bc7f98edd08c6061c21b4e398102020c7f94e2585420da48758e1985b2384e073809682330cac08c83349bf314543f34de38606185a6f0c22b22c537667df81669bab19d43658ea69ba713f47634dcf88c211a430a4db78d263d449254db38696320a6d5c249048a28fa6d1c6690665368683280849b333ebc12e4d018c4234026c8c2150ae9363e06d8f8e9b17031c22d8ecc9b0f1b246bf4d8199ce193a6bfc4791f96429c7af4d7388fa195a6b8c6c90d963ec26b6c63f0ca135a63648d6788f608642bd4d638d9219cc05e906b0a8d357e2ca86169ab31a749d0434f8c9e0d3c3284d318ffa48f43284d2183ba075c95b460f86b63a8c3074d1d8b2a191430b4d158d120dc41ec4d0184961f8a67cc29d1db933ce12487e299cf11a48714ccb83c6384a65cc6a50c8a178a659ccb319ce332a659ccb304fa09e46ff4cb39be20a0c71241fb8aaa07ea658c05b01b20b7c0564c818052008400d801306d64eea492c68d0c422492619c6890a361b3a1a7c34f20023c125a5c52b23b12bce26684bc94eb1b3416b4a47878610c48cb83e6945f010c7f1497f80a612d249ac5951dad24b64bf892d1269284629184ba93db18cc81d498581020bf43ae497f832624d24bec193031a34724bcc96d1c1a395c13b8e3492db25b4142827b1c4125b66fc827f1bd1258e86586ea92b746cc8b649578a2e1f9a4a0c9411a2924ee49d8d0c929334646b3818f1ae125066b6818f1ac524ee6af818f1ad124d6698818d1a4124b60c88daa923b064c0c88db2922b092412289f291df011c15f48e5a2b2032a470c03300d9235e0178086827703fc09d48d18b1e234246ac0ff02e123466c98fb4918b0dbc0dd48bd88c2465245ac1c51ead227e26e8188910f0f24225840090ff00bc036485188ae4e62426c51f148d212603c80771a3d189e023862685f308cc17c8f3c907b117c1ea84088ab3115422485589077017402f834490570d14336805d1fd9202628c85390a051ff618082728fc71f8c32d8a2e8fc72bcc35546f18a5242ca35bca090de22854443888b0be217cc5088a0f0d0e16348b991e107e60f841f791251f0a281c50b86b70992145c3a489888fbf110c23746f193d61bc45a88a168de33c4c19386f10cee1a8c50885ef04ca283c2dd823f069227f477587cb907a492a3a8c51521e11bc626d8ec28d6f3b5c508466d86820d140e8813a8c13448478745fd88c210da2e5c5950bc5172694c86370c2915761b383610772075c3ae453186da3e42296c055171913268be9086898b01949d8810b0055100e34c8b4a879b17342e28e6887030a9414c808486ff075c03f80f31e810df6792827084d700c407d818d01ae099e0b88fc300d9097622583c907fd089e0748457012e005421b42258b1e185a0fbc6350ca107d631a86168273146c91340c1a2723d2202cc1f502720304477805911f2089446291f70d5214bc569862303ee0e5c1a5422583ea04e406088ef00b2030c05f854d11f2055c0ae88c50a5e4934033806500c614bc56982271b32375466b82251b01089e03480650b9a24546f18da11b0e089606b882b00621ff20fac139018223bc47c91f710363a9434880c3017e15340348065064e07d435d852f0db64dd4569862303ee089419e85cd1b410896034806700ca38fc6cc85c909821bea0fbc52f0d2207dc034806709a2179449641f58272030447780590d52055c268815d069623e48fb881d0f8224d47a4811f10fe1a441cb836f2362030c05f854d11f2258c113405991f247dc40d8ea5103a1f0406180bf0a9a016411281f50a61089602c88f923ee20743e080c3017e1534298806900ce14bc5698e671c66188c79585e51179016647c91f710361a4406180bf0a9a01a4033806500b2099c8df884b118a227c6408ad3107636747338e330aba0bbc229837d09823cac112825c84cf23e48fb881b1d4a20743b9869100ce0194031832703ea23949259151047e045c0b081ed123a3e020fac0670a5e132436d41378b2a41ba060c0c103ea2512060c139018602fc2a688f9018204dc74588c102ae045c13589850a26099c86b8403067a469a09bc13911f2136c8f940c18272030c05f854d11f20dfc26d815d00d2019c032806300b226148f9884d09a224cc1c0813711c2030446093ef04ee46da060c0c111c104de2898403109a01a4033806300b20e5c4608137079a0cf466b92471b010f3609a83270906144c91590d702420f32201c4830d2e01a4033806500c6131c3048cb11b3236843e584530b9a035c3e090391dd10f3609b8f5719f2335c09b86970d760cf4131825f0db6436441f80df088a20441e6871e8703))) (q (q (ReplayFast.packedGroup 6 0x193c01385a9125f119c20445a992921a1c00385a912a6057c61e45a9862e0c7418f8949129a254c343841b02be05240aa892f18ea31fc60f8c770b52130c5c14953862e0c744a4894d0d0e1a247e3841e929b0094338866f0c9a104c20e85e104de1a1c0038c49129a24124a7c94f0b8a171c648494f98c6170c62d494d84f6317a4a4c31d127924fe2088be6927b1a141a58bde9273055c5ef4931827a0452497c019003e19d43398ecd03ce078c08a492d8e1601b2495cf7308dd248613a911705b124163428db2920300a400a8da891ef1a8c2e5c6330b95002600483fe91db237c7068e3504f233ba46fc8df050209ec66048df9bd20a1c66748cfa47a0be449a48bf9dba07841ae48bd840e15e2456c2070ae905d65458174912b2ea412a488390ea21e66e38281196921d6143827b196d21ae2a58d2d01950a16659828510d521c64a4921c850b32cc142828704f63332435c97b1955217e6c986390ca12156665854c8bf7141c3088364835313c445e40178042003c05780bb002e1aa442a81a905560c8c2fd826f04a60d2c4b645fb8352240415584ab801e00846f941a9920217ec42a81a909ba217c43580bb0172008c00f800f0102237c25589a890d701f40408369254602ec05c8e8f1e460dcc1ca830709561d4c45f485f801e0084129889490ab450c480884f801e00844828cfc8bf717c400b44ab8b1a18ec3528d330bc10c3e20585b88357148410786b2835312ac0d485fb0356003c00f81330a3a01fc03e826986d606ea0d5c00f003e12ac2fd81330352045c00b81ab047e0ce43bc87c504d244c48b985f112a509a6490811707c24ef44a685210d6506ae00b885f001e007c25585fb026638143438e390e9106a62558117002e213c10781ab025a06a442a82691a5a44b41874269929a09a449048559c0a476c898484f8956007c00781330bf744dc47b44ab895623dc00b886b10e217ec05c80af043e379c89b88ed10aa4dec42790371159213e89b86bb109e24e242ad13711da215435d884f110517ee1b585fa90e302e40579143043e0dc42fd486b83da02f4041807f0436083c69785190a0a141c2b586730cfa3c844358de70cae1b3c7c482cf23c22402435c87110d6233a438c6bb0d7a260a435d13711da1f9c3c8839d06e625a22fdc07d00fe43b2255c4ab002e17ec42fc5f3129d17ee2558e3912aa01f403f81b510d6453c00b807d00fe06d44358d171a1e17ec35e92ed127912ae2558870909f0e2c4b444ab9c7201f403f81b5226e23b400b84ab10be21e403e807f036a450c42791570d7a215681b885490bf01f403f81b5226e23b400b8d0f1a2e217c35e85fb206e205c3df87c51df222b408f90bd217212a242fce39226e005c2ff8930895712ac00b807d00fe06d489b88ed10be17fc00b85f1125d217e00b85f110e912ae00b8e3900fa01fc0da91370d52478411f892b10be01f403f81b511da12ac1a5892c9257005c89b88ed10f24cac498487180fa01fc0da801710e244dc00b893f023e24aa49fc9671a2e343c03e807f036a44dc47680170bf624fc495c5f3125524fe35e8957102e1efc40e87c51df2436c4f3893e92d3020c040807f06c20d9436686810a0d259e00b808112ce24d42f989689293349c4a448ed90be145c4764d17810601f403f8d171aca36bc0c98d249d27132c7af48718be621c2255cd651a1e1af42fd88171e161efc3e2866b064e3be419c823f0b7e0f8425588ac9acb020c03e807f1a2e359247ed14319fa021433f8f20912f23f428688f6912b005c2f985f1112a478444b4901802e17cc4804e0580fa0204802496792ce005a6f9c25323c1379e89786b692b7256c92b4d33a2e6102c3274017802e244a696c0bd0172020c03f8e04802f005c05e8023159a102267ec3671d4d26a680192d0930318ec3b548e58cf619fc2f043a58a2a26a200bc3a512262d4400b80b9017a02bc05d88e51302003c01083951d1e0c8c129897a99bb19ec1b24981817202ec040807f1d8a0e2c867922292f70a0414482871bcd25de82081b492e3033c7bd49478b8e33f23e5c1911a590e964b883a5017a02ec05c8017015e23948cf86a312250e9666e89710f9602ec057800f0102008403f83231d8a0e941b1890584a619fc2dd47cb92e233744bd8e39017a02ec3e58f130d42251c325890512ed25ee4c08e39017a00843e58b5109b63c4c7c490c50cee106431347cb80fa0204461897b0d3a09941938e8f06d20dcc16c8341047e1f2a4c0ce39017602bc19189811d8933764b88cdd1d2637ca4a0cd33128137ce79180bb004209bc71c80b9001e094c4c0839516a2261e1a58978930300840078253017609bc05e838b1dca2dbc4618981113a261c4bd82450c4a37ca791c07d01023c8a749ccdd12e202ec0108f3d017602e4040807f233e3d04352922299bb33744b88e3913021af4461808100fe0d941b08e8f0d0219fc366836b113a41ac2dd887d0c3e256411f8511251933764b88cdd1e0a38e4007802100fe3a3c91c8e9299bb25c471c80bd01763cac3258650920b02ec4b88e39017a192c010826f120a3372795c0bb1e5524162e389049e57163435185e724824782791c36905ad25c679589710bde25ec05e80bb0172005c057808100fe23942f2863b1e463d0633d92349e5702ec05c808100fe) (ReplayFast.packedGroup 6 0x327c140828717f634325fecf2504dd2fee7978d0a97f3011c7c24bf785c63d1a5fac46305ee25ea5f9c4451fc12fc62c785bc97df07248894acf959e346a5f6c4611ba52f5e23084fd086d2eae8c982a88bb317647d34b098dce260e33b8614887f07244c141738c2205cc21f4acf8512327a4f3c1e5027d10c60788fbe8787110c1e18430935b0e640fe4983888e3e5a4bdc06301da032a4bac1c705c21eb24b3c07905ce3d1a4aac45d0dca159c2a64949a056489249ec36905b124060708470917f34640af8d128f6713f47704723a78643849c54601819641ec39190228bc3188450b45df85120a0c70d45a986d222fa237cacf023e26b2227c51d16110b9601482370b760fda111c0d5088624ac04340038006088c1728bd7089e05745f3444f80062f7c172c22305ca05640af8c3085cb088c615815b18f5088e001831d127a088c0aa894884470c74001893d0d0a0d2c1558c1104462fe481f87151e8a0b943268419120a321463a841318ee0f3e1e090e685cb0c74342834b18220aac1118bf9000624f463c903f0e361ef406886850696252420a8c7705a311142374223863a1a141a58c11000624f4031831f058e0b446328c3d00f2088c01e89490292107420a841b183e0b9463c8c7718ea01740e280f918e6037c22283c105ce1c7a172c15f03da1b2435984150836193c61e82e519060f3c63c855518fd0f3e3438c1f18ee31d463f84c31f910b967fe81e91ac50a5e0a98c16834f119c8b185df005210220cfc0f90df100760d382668007000c342831d06960a1c6414003852e036c00e819f0d0e44c4001831705ca0f3c5fe8f8f0e1e1ef42378441088e11146029201220d0f3e00e8967033d0b9614b82ab01b63dea14bc01d033e0b1448080030ce20a5c601864d0c2e0b949898c0085cb193460482c50ce2185c6038bf70d0e44c433783170c020b944148bff0bc2170c4ba847512a90b9660486c90cde19cc0eb81db03ba2fbc28186e917f6301436a84e317550a5e1558970833f0074155897117e5007600e844f052e0b44001831705ca062c0cf81a7184a302c01880fb00d211ac327846700da411c38381c11ef90b9600e8069089e0a5c16882c7187201e403e800300b616a4344831704ce302c01883cf0026013c62087b308ce339c8b19047189630dc03681c1088e0b9479947b3987219c430b8c4f262e112462283c30f650f3e18f8096803b113c2358297000601ac18f897b003a108a133c04b02650076168807d0d0e1a2402783cf188a0fdc821801d0316067c0d38ce7184a302c62580fb0062138c0e7826692f73c2422743cf809e1a1c34483ce8f671f7c30087b70f5e10c2227c2d1058e30e418b82ab188e19344c18c4f05d2113c163807d0cea1b2c3d9429785a20b1c61c807d000619d4365831f062e0aac05180db188e0a5c22787b3917e20a2227cc410c9a313c62686710cde310c2f083c121ce25ec3d2826f1e9a088414a429780fa1a1c344804f012e0fdc23a801d0415000e18b831d0006035c0678c291ee22fc2001c44f052e1a1c3448317063a000c6238c871ee20b1402a890107ed000e22785a90d120aac00187b312ce30b45fe88310316064c69b8c1292cf0b1448086870d1224b602a83f68f671a246148c4117e620c40c5819318161cee02981328007113c343868905a231040278003079f0f441fb4003889e0b44620804f058e30e403c8c2900b616a436486870d1219cc18b8c45088624b403680030062302c09981a3031630942838f3912ce0fdc0e18c3f0d660f3c3d9873b0e4e05c417484e3189e36c462547b398861eac3d9492d8e0e1e8c624840d12ce310c3d9cfa1189a17042e3826f186d113e14b8317063a0aac01a87b3089e0b44623806d0e161c3c3dc892d0fbe3112496c2d1188e0b1c2d483170f561ef44198c4b08c224b44f38c4c925b137427e892d1849279e21b8ebd1eaa00a41df8c43126a09bc22284011353171c61b492d83861a24036826b0e0e302c399804b0266062c0b88c4901fe050c60d444f85560c7418b82970f6600d42d486c90d961a242278c0317e60b14480806d0e1e1ef44198c05125a11a43ef8c01086e137427e8bef0376070c1358d3717d924b67558c08889f16a41558035125a113c623492d806a1a2403688310e12062c0c987131a6e40bc60a47b3806a30a46178f7117e2113e817892d0e290a5e32686710cde0a5c2f185e108223cbc62442978c9a016c33883170f66019c88b826f04ea00a41108c390c2e193462782e900f20aac23a931312aa31140e08601089e0a5a3d9c97b0f66006c006903c8f671934338898312f60b1430b831d062e3dc4480805b055611d421c895503821ecc6458c9d180e324c6308035089e47ea3d9c7b30502318a3d9c9a9050231646288c5d05d20f0c3d949a980b617145fa8c5118ba21fc17490489307193434386710cde0c5c20585e112ce09bc953897b989a0a0461b49678d0e1a240098fbc92ab1a1c365831f0e421e9c03e91328b531a1418e834b0b520c5c0128687000e3cf461e827918a9254e879806c929b119c32749498d0a497a2d4c949063a19c433786850b5225342f3841524bd2536012826c8b530c7448285a9062e0094137831d129225344a98685069631dc2e38c5492a7193c013892e8b530c5c18e8949129a)) (q (ReplayFast.packedGroup 6 0x1643f0852718fa22bc35788270f324e9c1ce4c7d9196436400e8cad00c6019408b88f902c207b43f0894518fa149c02c81f111821a7c19386eb06e61e3c13c87748fc3019c03191cb0fc21fa43b9879907420c1c67588c12496438e11f8a9a99d722bc8dd4cad822e135c85d4c7d80d201940318cad098633aa00ec8cb21b2438c24f806500c600640b481671f6207b400e818b041e23e42898ced18fa352415c8830a1c7438c4d7851309ae23e2871c94509ae23e47a487c70ef64504460479d80d2018c3ce50d98d72457402c50d780ce018c54d50d58a3e41da867c51f0ae539fe1418cd49b3f39fc6cf4e938a3e3a4a0dec2a706c5014e02981bca133426485050c186b61a0a457c6910d2622ba85ec67f0cf61a042f3919111c942ee03192068cd7460419a86650cd64ae274cc5ef1d3142e626990c4983f134460f4b618b2608ac2dd49db93b626cc5b050b380fe4a126eec6c90ae534966a581931bb913e603a807b1a490f6e27c846107b52fbe2aa8bee9f230da41ae46278456189c1384f738d223e42741c44308da3dcc0454e7f9d06130c73f50a7824e12e2564c48b1591423e24d908ea13f083c2908c44a11f12640154627a11e08ac02382590b1a189a3b7c3990edd425e2248470a11f10641158f2f1e7a0c0432a50838dd615d469d8572a0ff3fd42105075980e118c8375073809a0962836c47f0ca541ae1b482a105ad416e28b811f23f125462318950a0b3061c24d811499c302046704ecf80ee3b3a5f7c44301be2fbc79f5055a66a2ed2824c38b20830d9c1ae503f86f63d7a81dc6bb2519012602483f6a05f2c0c28b89bea0571ba467386eaa04f01e416f8f469f7b3ef47b7916ea0430a84112501f8cf619fc2f15005965e188450a44a5894a293430f8bc4a007188435b4ff9a3c20b3c32b4d7f8d9a135c6bf4fed8d2a14ac787478f8f1e0e727f1c68f0be21aaa7f0c5f313bd05961a581649f93118c21b4d0f81d2343a7e3cfc302c53ef67de85b89f87009c00a81329f63003400c80631f613ef684082510b7d2b5e7b78ad69f6304cc0b34fa583da3e927a6c2491e993ebe30e8b3a9f4f4a043a042e785d60b9c70f4fa184ea09bc1808224866f44e419b4f97821a279a7c8c6930d1a2a3a7c6c6070d3e2aca7c3cb771759049e093812f00553bee7408efa9a7703cc69d426b838609aa4aac1e912a93e0634b92a09eff0dbc9c64cb180f232c2521c449148529f60128a7c9efb0dbc84748078d76201a4d0c9a10f093cae0628f2a9ef7145c8394f798a2a41527b5c27d222130fe22591d688f711ec61f4f23888a3fea78bc2cb1e2d2fd60418bf491fb44fc47e4cb98b2a32e243fc0cf10fd06de18e81b69ac702e46b14d6989ae35a2011c0231e453d7e28d907e909301d442440e981d2410a0cbc391032d08f6197823c9eb30dac7ac4f4d8c3a4f5253bc6bf14ed29f60088a7c9e83187c9ed49a1a34a2682795c38d22cd3c8e007900297030db45c04f1986ce4c92784c54325393b8628e90829c9f0d9c9d84e4381ca410a61cc4fd1871385e0288f188277072c09d48d7855e235a708c2fd0c2241826ffc4750c7a101c90542ff85fe09ca65bccb705b537de29790d890e714744394df389a648248b04def8f020d026b2c52f1ac937ae13791171eb9379e328864f1e5e374e20585e49b8f0c846b94db39ed647da6d8c541204536a618e8cb71701364635192bf233e47841809240851f17c4132828e81ef01c404880f69b0310a47f484269adf124c7084d6583e6256a6acc485227a13a408b93f69a8f14846c84d438afe356269dc45d180134ce376864d0771349e28f90ba9a371a2486a4d1988d23e22616c36d1859345e5bf827506b9344e2bd841902c534461b58b4e9a1f0da416d4d0d9b02195a685c2f904e60bfc1ae4cefa52243723c7c78f0681334e34986ac999b09242d7480f8fee35622d7c80f0d8e1fc43bd85ae9993188412587ed0ee616be6d185ae99833bdc5fd4cb784aa3e1c12c4cb39faa186a134c1e90dca32cc134846902fe153a410c445104132d60e281f8996714742908db0995717b43478f5297f30b145fc4c9f88ae10da64ec44d21f1324e0dd804b037116b63df86610b5932462728b6f06b9321e1b68c32990b04140c44c7780963e3263ac463232931965bb8bbe98c709242d8833898b700ec068818f204205c249ec2a1127921e630e8b1a90eb316c43a887918ba15546f54c5d9bde0a04664487590ea0a1c13d8cd70aaa334a62dcc5b1b9638742aa8e1698b7316c62e82791bae15547254c5d997615546824c5ba346390a09bc633026d316618e86568c7318e47fc4c518cc23aba622c371037116c68a285b09883147c2bd4c3f843240ca158c08308c24412156c2b11a8e34ec1568d4296e72dcc2978b949873078c9c84c2f86de425a616c31d0769309615d8d6f0665307e1f784b90cfa16e260dc677211930461b58c10982b0a9c8b7901298270be475e85e49823424c4918ccb2765302e2f98bb4981307a42a64c078542186a04ac0e9012930161b583d98d120f624f7c6bf13dd300e22381d50f593006181910897ef03745fb4bfb86de0ee2158cbfb1c9e0ac46ff4bfb85660abc6fb4bed81be407a5c6c04f17192b3e2b48bec917f2fec45f8ace97f734445fd8d1a97ff0bc48d74bfb917e) (q (ReplayFast.packedGroup 6 0x188c6b04ea19e5a3e943824e998a56256a745c38b20c64e6c4258ec703c614c478c4e5785ae3b4483947518a521d42031c63520c63f4433d867700c60d7a727c87b03ed1fee31a864e8333066427647eb8fd61fec8a54e079c0e1b9a71fc0b51d8136860c888309a8f0f84617d2eb21092e5e29f8883217e32b2441c321110513861908319041232b427080ca842b0e2c7628bfb1efe08541008b790b9332b4374421587163b145fd8f7f040232b442591550dda19dc22d85c91b41080e1c58ec506ce08542908c2f07720c8418c8203172e05dc441c87b195a1382425c38b10964e6a101cd47040614fc44142038a42080a3adc247247e0c343f9875b1d3133862f79186801b00346704e17801a42ca705c00d211d381e00690829baf00348534dc9801a385a6c5c00d2055049e00681269b0f00347de4d7f801a393a6bdc00d1afd2b5e0068ad69a77003469d4d0d801a3432659c00d196530560068c14856300341584cc1801a330231cc00d0c7135de0068f42971b00345c6452d801a14b2600c00d1801180600686009ae3003472b4cf1801a38fa675c00d210121ae006886a99cf00346b84ce5801a362a4b1c00d12c50d3e006834e91a300344684985801a2612671c00d277533160068d86862b003418a4caf801a432a3aec00d0eb90dfe006837e995b003483d4ca7801a339a2aec00d0ab92f860068f58841700341054899801a22624fdc00d13f5200e006880297bb00349d74bdb801a4ec2584c00d22dd2a2e00691768f4f00343d34945801a441a499c00d21dd249e00690fa923300348854721801a1c8247cc00d208d23a60068ea8918300347fe48af801a4002454c00d1f89220e0068fb490f7003477b4865801a3b32065c00d019511ce0068472805700340154497801a125a430c00d1d41019631a82a100c9216e31a906f054219fc33b90111dba30e4373484ba7a21ba2032c0650dcd1f2631087c8901314a46d947c98496416a101c00d04050eb631a853900ce0eb47e8867903ea0d64404479d849215fc3c4c32725364aca37cc5ab0b4a4b221a4c34922b90196808806503e9183600686350c9e07dc8968b090c2a400433b90628bfb0da484c43b185424d8c603409d813a45a40268bf0875f0dac8d443ad8a3214e433e86770a02183403343a986d642aa1c1cf11212a07c61b985271fa1030e2c781f4817f00347ea40b1801a14e4697908300cf14e437340658b2e17f2031cc390c29016600691cd21260a74847401d8d7e3ad2006c01d001a0d2400e800d1bae3a2c2938059071649c200dc483211100662358eee801b003400d851b0a16147403188c1126621ec00c894480c723a42ff885a803700743ce805903e2030c05f854727350066241811f22e900360338063001a006c032801904b223b200cc01907de33942df406580321a2400e806700c633943c440198f3a02fc0338d7b00ca0064058828905020e0c8fe815d1c450e0e03380631516315465640b1803200741c183a901610e0e6728019003a435c1d580b18f3a00640588d7b03da019447c81f100b21bac29383830a2a0eb44a288af1dd902c600e806700c6003400d836d075e0ec46bb4019803a0d9c672806500ce00641408287186e1b3a00cc79d11f235ec032801903e2016467280b1070614541d689450bfe24621d6c3ad1266230408f91d2875b0eb44548ed30492476c49343ad8a2a17fa1c1c01d072e21ec43088650d221ac42418ceb103a206c3e087c91e92131c01888b48163007403380630a4e427437540699b92382c2aa8e0680cb339465380b1195e055c441838301be019c031806500d21b3c5ec8bdd04ee2f6a034c3670039019600e806900ce019403183ad074e2f845e88bdb17a62f940e882eb067a03e4222884b0df132be65380199af601940318019001a4752653c0b102ba329a656d0250039329e033806319ca23b2058c79d1af602fc0328063016233947d88cc723fa32b21c1cd7b0f3a030c05f903d0a9a00640068133003a07b4033806500c605840f88ce507062f6c3c4c3ad05090e0e00e86d100ce018c1c18285074e19343744383803a0e5c0328063194e32bc66281c501f209dc67183a719e20bac19e90310f120e0a81ec1ed0f3a0074033806500c640f40b081f100b21bac672909d874e0a1281ecd7b23e902c60328063003200340584d7b803a0834672909d1af6055c856903d00ce018c14250ad803a0dbc90181bea07b0c7400e4d7b803a0dbc81e86ce99cb003400d8d7b04a532b66568ce4a07b019c031800d003640f45f38c5f04f2312284ec01d0f3a427402c4d7b803a0db4006801b207a1b3a6bbc253153532966bd8ca504f235da6ebc4d9003a0194031821b02d1372e28c86ce9977146c856488380ce018c4418dcb197609e46eb4fed86e63fb285dc44507fd356626e8436995b019c031828304ee335263ec37105a5318e2bf8c62921f028403648cb89061aec88f40b18266058a00ec01d00d2018c1a584db1e26109c23c81f0803b0074465890f0f3a02c448c91f7103a1dcc032806318fa058408b9141115131f60f6891923ee209c3cc806700c60e8418388a921c63b4a058c0bf0162019403184d1217605a4096821e8f3b135c3ce490fa1b2243a3f0c50f1ab1007686c88cb00ca018c00e8117195a23e40f8816103da) (ReplayFast.packedGroup 6 0x35fa024c8c507ea1aa400b875d0696079423c8fcb0ed6135c662847b0e4207740f3816502d23f0c03780490266176c20f41e587ea0da400b81e50e42032c14c912483cb1d745ae83f51ee61aa4357881b1d4a0d2c0f2826d0c461b648ec83730a4e2b541bd90ad26ca3464853426d91ca195413684131caa0a246764b5d9fc226cc7da4ad587ea47642938d8b210109b647284110ca907961fa83690eba1aa41a58d0711ca2e8c2028ad52156302c13681e103ca076c6de81691bb6063c03780971a912b561838f730d5e209c3cc86a906962e5c136837303c207940ed89ff1b7a366c6ed8ad503e63e2a136c26d03c62d72683c3f5060e3dcc357881b1d4a188c6838c0b215a1b648ec853706e6149c8538d8b86f634660c293150a11341e7b986af104e1e6440d8ea5172e3d0c56a92e12346467a5d1c3f511ca1044327426d802e09b480f9192972f3f84947904684db0be4136801319c51d761fa83691dbe1d747f085ff1f6924ee00b8d8723b6009c21c893b0a492cce00b8721138732b4328497d8cea42f2472c8e50bca0be42d4494188f23e22462c5f10be63b1a1fac8c51d9a25041fa90d692833b3468c88c512fa44844a0497d802e11e486a84cb1d262e946c0853f01d6053465680cb2246195433c82f51b15250676688c5202a13448d2897d0d261994683894092fb405495e90372349250635f86bd279a17b45d148c59a3223144a08ba508f23b345cb49419a32270c462c8c5227e35ac7668b7d166524ee24d8543030614223e5c9410b8e24ec4be87cb1b4d231646281ab010a231289ed1b315f923164628ecd1a322e944e18479172f135c6c080170cae3e0c5e4897a938711e400b8d7b043640cc3b586e5172d231676692bd118a270c8d391a4938717cc4e14b7d8d1e466a1fac0170a4642341f783f50cfa44f46754b7396e614ac5be513f8d0e1d2268cd13f0d0e1d2468c513f9d9a435a2f5c5eb16413466766913f08f2195c3b58d1914793b7e3548ede9a3311e410d90331a321daa89fd1cd227e0fbc2df908d0b263b348c191d50a162cca8eac3f504a54736766901523062cca8d2d2bd2349472e0c393a8a0b30cc482c513f9d9a460c6b58b338be244fc59948c58be623128ded1bd14cd46fe202841ea37b144c53045e38bca4c5c2f14ecd9d9a06ac8de50818a5e42022f1c5010cf2178a8dec0851d9946e64cb851514cd3b7e2f98edf2367145c4dc51b18b1a179418786549d530d9c754518189a23e6a766cecd22ca45cc8f083e1047e460476991af94c2145c4cb51818d6e3b4c4cb8a61023e0ce48c0861f14d93b3676685f3141d3b362f982c114d12d5e4e18ecd16ad469e34985f320ba1af44ed51a5922a197a8d1c9b3132d2f1e2f98bc6a33f17cc53c519b8d221a4c544513f8d5e44fc40e5197863a0852892d12505a546466578b6ea2f7039416b51798d1245de28f907ca2eb147c3448edaa2df14445324931830224c28b4c511162d459e357881d0f821dcc2c685b923c20f8411f9232a2c71dc43be8eeaa2b3198c2534dd39ba6193a8abc3690b520b4c16b8675218e3f9a8aac0171341444e0798e16932b188c4ca86dc8ebb005c8d08c5922260c7431f8b99077208143ae5151876a0edc102887a9feb24bc7fa86e69de71484779514f8afa4b4a88fc0c908110e8e1d186ce93c717c44f15077824e448a7e2c51f08d241da2bbd0250aed0fd600883f51f8a447a8a2c51116313f167e78687002e16e433e86771f8944fe35e87e70c3e1ada687cd0f0b7d44f60948a10a2730aa4178927c977317c45dc512187de13448905133a4f6045c97f512b82ae054c22c5129a42a12b4774811720b226cc4e44b598be22d62892cfe705ad2e661b983a7173144867e780170b7219f42c98dd6a23f005c2df85bb07ea33aa5d4c67f175216ea88bc5291771444e8e180172217468462c8d3b185944262979094a20f164c0935105816e031c10f50fb8c3a2cca7bfc4d121623dfc7cd50f99c16142212bc029002a095a878c45d0c9a11f470b83b8a1b317cc86c50ef84361aca86bc5f321ad43b62f88b82a1c741545c950d98be22f0a86bc5f1165540562f99356918b17c45d7417984020dbc28e817911893106266821b1881231680a88c49adb005c43d8d6d0195432e1b7919aa17f02cc9c041bf809e06fa6d4c36d1b5142065a59080a167487428a8daaa15b17cc5bd50ab8be62752853c5f31725427600b90998e42195a849c47508fa032a847d17b107d4226319864ea10714043648682a10317cc5b840f78416032c39080f6a0f718f43274fb58be62d9223dc01708f2135c23d864f117a3ed2839c5f3149d2b562f98ad4a08f17cc575503d915e193a818c5630c9d40ae2a681e30a0d404622d864ea0030b4c83982d69ffb26541cd4fd580062f224bfc97f096d3f166e484ba9f7b0dec2804fb58c7e032a203c63d080e17927d8c1e90195202628688089f4b086460040b18a3202c2239c5190af615d429d84728bc719f42f14f7f87d2049a5a2c51716892a0e7dd847a8a1f14dc245850f150647da7acc12900552f1e35d86bd178d0cde241811f066e12a27a1c52f15a53bde2978db29ddb27fc4e54ec79d8e2d7a766c9c30a2e2752763c9b313b13b061b491788bbf340c79a85df04da397275ac32727093aa64fd8ce29ac3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb43b04977869639da3b0c6a90696135c73b46d3899a39da1d4c6d30751167635e897689bf137c016876114fa1a4c355881d134a1dcc35e8693064e2ad42ce8bd5134d29f626883ef183e45947e7912b1ced250635e930e8ec3137c01689a50d7a1a4c55e861d0d591bde28d907c8b3b1f042418ee9229e204226fc02d09be1674354857b8a42083c26b816521ca06e40da85750af6079c77a8011027d1676349811723dd137e55d859d005a137c55a8513156e120c349832722ce4b0c55f459d8b3a2aea302c11723d1167626f8693005a2af435e861d12822ad226fc59d025a1af434984df20ba18149b444df9a2a137a302c523092b12540bf849316b604e22cec02d157a148c2ce455b8492492a094c131025233aa26fc61f13f9124630e8e9f10361af434983270ab64172174d2690017010482f85810d7a1a4c19391410486421441d83c501fa002c37b87610922137c302904d05d20a524f1d16f132d25de30f8df88b47334c28585a284db09b44da45a39da60f842d18c2e8303007c0c04931866224c2070c0e1212d249e3488f8c91af033c46b46598cb2249a172c22b05c907ee06f81fa9043035c4104975a26e3dfa1d8c36907611db605b876c92db009c53e44f980ee13e2307c3590c1d25a635e90708c131aec304455d9d8a15721cfc515073d250628986ac832f03140cb423d804208f2179c2f31bd524ee0408c14924f1b0462848e581ba25d2468c1c917d90b9600982e4918b25a467841fb839207ea457d301109121867478d708edb02f467245ff9c7223422ecce8119c517561938f408b3b1ac440e87730fda1af42c08d47224d156e2c090ff09421bea24bc3930722249a1d4cac9158d016628e91c7075207b4049855b0a4e0162203c3f924a505e60598178880b45a44dc43f589061672136c50d136d08d654e8515133d088e0b5810302d1015e45786e6805b00b4890805721ad07fe1f785be824f0e643b64057805a301402b802d07ea459400b81ff024e3cbc20381e5065e08d412c412787ea07fc18f836900ae00b43448017044618f4367872104da025c16c829d002e134420284b3237e049a202c4d1092e12e41f4830f97ba24c4015426d805a015c11ac3f109a201bc214422380ae193a0ffc0570cad04be1f880510979015e23a847d005a0fd40978c0500ad04be00b8d6d13f60814298405787ea11d401686a9002e0d2c0ff83170c9a1c844728235080a10442058413203e16a40f282c7053a015c24b8dd680af04bc02b41ff86d211d423e9165002e449414c829d04460964023805103fd088e00b847d08ea0b6c63b8fdf03ff13446ec816a80934bdc871402d80920fd400b81ff18b2088c6c38f6f0022009c01680c9018e2e941ca8be0805b01241fa80170446361c01681ff06623e242c5909c8447435c016c3f503fe31640248017005a361c6ff91e10cae0c5c4308720805b0c3c31e801707ea1764390863f03fe3164024837102ee00b47b882c51dce4c2c4bb406980a206d2016c3f503fe31648aa86a90092176400186ff061e18f400b87211ee621cc2a28f5515f205dc3118bc7069600b41b9891915ba302c1368068805b0dc40c582ab002e17541b090bd058e10145ee802d0bfe39b473882231a9117fe20684151cf108d617c8f3d046a16a22ecc1ff0cad0c3e32781ff80920fd400b847d08ea17fc1fa81ff0d520d2c18785d907ea005c6c3847508fa231449d8b32918b11d423e83f5002e2dbc0c045d987ea07fc7b78049002e361c23a86a906960c3c1388651062e1c842ec88619ee204922ecc5bf083223b2187cf6f0d0e16348b991e1061e106485e88611bce19342ec817483ff11d423e804907ea005c0ff85ff841a27ec29841ffa1ae11d41fa801703fe1c8432685ff1e5e407c0f245ff87ea1aa41a588e50822104c67682871c1107fe23e8475002e0fd402486510c7e032c2ff837102ee3b9c8008259059601440ff45ff8d520d2c1fa804906e20b4c17c896c898b1a4c3478aa484db09b482e404987ea012405980b708fa4272024c3f5002e23146c38011012e0124064894104e6031c5d2847518b20e5422086a9069613142a8876b10ca119c26b8d491ce239947188e751cbe01d406a806105d64dda262c04913c623142ff83f5174a11d462c86a9220a0d2c00b8d87004e004406480c7072a13141628ce2898b005c6c3802700223dbc2df8d7117b61314642927a93c7012423a8656918b0124462894188ea41ea3aed331176111ee0c290f884db169c598404987ea0124599826d08f61d7249dc39303011d761fa893b0bff0da41fa426d84da012223dc4790a7e081c819426d802e268446241e58e420b142d440499ee60fd400b80491b0e079423d89410d5e209c3cc818106e62dbc13689e317723c442ff426d84da19420c0c369004e00446718bdb05320604065426d802e0fd4357881b1d4a20743e08d87004e00445ee83690e4209b409e8181199616fc6b58bdb0eba0f84894837316b22cfc78745ff8a2a17fc568475d802e361c0088f6f1c16009c39081830872142223dc04923c208fc8b983f5002e361c0138011012e1aa40f2834b1ee60da4576826d05ae0be414c91b1019604f40c09193180244ca136c3690e42060491641e5802e361c013801106da0c748d0809705ae13946b689fb0302) (ReplayFast.packedGroup 6 0x1a4c355881d0ee60c9c78f811f26fe262418e8b811fbe0a1253ec3730a612896242811f174e2f52509c3670716018a331cf5126fd197e122937f2372197a2cfc68722fd0876104821c894f198c253859e94073894027893c93e3078c06549bda0d2002a0ecc2451b6d05ae0b5816703b204fa4d7d1590fcd269e31089ea934b41a4016499d8c661daa4cccce91c01264e62e828704f6335a4a1cb6712862d924bbc633126a304c4f649478c661654328885f131e42223f0c5e10b3a13243f08a08928748fc51248ad840e22b40f38d1292830a04711490b81224b723f5c45d08b61bb230cc7eb23c50196150861900c9241e2d481888c9311e483f90328c8f192432380ca917f144c50348b3816a0c5c17d9124914f26fc2888b1c9147091c76a48978cfa1852445c1f30f1d207e40f8a8d0d362ab240fc69d0d3e2e2a3f0c62116151e2e0a98f34846f09c417c823703e91d460f987508d23404c01645b393e23602239c4d70d2211ca137c5b321fa15fc5e5411d84de2dfc08e46198cee07d22cbc6170c32165c21b404b9c4a012c49e465b8c72185a2f0c5e1166111ce065820708e5156632d8ed48a6715642998ad28ebf4c7c59c47118d761afc5d6423b8e2208ec3aad36d0de23212388c3630da63212378c0c505521b4a36cc35d072a1b4e1ae81e106c51a4626b86cd1acd17e60bf851d093210d428345d581924be21efc6790cee0f7a2d6c6990db237bc42045a38d764c9a2cfc6bb0d7e2d522cecafd0c42281a2bdce1905a5157e897888a89bf4cbc28444959626298c1bc8ab68923145458a448d9eee2e82217cb7718ca3e1c2948b90885b328413b8ca2871b32bc69943118622470a1c2c3850b8a171c73543859c56170c71b42d985b233442e18cda867b0cf48e08cc704fa37f219ece231cfe37b210ec21d19590c468a1910a85b317144a341fd871a18020cece611b3a0cf4719412d806200bc45f412181ae07f2058ce6b1c6e171c73e40598eae0a4201ec511136d002e0058a6d007a02c47868058807b00f4005899714c62d14530403d807a0162058c0b1001629a208ec3010dd102c616c8059001600b405881ab235d02c635484cd0b46047434586911ee602c48b78998823b43fc1f08f9b13c5046e4ce851115210166005842f00b2142c8de91b907ea04b424a4059805a002c217811d0d7a3db49ee8a6114ce26cc4d7899714c6048408d81170d6220943f2881d0fa61f0445188a7114a120c77483e122e629ac961832900b22994404923b1d363f5c21693d6823b00b400586bd023a4f747b6411d855600b4005848d0d62265c40e8825104e296453388a511461cfc3f2879903e6425478883a10abe149c22381d505c20c440568c030f161c440ce811d106e3de40b6813914ca42d41c2419d8d62207439f890700720672246c6bd1eda187c68a89ea885f002c01682d9237a46e40968a630d220fd465d83e121fe29a21fad3a314cd0b6600582d9005a0fd435e87bf103e3dcc35543f58d7a1efc40f86ab0d222df445989a085b31874534400b801600b434982d90d5620743b9937f14250ba640e881f0fda16b216cc00b05b20fd4349802d0d5620743b982e887eb45e416c800b0d2600b4355881d0ee60ba4217802d00161a4c35588250fca0b644de8b25161e07cc84a86f10a4e40fc58d42e9937a2f5458042d980160b64349802d0d5620743b98993213e05fc58d87d30f82148410783710d52168c58087e10a4e135c2ba42d980161a4c01686ab103a1dcc4c988250fca12341fa8b251216144c16c86bf09210b66349802d0d5620743b98993104a1f943e08db7047e0ba416c8b751286016216cc48305b23ba21fac48d0d2600b4355881d0f82002c5928b2d161e144c77484df0d82167c1fa44df8d2600b4355881d0f822c947a48117164a144c4858b2d0d2600b435588250fca29dc248c059163512360058d15160110be0058ac085d3121484582d9a10a0f842be85bc852b020403e82d881ef424c07b4123a26e225a08cc52123b5010628e91da8017002c0168db7047e3d748f086a90b7e08fc1a582711cee106c476403d899a00b435489768017167426f8123091e00b400586930d7a44f482e400b8d261aac40e8773228236dc01e881b0efa0c9c41d87550d7a18742c090ff20be01042ea82430922417484281190a220654005848d23121bd41ba875f0f620a548a5842f2099048e35481230d2600b4355881d0ee6450408b857a8247048c2ce802d05d21af43498b5720ba123e9a889b31f390ba634986ab103a010457189408247048c2ce8693005a1aac41287e5103a1f4c3b9881b1b6e08fc17480850d8a450408b83270d7a1a4c702935126622c2c24180590df62c5c2fc8e9a85d3048c2ce86930d7a17ac82e4123831600b4020c693140643fc02086ab103a1d5482f85810c3a206c3be87730d7a0c9c8a0824320ba4214248883b05d2123424781228b4704b42bd459d8d520d2c01686d30b461a4c26f802d0d5620943f2881d010a26946db8dab243a167484a8a2b0a4e14a481f8a34934b1af4349861d140642cc66945a38d1245dc26f8d150b464d5c34986bd20ba2c2c349802d0d5620943f28f9d266242542938529207e2c5a2d1c02d0d261aac40e87730d7a18742d190fe8ec32f245148bbb1dfe25ec7fb44df89be)) (q (ReplayFast.packedGroup 6 0x12c11f87e3009608fc6db804b047e29ac4d3860b22ea207432c85e883e310ac8b8404b8232012c04d8abd137210145908a6925e22cc400581f326ae2c2c6d981f10425101602581190c0a101453446058c0a0464025809b16620e340054605813604640258abd137229a43028379022e047c57e8b0b22d62c5c29b8a81031a256a302d1410ee21dcc7528791132a4b82202c1190096101489e860522d516ae8338f1d21d50cf608f83390b564c42025c5f3067a012a148c7730ab5012e04d86a9069617cc005824919e60a442fb804b0cb235e2330c4dd1d79197e5338a59132e07cc77b8a628cb3265c08f8a6085f7031417d865a8c9317bc6a1460f8b361d7a01ec50d0079157e60d84ce8a6b1aec750435386a6183a23dc0b322ad06662888198887f037c21f42b78d8a0ada1c7c0b908f50cde28b8336851f1a5c6fb42038386316a04dc09b098a0a3c101831d22863df4095838f195a4682101c203013613141478085097a026a101c09b098a080c14744c5805a12f630681f70c6a0c64190864f1aee0e3c3748fd10cf622a4771438d8c6a1daa19ec2491b6d0a3e04d828f036e0cf45c0421da2864684320821d0a6232bc23f8c58867b0e2c14c85311a4223e432087eb20c90a3e147833d013604641b3838b00c64af46794291852212f44d3433d82320a3c04d838b06ce4d5c0318785257a13141c692fd06790e3626293cd0d590cf6355881d0ee6197c19e428f81360a3c1b3838b1e323b1429a83190642220c81a80c71a420e34819453587160d9c10d83b8851f026c896838b1fa214f429f8e4e8137026c147802c891f092459d85810c3a14d204dc28f013604645988faf19e5026e04d848f063a08342af45f785423894501804b0022005465d859d0cfe241c850459d980e41d421b448f81360c742ce8f69103a1dcc34686bb21d6123c3448edb0a16192404d859d063a2e047ef90eb091e1a2476d850b190e3da440d8ea50d1a1aec356831d265a06dc17c81190eba2cb458b8a69169614ac84886230bee0dcc3298cc30a623aec7204421884214c2247cf69103a1dcc34686bb1ad6123c324c6ad0bc318742ad8a6c891f35ac34686bb02321ab424789da8b3b026c18e821b0abf14c41b98f611019156686c802d0a6718cc8d0428f851e026a264c6231d8110861029092877b0d54401428f863a43aa0ecc6590ab21ab204dc1190136076414785e10be641cc0168aab048a4dfc3bb8633126a1d9c149896f0ca10a3e35b85f3051e421a0ecc3bd08420ef408c8aab03b2293a25ec6931ea110866808a16877b04641de89251ed20a3e40e8773051d0ef67b4881d0ee6283c1488cf2867b28744c58bd513e5026e04d811921ad026e8c181190136178419e82491eb63404528433d9556198c527409b813604649458f69103a1dcc35d850b067a0a443f3433d9ed220743b98a0f051f4dfc53441798832054c25e409b8232026c86c9087103a1dcc2f985f114924dfc552412b841a2fea04dc119013604ac14784c9010a0ef40bc833c877b460c2108f6d0d7e19847e08ba0867b0dbc10683bd17f60bfc106828502be0cf2264c11901361084147927e894f1d3c41941798a3a34b40bc44219cb617aa19ece771e6a1e2c51790ca851f046404d812b0bc20cf4106828e867b460c355881d0ee60a442af85e1257a04ac0bc84a70b3a3d8c35588250fca20743e08773162e47ac01f833d1b56492c533433d8d8a14cc523905082f30c840bc927510f618e4338833c851f0dbc5fd8b99077904ae6b5812b21b2421c931881d0ee60a3a095cd6b23061aac40e8773051e49fc095428f8b3a0a3c148c55b134d0a3e4d989b882571fb44a1812b0492437459b412b9522277a04dc1ab0436287c095811921de4b1c293809b21b24934818409b9506026c23c821b258e135c26491830d56208c3ac829108d211943298421060e01ac1474291a1de1b3410d92c709ae153c05c81e303ce07a48a883b9060e0a447e38648852301ac0a9887105210a3e8c186ab10461d64148921d122a0a3c361927f04922f0a361c9b30b39132672d913c87a710cc1bd42e9830a052c0f5412b87c20464264812b094e1b0c86c412b899204641f082e90a3a0dbc106812b07ee0f4c1e8892285d3460c6b587e105d2498c86c44c98232287c26446c39416421a264c3e10436460c87781ab258e142c29386c321b240c431185a30b3a400c26490ec8d87460c35589bd103a281c3614a1f8a3243ba505c81d0f8217cc2f88b5f242a2e6a361d13d0d85281e3f682490b691b0e93f8aab1742277c5128b64894f2be48c186ab103a1fb43b987c1137a129c8ee90af14f649a450f44a7894e1b0a4dec6ab103a1f042ce9215135f2c5c3108a0a85d31aac40e89af24fe0ba45b2404186e201020dfc0d51d0504ae09581be844b163c30d8c75044926be3e089ae934b280c5f841298cfa04a4508433d8866185208cc33d023226f4834800b232e47844d281b6937b41a408c80850679046619e811906de26f24d2d1a118b2262622e84e4867b07fc4c48a61137a281c5c08fdf134a47840ff898927961aac40d877d1eba09c418e8aff067a2a6c13293c902ba29f2503c9a503fe26240ec8a069523047c548498983fe26248d789a51522047c4cb4a91a2764b3c3554989a3c23d7413889bd134a) (ReplayFast.packedGroup 6 0x15440a686b902b2445400f8426829b22f42bc821b0e763f2c91785730a42146436690cf1bba15447a782f71dfe2ffc155801f084e05640a6880b002e4274656863d00aa0e54353849d04b20fac2ec401f8556119c2078e170196427400f8d371ab621444308d891b86368467f4861837e3a42428c02f006e32a2405ce73220239bc0df8d4a8e773f2c91785730a423d3c17b85190af2107c21484671d7a05640a68e17043622f477f909d1b0a39ec6df8e731cde352c7e68e628bc714bc97d8f808bc3116c7d8459d80f24022134cecb04d113fe26e85448423330410880ca887b018c2dd443784aa31341e9c249048a293219ec1e91265013602690e88463087421b422f93f226920dbc69906822a5c405404d8f821dcc4ab85170679001e1b382a1063a06dc8359001000e087402682311dce32cc83a919c83af08742ce41a9805a36da0c1c4c31b49043e2698fda8207020c08192d9021e10f421b80b7018e1782087c1030cae4b6408785ff0306487c27b81a903ae3cbc1178935252a24ea117c43908c6178a0ebc18309ee1a1c8bf818302fe075a115c251049e00aa0ebc1a925b2075c0efc25110c1075e0eb81a9030613dc27f810f0bfe487c0418687252a061469b837b112a0f4c2c78d9312f61a0c77f90e502c6136c353412d825a01b20ebc1a9030613dc08785ff243e020c9a9929519d642320d4c1030b7646143274183830616ec0c185b925b2040c04180550c9e254409e4183a5b219f42c7925109bd05ae39f8f26827b2f741b2410f8206193c8c284630b72465404186871af6372a084c89506c9040e041845710a2163c8349013232a0f4402a813d0212105c77e908d0832043c081802b0e7608bc397410fa1ca404c83480550b1e35fc5ee86870d06043c0b5410990a2404c20b813d1dfa41a40d48457232a11f42c7908d083204240c190590a59060e80990690212163c04186871da208b427f865b03d6059c102834a821301541e8858f01061a1c084802b1b921cec11684ff155e196a09ec47d10a2163c8469013082e10648348457232a06a42ff80830cf208ac09e8025045a196c227873b1b8a075c0ef8162827b102c908841708ae4654041852d0306217c849813d03d64114353814f1d85060e0c1892390be424a115cf2f0456454c7d04851a626214495841a98106163c0d485ff2052217c47441a988ae404c8ca84fd20d206a41e8858f07b617fc34381dd03ce106420b89230ca218cc4a8894319ba3bf24a1c6a71da214b408481629247404c83480550b1e1a1c32686cf0c2e0b2495782528bff248c7e8863508c2404c3278651232a150c2ff4923a5b2248a492c53106da1a32491c43924a2118c3764909920e16e42c8858f2626108a483d013262d22fe06f84709153018403d844b1e8d228e12482451401123610a800a809312340248b88910711d42f0406384aa1a1c37f8bc10109015e31a912d0c1a07dc3fd80f508ae018c44181f50cee015c83148838f4e150c1c98fd080c718343fd845703ee03d431a8c9f0b2e00a400a89c50f4e096c1c9804b06d6018a438d0a10cfe301a41cc17f235219d476e48038496402a3f6c5ef0afe174a3f1c5950c2e0b1412a47e1888620d2004c72b0f46130c228800924091e2e01a806d1b1e035c6e8449d893a3b423c2cb3114d20de455e448d809212321ebc3d71fe909e64c98e1d1a0a09e4725475d977a464a3a8d18f086d1bc6378818926d91d3e3278a3d0cad1b0e71584511c651ade308864a8d5b0fbc09485b8841314ac104468da2f64492331cbc91776153a19bc245066d197e35f87508cb3423460f8fcf220d0afe249868926a60afa305c9df023e2d922f0c6390c9d16d62f789e08b07288c08f899082631aec98c40538a4604c40298a108ab31aec41c4491a11e3e0204ac04d0129123e45f8a0c84db11dc7e28652807b09b401e849086870314063864a82d70d2c0b5426382f60d8a10ac215005a005c0ec859b0c1613148d086590c4618e4100853106e62b742ac425f88ca119c376421d80524a7a10ac1d90b36097c302831d043a085212fc1d90c160c7432f809b025608fc1b9848f0d1a3da440691f1103a206c22a87ed0ee61df48f18a6d0bc20c9c9e492e71eb63abc2da883b0686098c12f803f01f2160c318880512121bd232fc59b03b20dbc305914d063a04ac32c865f0c6e27ea32fc36f229a419423a89fa8cb30a844fb460b8b36181612a809a8bdb1884451453b9a7e17346a744059a3a0be465c439f8afe4a6a14dc2a10db1046e08d85150a1a266a0ecc59b03b1082629789c883b3012c11f81d904120a6c00b85ed1da646e4535865f134229c214dc04b047e36dc025823f1a02002c533899714b227ac14d8cab0c160c9441382a1073d07662f981d904271a4c75a804a83b30824025823f14ce46e44cb930514da076449a89ed0c66095478b9065136636a4530801526a6327a0ecc23f14d61a3c9828a6d136607647a9860b14c2269c192881b190e3a94532806520ce3fb453842098be60824025823f1b6e002c025823f0fc6269c109829b826e29aa109c04b047e182c40e877306d20ce468d865884130824025823f0fc618746db8a6c8413012c109893513da18cc12a8f1706da0c74832829b1b5241b46bb80150412327c29885191b9614ec1ac924e8427))) (q (q (ReplayFast.packedGroup 6 0x334667878b006a406c383870d1eae34f4399874d01ce07e4710855107321e1c71384dd1f2e05c407f8d948627062c4308e2f0626333c80d80e08627062c02a8e29007237344308e2f019a03b40718e211a7a2edc16687190e361bf43de8a431c6e09a471383990625015602a8ccf0473106c7184203838e0714713810d9f2e365202ac03900d601540868168837f064c101410d8072373402a8d95038a01ac02d808b10c238bc066840d1c5611140df80e71c420efc38590271c3e08e4086807b00ee38b46da811117190436045806b007237342068e2b037e039c710805b00aa36540e288611c5e111406683bf0e16409c70f810d06aa389a1dfc06b0119043603580391b9a103471581bf01ce38844308e2f088a016c47287070119015604580b3021a04fa01cc3bf1c5202bc05b80b5128a388405988f91a7a03ac667887f0e121c4c017808b0cf61a0406680af18aa25c401c808905560b346f4818b1b6a01547f2819117ba0fb47e18d7c877f02bc05b80b5128a388405988f91a7a03ac667808b0cf61a044308e2f019a31542188db5203625c40c882ab056635f46f4810700a237247f283bf0b364712218c0b3016a02dc47c8d3d015e251471080eb199e0b344b843db89ba0f6a166c08b0cfe19ec3408c55055e0b321edd2251c590b368608e1e811b333c43f808d1a79022e0458e30840725bc6be4135990a36d2045c08b01da218432b408b826a34f40458e2b199e21847178445019a43cc43f41bf9a7a333c01788611c5e111406683c30e2a1ec43dc846d0aa21e1c26e80cd016647fc0448c3f132504d60718ccf01ce250a045c08b01c334f4071808d81ce05d2045c40d10c238bc066808d1c4203c40768dcd199e11c47558e37011620f43ef8e2c811738a44308e2f1c6a022c06680b318aa175c1ed8e2d088611b42a890bf0f0e457432284dd09f600b46da8b11231629bc10181351b290236183841502e9022e4308e2f1c66022c2aa8dcd01d603c43a9408b90c238bc719808b1c560b3469e808d1b9a03ac0788ccf1c4200bc0708e2d134a0c240df40e181d6333c0788e2101c221847178447019a11b43db8a9b0e26205415582af12b5023603a806110c238bc21f80e110c238bc2238995199e03b471082e105be389c70f84310f6e1ebc389808d1c5a0f2464e87b4811b033405a8611007237a483082ab06b2240404640e19c6e038471080ed199e03c46e688611c5e20cc238c7b907871c2c43f40e180ea01844308e2f05c6038421f87b91b9a1c2c07588bc859b022c71580611c66218471780e701ca38846e682cd1c5a01ec1e18e3705c610fa1e1ce2d079203946e680e71c42038c667806110c238bc7198623078611c471443c3806a1f843dc87b717de288414187a10f5e0b7c1f38619078511c6716807b01ca37340738e2100c2218471784710af2387a238c04f01ce038c05a8a9b059641845589228859b21847178447019a11c40728dcd01c6333c4308e2f019a1ee47a2800101ce38840718ccf10c238bc05b8c5505c20b8c16f8e271c6e387c30884391bf60efc8c782cd10321b842e08c90811738cc04584e31c5a0f544cd8d3d01ce25424cdce330116138c71683d5132a333c07689519c420b8c16f8e3712a2387a4cac8611c5e111c066901910fd24060c78db489c72184717844708621ee43db870b0f5e138c71080e701da22f469e44e390c238bc17082df1c4e387c2718e291ed6103c66744e3a44a138c3dac3591b6910c64308e2f019a11b2045c8611c5e38cc223808b1a7a038c07380e51c4210c46678dcd10c238bc066800180b61ee43da870b11a20004036443190c22404717408b90c238bc7198447019a01d40458d9500ba074c75f408b80ea21847178e33088e033405b80b5015e266c6e680eb0862333c02d89951d9e300c6da8e27199e00bc71080cd10fe1c24389808a934b333c017805b1c4201d44308e2f088e03340df846d055e1ed470f8ecf180636d41ac8e26933701d44308e2f1c66111c4ca88d100b601c4667499590c238bc0668f3e932735f44b78e2c829305246ca47538ea638824c5cfd71b6925be0c5818f1b6a0414907495b9c22387a4abc1c9038e38cc4aa8e269287444471048bd90fe333a045c08b055e0d6470f486181ea388407787539ed6333a2f5cdb5091f43946ca436f98321b3a0d4c1a9048a46f40d4836f117a0c3457c8d6b0d8a4dfc3a9877706e61d9c1b5817f1d5a0d821b7c36f1ad6142c74382150bd50dbe2858d6b06de3fac74e41a990c2123c2858d6b21923a746b58215237a17ac08c89f9047e06a2430caf910c23a742478d6b0a16002c2fec17f0bf922f67078aba90c3123c6b5850b21912146242811f25a9202e28f8af28e77089480946b985320b5a2ecd09318b115e616f843e8ae7035c79b43f98d3a1a54559427b9346047c53f414d848a285200fc5790ae614842ec8e43043222f410d801f0d9a05341fc8fcb201e109c14a872102b218f44908e771c1209ec718414d8af2086410d814d0af215cc29085d91c8622f400f86cd052a0b6c39084670c7a109c49081591cd238ac13d8e028bb315e445e85730a42007c366841f0432119c2ec82950e42032c17e868c8bb3086410d814da01e3f2a00fc5730a321cec63a88bd0e763f2c91785730a423d3c17b90cf0af2) (ReplayFast.packedGroup 6 0x38ca0a1c3d11c62013c0a184d107ed050e0278039012e40b47b78b8d0292465428e81428293052471884171c5e08e42068e2b022220142228e35009e00e404b846108c638cc0be8e37070a17948e88b730bea18ba0a1c039205a013c0a180968293013c01c8097205a3154863414386e23154367410786d23faa046ce31011a0efc717803b1afa00dc2228088815700ec6be8db50322333c07d887f0e0e1c24399871302de00ec6be81910072073c0e68e331c4e11845458919015502b6056841d199d02b60a48e2b007635f40a887070e1a1e8c3a680ad0316064c69e822709fa38cc004848e815b00e420b8e291c6a0f3c71b864d12ae050c7108d77020e02b20a8c0d7007635f4018806c8293107466780d7007635f40188db500da1c2c01d8d7d0e6e3f5a0a1c2f7060638840838e26826b13742a4410781ba3eca073c4c3029238c2070c03b1afa079c0ee81e31b2a37346da818d196903460ad8cce819b363c7ca87e0815b0784713403b9c62135c01d40ab9c3e235c710408d999e00bc43f80cf1fe100ee01d8dcd02a238c201dce350156033469e80ad031604d4714803b1c560f047188155199e21fc418870705561e8c8738e370c9a0234710403b9a7a034401d818b0826403466740cd815a033405540ad8072401c0568ccf02aa38c2056cd3d01c221fc38380271c6a1e8c03580ab015a115c09a8e2902ea23b4484864d087238dc3f183cf107a38aa070c06b01ce34dc47640ad815a050c71840cd836631540d840ad9b2a38b471880ab02aa10446678e2b015a033412e8d3d0f5205d44768ed901c23d3a056c0ab082238ac2258155199e38d402e807b026a38a42618e33015a062c083816988b6005c02e803901ae07147c787070e661eb416e80cb03c643dc6da40ad81561044715844b02aa38d403d813b0e0e1e8c443838512aa389c0a88dcd11ca02b209dcccf10fe05d44768f4f1a7904d6055810d882e38c2070c1a301c103fe0ed8168815702ac71840e588d2032a000cccf1066072406f87b90f760004385874d10fe23840908d3d061637a47a78e20815738bc0a88155028637346678d9501ca38ac2068e291c6a363c383879b021a38cc07f8db5015605d2086cd8f0e1e1ef42aa8447106903fe2328c3903c6252471640ab9b1e1c243cf87070e56005c01a8e2b038a016c06f803918aa315c03b80ff02763cec34f80ab11a21eb47198449088638dc71688c10bb60f54713833b021a1bcc110802b00a248846f4410d878a0f1c7cc40ab9b1e1c1c3958f3b0e1e1ef401a803905ba02ac0868e27117e155471984651f61043601c837505ce22d40c5818f1a7a0b1c4d840e582a237340a18d95038a0554667805b1c5e037c2228821098638cc71a801701ca36d403b81110e2a3d1c09a8e21021a405c69e413580722fdc1708e371182389a086c15502190446667870b0221039671a8ccf1872078c71680e50e1621fc69e817511da068c7a740e5802e00e43dc88a905ba032c23480e4822321fc69e8175021b3ffc476410782a23732075c32722c64502073c4d11c6103967558e3681c700b459a40e1827636d2066cd9910fd02b63268e20811b0abc1598e1f00c637a2045c9190ca9022606a892b0111021e0a28d9480ab11242238e37194e38ca01cc0e1007238cc0438dcd039221847178555088e033423687bb0e9a07e40458d7d010e373402a80b30316063c09a408b90c238bc01c8e33010e37342aa8447019a00dc0c98aa10111021e07580f102e9015626e8055010e36d40468d3d031e06446e68d7d01d603c404580511535022e04584dd00aa021c6da808d1a7a06446be8107007204e4394408d8072022c26e8087027236d402a818b01ca37340c68d7d020e099a043c8611c5e00e4719844701160d5c713835b03aa387c0438d3d01c6039c0728ccf1c423734658855507321d34090408781160d5c713835b1c3e00e471981d510c238bc22380cd010e38840768ccf00b60f0c4b3408781160d6c70f83571c4e0b9c01c8e3303aa218471780cd055e021c66780eb1b9a155404689ac810f218471780391c66111c066805b005e20da02ac8611c5e00e47198447019a015469e810d1b9a03ac0788ccf1c4238c408881451b2a021c46a81bf1b69021e017805b00ea1ce438b80ad0612021a0dfc0f11c4203ac66782cd1061044601c8e33039e074c2f5410d807238cc0e488611c5e155406681f9011b00e47198861094e38ba02ac8611c5e00e4719808b019a038c07380e5199e38846e6805b0aaa01547cb8e2707760e6417081fb0e8e300c81988da80ab218471780391c6603946e6855501c603346ca8cb50e961c2c04640398116218471780cd0072373410180551c5201c4667878b006a1c1c384870d0e661c4c3a681111b6a06fc5db8f5703f234f42a880e70f0e388426e839902e2389c07f810c837f06fc070411180aa38a4430803900e2333c3c587070f3609a40458e2f016604440c4925907b506fe02a8e2910c200e40388ccf0f161c1c3cd82691b9a022c71780b3031e06fc6da8e2d0222062426e922484d3015471480391b9a2184717818b062636d41aa80ed01c6388469e803b176e1c6c3de8a431c6e09a471383bb07320b844648f4b088a38c41dfc4151c550d561898db503160154714808b0072373410188611c5e)) (q (ReplayFast.packedGroup 6 0xee1038219041e15c42b5856f0322430c08c84770dd61b9c70389330c9a343c03e8017007506460ba811923c22cf459c821b166a2b0c31281ed0c0629ba0c7c0bb017a192a0bacfcb0b1e38e43438d9302ea1dac2dc863718ea11cc6e54175a0d2163c30d82c5156105ce1c491aa82e315b42b2801e82df00948e54169869600220aac22d209d05461248245149d05264f289dd1cce268a0a2d3e906c904ee1e98c3c825b48746d581f3114504464fd9040821b145c54840fb95ea2efc0f989e8801300040048b3481cf05fc28e907d16f219d40018db11dc21cbc24b8fb71216194a06fc6970a5e120c35d93190036156440b85a30e0a071c06f87cf08920bbc0cf84c681c3163c603824f04a238ec21a802a81b7165c2ea8ec081af099400040d58b1a16e42068d9081a32eec5e487a6819b19f42db84ba8163024c16b40ad863a14c410b8205138502ae8499098814314742fe408d861a0de48da408ba1ba1fcc3bd83330cca16ba043c521009501568be91f680770ab444e40318d1e0fe2004c3cd01610006718803b199e00240008e2d0822103471780551c5100260048dcd006205147184031806200ee00480d11b9900e623486e516dd00c66ca8e2b000238b401d8d7d199e00c401c808704b900e66678d951c56130c7198e31007635f401880011c5a38ac22580391c5e036c4a940559b1e036c02a4039801237342b481dd1c56000471680391d9240a426e8e35187e005c3d88cad1e8a0e14443403f807e3fec043c7a90f563b64387890f1709002604380091c5e15540008e2d011a38ac0458e29019a333c20a8e30811b0234714808b811638c2046c0011c5a0f2404380091c5e155406f844d019a11b466787b901423d1485d408b8012022c69e80871c5e155406f81c90072106c088874b011a07e2004c08703920004716803b1afa0434714803f001238c420e8411199e38ac06b806d01471c2c4544009801202ac66740a181ce021a004c0a3007635f40868e29007e00047168087089a01b4383813b1c5640e40048d950142388432683851c6902ae20e8e30814300e417082df05c6389c70f8e3701023f62046c18b2085021e71880871c65022e01d8d7d03260232043c08709ae022a043c0011c5a021c71583c90896018401d8d7d0072105c20d8e2f199e38d406f803100da005c08887070e6e1e8c20083851182389c0e389671c3e00340f1898a8117000471680871c56112c030807b007635f401c8e290116116c20e8ccf1c6a035c81c8f8f002e0e1438389570f5a0b7406581e303ce36d46ca818d02d1022e0438e29000238b471780df1c5638d40458db503c60b443dc87b71e8a1ebc5f99225070a137486f408b800238b471780df007635f462b82d1031a070c07d80df007e0f24030807b0f721edc3dd8f450f421bd439a874d04ba2fcc1f383290b0a05c4245869b0b4a07e42ab8eb0810f0004716840d1c52104471780df082a333c6c780558e1e1ef43ef4043a0561512000c03b1afa38c402a8dcd000234f40c9808d0822000469e80551b9a00ec6be8193011a02b4718400180aa37340438e2f01be010c23080008087022c02a8dcd1c6200ec6be80431c563af48c684dd082a36d41358cce8087022c7188c550142333c7ef8a2f06e2010c2b086ce808702846678a2f05563f7c0c58043010e38bc2228061011601546e680df007635f461c8db5188a01dc07d81c30a3a151c7aa81e91c4e3ce470f8611221e38dc71082ef0edd02860438e2f025a38a404580551b9a00ec6be8d8f0e0e1ccc05085511872262a050c0871c5e04b47148d8f0e1a1d342228061011601546e680df010600ec6be803901c2032c16e80a11b6a13f45eb854f1eaa00541ee864720de0262050c077038606342b9408b80aa37340438e2f01be000671981c90aaa022c0fc818b1fbe0002045c12d1c5238c43a5870b1b1e333c1df812d1c521d2c3858d8f199e3d1471980e71e45021e02a8dcd1c6210440564055825a38a4718803918aa02ac69e8055082238ac20e8061199e38d404380c505ba035471b9273070a0f3c22989032072028404540d588ae020c31c81ad1ca210e2045cccf1e8a3d1c06c8e211ffe237a043ce3100aa115c2088e2b025a38a4041803b1afa00e4158837f1f7e38cc3618db51b2a130c07d8143240901560968e291c62020c01c8e2f01a2333c02d80db1b1e1c1c39980d5010e38ac22f83d500aa032c1588e170382076c7198db51c4e111c76782ef05ce05cc71b4055810638c471780d1010e38ac22f883d028a36540968e29199e363c38580c51c5e333c06d805b0072022c71381d120a601543d389671c3d022e181808a810f38c404384451c6203540968e2901a2333c6c787070e561c2c06d805b00724814719856918720ac46da82dd00ee072c7a340d5807635f407c808681a3056c71840ab9c6203440ad80830155034603a8e31007635f40a28d9501f22b3c71981d301aa0dfc16e813b1c561b0c261871d019e034209dc4111c61035671881451b2a2b3c71981d3007635f407c805d00ea04b471480391c5e023406a818b0292111c715845f1c2e105416e8f330275052622292050986050e39887ab1ff504b6718803b1afa050c69e840d1c560434717808d01aa064c0c88dcd1b6a056c667812d0e0e05146ca8009159e) (q (ReplayFast.packedGroup 6 0x3be43cb924b07420e7411f830706e649c41b4907d05b613cc27890cd1b5d06960b5806711f505ae19481ad02d624441a888e7066606944b24333a0ae1d0477c914117aa045c4d58936865305ac194836906a2239c0d681a512ca415c6198741126e1f0c08f8f49129506961b481a512210ca603388b912221a1437b81ad06a222844559057023e1d043e18f491161075e429924b10ce08fc3e1848327fe3ba42be85a107c216f443741ad812221720d2c5191fd505ae0d089110d0a05ac99188fa82d70244199885d11e205ac82b41a186a22332093c51f109a1334405912301d215242ba8ea309f1024648883510cba344447a88a501223014475807700f6412c3ea8ef926fe2222048c09100ea01ec0d680791a8213e41ac81770652049c5a48544824f43240d6807b00ea02446a980791a8213e41ac92711a9a068448b8127034a34d20d6c329035a0a8498141ad86520244424817703ae06b498141d786ae075c9da85d483af1a147aa875120d61a8437141ad927a27e4760918503ad069603d80750daa355c22e8d510aaa23ea093c09100ea01ec27c80791a820d646a6817706520dc4039854b1aa63fac39089170342351469a839911b214ac46d4091834a0e1435086d101220dc41558685013e0294039807700f601e4073825d00ca4edc0d68db91b5e0b1c6dd86010726049c6e0438586e201dc03d8b4f122e23ec46688f509d614ac3ec884524ae22921bfc1e910d506960d290c886eb13644c6435b801a24a21aad04b0fb61d147bd43519dca244219dc07700f6412c74d891a8667145442e43298a3a432217fc21506520ccc17f8a5b103a0cec4fe87d3091a076410a80a106262ae219dc329042a2aea189d23b06263a6a199c215156e0ca61948c0503b10ca62f983290d6220743b982ff0666156c4f5433390b61232194c6b110363a9440e87c1035212340ec82ff065202841998b2914e22c145898b1f064e3ba437c8a76866706a435882ff10363a94194927f091a076405083710d62209c3cc881d06664b246db832514c2298c2878a6486671aec7b9848d042a08fc2d090eb0b560c1c19287010dba204424a848314c10ca650b8a0d13d64dd4504431382da10ac438430b97ba0d8a184c59b04a90bfe0ec8c050352286a108c20104210bee4df8ac303e62c9a14fc29f04b10bbe72b82d285cf0d2c59a80d714dd0a7e0148599053e0b4216fc31d12490b760158bdd19f10b4630b8fc90c350b362bf85ef0bd908061008bfa81cb077407242c58c0e249c5c842bd8d764b2a15ace891c7a0a0467b42b389263eaa158c2f9247a0b4a157c5ef19dd0ab613a925b05fe410214dc50b096a06a213bc2ff247a0ed2135c8c1077109a69988b2484cf3294216828304fa35d212ec3170c8619420dbc32727de0de48db8277036d094e3638fa30ef6368a0e7c687039e1d22128c57f0ab609242f79146849f284c04240e19c720382046c6990119044667e811081630dc4058423b8c42200a11cc0bb05f5089e790865a84432df440f4123824606a210cc67f047505e60af8178841f145415982b526f1081e16286511312195a101ca4b154507ee22e818083f30da414d41e786d20c5c35c41cf8d0e163c21e92750e750386070822e80b309241868cc900b105d631988f7119e1942033c5191e12019c0e790a51a5e05d20eac53b1ab9073e03381d51a5e19047d24067875a14e428c81cf00cd07561d685390a321bac0e7c6791f7907362a084631ebd072e1f78690838f0fbc80941c38c8232b42a1896283670b3c32841b185f23cc416941098d3e2142006c00d0212146435941a39446160c335419393f6002a0c8c11f0cd505365c785ba8213042400692c6821304240c8814d036614f439086510cae05d623f8cac829b04240ba80c703c607a429f8fcb029a3e248f08ff9058a0d820a6c1e9001a042429881b081ab03547ed41098322064c084814d13423f6c33185670cad05360c98175032204241bb866303660d0c32841098326068c0c88527021214fc561876b0c861b944748b1d13022cd40ba8b110d364e4c9d2800d0d0e122c59c8a15029a161c18686ff114e26fc0e18339023e213458141c38eee1dc43b38f030df60af42748325052630320dfcfa91f56194a084cfbb0326198c0c881750ca206cc46081e3068647840aa810883271dac0c98fbb032205d47d488c103c60d0c8f0815519e9064e0c8853f0326195c328864311d1068e0ba800b0346158c32b903108d204640ba815503220c8443d88c103c633d20d1c59f034506ce7dd8fab10c906463b580bd0172153c0d98021015e003c0c886e51d1e094a0d9c0bd01720ddc2a741b18ac61a1c36783691791068e0ba800a833f263c32741938a7a14fc43d400d8d0e00342b8856d0cae3e0c0c9907d1dfd064e00685710cae15b42b486870aed00360068687032615ac2b28d0d0cae409436782cf1451064e23c803b803e193a006c00d09b24312006c03b0c9e003401d821b043205c400f815b02ba1a1c83e900f1eba47845748a9a801b064c1038219041e47840ba85690aca06c40c7846900720034065830102322cd498493931bea476c31185271f520fe40cf8ea306a24eb40d1902f0b462cf20d8c03b0c9d068e7cd83ed20ed067e27a8cbe832700ec10382190c9e064665681191225) (ReplayFast.packedGroup 6 0x69691b82b0834311a47e9419ba26238120ccc367112a0d720b5c5d51811056e211815b083d029605291da824f18841259147249504361ac81b4820f0ce436287770fe2338206dcb1f00af015c5a88b1c81af34848d640c1974a0034343917f049e149460d8e8a80af015c06080db01ae073a06dc057018212f406b804b02aa225482440d7974a371c8a191a118b232bc0fd8d868183085458b40578182035c005800d00ad035e00586a9225a268412a834b046e012c06b824905fe30f437f40d79526035c5cd40c180ca002a04ec09d04fa0a24723409d9282397204dccd919f61734684407b86ce01ec762809b07720c8404e86ed195a0ba404d83b906423b1404e86ed0c9a32b403d86ed0c823f4433c818503d614240a39399085102762a0854310f5026e9b586a100f6085c10286a51d8a32b4376814f02ba42c410683b302b219bc27991db1db6095404d8b3507a60ab4133827b04ca37b203dcec50cf20edc1da80f100f6027418c85ff01821bb428486411c2d02a608f80a8813b1a9413b80010d42027461682550136099459a40c18a82251204ec07b0cf61cbc03d80670d4a09dc00083b5076e1a8404e820315522a341248c330181027603380f103da1a9410a8091150e2a944cf82351b6617c4086852714f21bb409c81cd05ee385a03dc3b5076e3b14270807a81232ebc1328a9c80f701ec29386ed1d8a19048a8407b8d4a1a8413b8001076e07b461686770d1601ec04882650139030653f80a9041a09ea054c0c1067102763508a6f076e07b43528277185a19dc34586a100f602440008265013a0fd46d9409d876e07b43528277185a19dc34586a100f60244000826514cd024635086a5166a08540488a9f10122a52048c6a50d422cd433b809114824dfc3bc87c5175e476c84685b90a162bec1f08aca812320241608a3680f709dc03d8b35145a0b04544407b8002024410a807b04ca2a148dd908d14e5024606b8a8c80f7035c5434079a736212c1b38cca80ef116c4f84075801a0dac0bf80850bf2163c0a6843d061501ce2178e4d16690016039881d000a3a7c0028073103a47dc458407380e601d41b48c33013a01d400283690fa623c447a83131a3623ea03ac8eb00e601ec03b87d320961cfc04e807511ea3dec050885c80e702a40488889047e1d8c039807500f20c3415d40a991fe1d8c03980750586222204ec00500e60e5c005407380e600144668215015225cc45d8693013a05aa039c09d000a01cc06d800d020e02740028fe31206049c7b489770059049e002807712ba259491d894a820f233400280a9020e1a4c10a809b03321a1c0939275098a072c49b89b31101066600288cd013a25cc0b5c4c50d55041e0548106824f01dc03d80750d0e371c93a8fe71aaa352c694810309ee0e8a083c09d000a01cc46380db93423f8c48140a9800a233404e809b1ed23f8c01689030a6624d4319859504aa0be46e985b8813b233404e8005042a23fa052c00d038e149204ec09d014a02a406d40e189e20dea06dc00501c200b408c807300ee01d46e38d871fce061c69440a9863a01cc0958387014f0e242ec40a5903a1a1c8bf850b000a046411f87d30ee601dc03d924b116e4b8c276409f801a149204ec09f0b1e073c343917f00ee01d403c809d1562271405282d109ee347a052cab1000a073c04e8119054e18445ce852d22e6241c05283590205029603b80751a4622bc695409f800a2da404f81550231027e002802d00f601e47294091823200160d080db0122221406d8091035a001444890570e823be4488924b17aa156c11f888d2172224a002c09101b6244404f80a9014a029c006889309b222147ed83271206156c12485ef04ca1a742bf87770ee21fc43ac87f90efa461c14685d3068a1b0400284c10f390246122830d035a024403b807500f20aec3b287691df21d0c82b816b03da3dec0838339117222ac08b916b024d05ae3b387951ee9041e193807500f20c341228c2481b7036c488933f0332041c0b583510336247c57d88d306761f4482b419b80ee01d47bd819b0e8222dc77c8bd4833701dc03d807506a9066608381a902d6024403b807b10d2218c35f904b0faa1f6477c81d7102d041e48881990a16041a0ccc9110d0a45dc03b807b03321d0439e8ef91e06066c0b5809110d2247c08f9141116d06660b5809100ee01d40cc88691ef6247a0ccc09100ee01ec0cc886310a6412c3ea8ef90ab60e120ccc07700f606640cdd04b09da122c48d41998faa3be40cc88ab0ab60d6a0ccc07700ea3dea06dc16b012201dc03d807501b62574440819906aa24da0ccc32901b62594048888102d62574288807700f601d44a5848b09da06643ed81ed0e8a066c08b812681b70ca447d81a501b60e643ed874506d201dc03a8f7b06650e6603b807b09de23c2199c9110d0a1b3c28f88ea81b70ca4048886d06661f5c40080db10ee417c1c2c00d10dd036e19987d901b50cce0b58091066621a206dc09110a60d4442c816b108a4b84150862301b50cce03b807b09de219a194c1ad06a205ac03b807b00ea0ca44ae88e703e60664245894a865301dc03d81a120ae1cf478184eb034b23d40b5c35100ee01d40d6832902d60da461988d31ef6047c7d3416b835a0694488816b06521a141a8807700f6415c0f987410e86))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1a07ec4850c110016124869501ca09941938379000a100c9a6824f0f1e18b43158101039d00161bc83270d2a15fc8868a55107e2104423824d0486169c3b988110f021fdc3cc85cf228203f45b5839d079613040e280048323145c0c84193865e06f20c4c189031d019605080648313035431a912d04ed042e0ec810a82931834016410b933e2d1454340d581aa065c0c980090cde431c350818f00ce1a9459a8189024a4e945a9810b25361dc45ea89dd0b6a05220cbc6a1031e1a9459a8189024a002403393a516a60f4c3c481938d4229bc0c7c0ad00150626006800882170024006800900ce1a84352810b166a2d4c53f80e516c5042e056800b01ab0e34004c0d5015a002434586af103a1dcc17f810b14f2492c11f8b430fa62bec0058677009618d430a842b1d362de45a640098352035417f80090d1626cc357881d0ee6042c58b8b7902f7012c578899e801302b40058009090a02b4005868b0d5e20743e087d309522c84242811f0cee18d430a842b09da139c74d8527150e3e2c7e883271681042e06a80ad001600260858008824b15fc2c38bc481ab035409281698c6a40840044125802200ba085c85b0021035606a86a1165d035606a86a10d4a2cd4072810b09062c0a085c6a1162103963ce86c104a103563508a6e80f70e2c6908ec5042e17241c5807b07163b1410b820d0436348425e80e50cf641247718f2b0312032c01287eb01aa0aa2072c38b1d8a0d9c9cd86e9032e039207bc6bf0c5102b605680a5005e02b206accad20c902b6056860481870e2c2ae91ad01ae2612060c19b062902ae21e873a81333b9406a8073005e0264006816b02062ac43a79029018a0d0c0cf40999dca0262051c6bb21a1026e16c809a813302640398bc9005e1b8c51484db1e26040c862867b0cee2ac45ce814d0b72055458490c51e52320409e835d0d9a02aa04cc073005e194406a865708ba00345d48099014602145b7834306f632441b286cd09b602ae8628efd173a19e46d640a380e6194432b845d005e035404c818f1fe641a48098549173a106477081031a76279c26d8efd02c6306c69b409989ca184455840738022009e71c80a2802301cc02083691ede003485f85451dae361c0088027066225b404b88c51996079c0614073815616e41f5814d0b760dec02083691ede0294039809903be0e3c459839481330304039c0ab00e616ec1b485b907d60534052804100462f746c3817b06c60b2c14c81251bfe03da039c0ab0b720fac0a685bb00820da405280730046361c5ee817b040e0d8a039c0ab0b720fac846814d06f601041b48f6f014a003408585d51136102482181e7072a02e41c78bdd013201ca089c18721f10306055908d0181042e2dc83eb211a05342dd83690d0e3a045ed81df1b0e2f7404c81130d4e1a0a055c0410cfe16340558f91040e19dc05581690d0e163433e867f1f220a645fe819323260da47538d87030e04140858041014a00340ff8099085e0d2c0ce827b1b05064e052800a82d319fc055919306d23a9c0bd8d868157010405285d50cfe163433b8687256a02aa039cc911d4e02cc0c98d1700e502ae2c6804106d219fc6488ea70cee0294328831f05e6064c789816880830da412e8041042219fc33b8ea7051a070c37583930155070e1b4800d038508ae03b81e310c90106108868720fa19fc33b8041232613cc37540418cee0da433f8ea704ee36c42c685910cfa01041c980390e42137c32b81870456343a13bc6510dd240f4373421184ba3dbc79e85b9042218ec6e9421184ba3dbc79e80a516a20ac2104c9b7041227020e1cccb0a8d06861b48e3f220a385c3ae418f9c72063a060c00d0d0e149483e40a785fa4a6435b40a5a286361c6e38c5923420044013845d1d5202b48d08c5908ba450c6e380a7063a0db417e80a513f60842052c2fd001a1a1c36780a50a4a459432540a786da450c02080c11166029a060c36d00820b7c29880ad228600346c3810318b2468424d82fd21e2068428440ada2860e2c05640a38b1e38ec56b409f86f20c9c3cc877b0e0642da04ed37f21c23dd204cc369013e3faa03cc3270e4500be0e1834904ee2e946e3838b1d8a00bc20b8f830196002406081851e3100be6e38ba504ee0fcc04c80091bea0b0c7f4807905ce36041c5802f005a2cd415a85c30b8e392466a864d013900be76282b51a06391c7428e911ab60274175802f019e21ec03681c101450b0614680cb195a194417a86e884ef16fc0048155175241240e1c2c3058101e603c85b90cee0bda03ccba908323e0c32b80ed0646002413b84190cae3e0c32780ed06460e2c7628ba9001a070c03c42f78d0e16fc2dc867d11dd0ba60af8efc833f067c32842e796c209c4161c4ab13410b065a880091a620ac215dc1ff226a1962158c00b05cd0ab632680f50dd21b9c0f482f50bc244dc2a340899a4a0222146c6412022408a13bc6770b76055482440c38bc22192004c00d0186284c00440c38b1e16e420b87fa801338e431a834f0696030c4d08275213620f4004858f0d520d2c0fb8d930ec1099e12a804a849f06dc20184bf0f3900160028fee81bf001406f4237800a3cda11ac00517ed07ee002882a83af001438f41cf800a48320e6c0050e49072e00286f2836b001439341ad800a3d1a095c3730255) (ReplayFast.packedGroup 6 0x3b4c532405581322a4a021c24719bd00e60ec8abd00720624005804b04ce216c31a80671a360b3c164826d0b2d00e60218039009608fc2e090d91b6d010e0ec80391662084c0058039080a005c0ec89d91786052431a827703ee1fec215867701ea115c0fa8b830f4e0e4c37685430a7e2e6c5d781f3223100e602f83070ca2002c0ec83790072010c02a935500be0c1c3198fcb175d017e36e8055a0f21e4a021c1d913b2267477689d4807f1e343ee81b5039a017c19f403980721dac31183790d263d948da40398be2076434986ab103a209c3b9879900724d540bd40398d261aac413879910361df441187f906f2203431591f112be27548b6839b03de08d4396826514a60cfc334832d240a174a00cc2f91abd000e05a803900aa000c0af86270146010c2098018800700e4001803f0146000c34386cb0d0a0304624801907a60be416940c18072104c021401998be3264338866f0d0a32342f380188147015401c81590146030408b803900e201540a3815f00061b2c34281651baa09aa060c055018200e2051c0550072028c060c15f052e00e2051c0550072057c05186c90d96045c0dc80430072104c20c90e5184232346188c971912130c7b384510285028e02a80390146010c20e8c1700aa028c34481890c4600e400186870d961a140ec81470c1605949358adc8147054c01c40558072000c63d803f883a195a01cc0390cea1b2c1af803f008611e46b1847d08b600e400186c90d0e19c433786cb0d0a1a2433981e9181207f44998547044e0624283931300520d2c800813a807300fc01c84fd08c2078c0018c39037e11e488e8f54807300e403f803f0006195c328847d05fa01da01cc6cb0cea0154338866f0146179c01f861b016a00e41ae40a98b8e038a051c0030ca2010c23c847d007e116c36486750602028c0548081046609d403b8633175502a6364803f0086116c23c847d014619d4365835c80ab000c02a893f0cad0156001865100aa31c414382811876378462940558006015432840a38dca0c0c1bf4055851209f41418c611bc2313201fc0a300aa010c00180a9007e31bc1448c9a807f105c208814b02ae030414486c90d96323c6458c23007e0dba060c00318d231ac60e8c0f007f1144261803e816b000c32840a99932000c636828900a9028e02a800318ce0a24641405597ce2fa402a8bd303a6010c208841717ca2f8c26184511ff61ea476c8b8512722f4202acbdf02962f9a021c0030cad00d6872911302c500662e38b348007375400183210379000e00c80350d0e19c4337868500aa010c001825507a6310c46785e70151010e00c804280ab00640218055003200d434386710cde19d4342800304aa0f4c62180a3018e02a42f38ef1022102a63428b351a6226a2051c01900aa1b24877868500061a1c25281a701460c64337887b0582424c054864f176618f42f78b3480ab006401a86851faa010c0018bbb201e3eb498d894f1669010e001819a8033010c01a801909ae331200cc68903123dcc34382ff0d5e20743b98019153a4dfc0018a3e803301541f0868903123dcc34382ff0d5e20743b981a90ce219bc33a8673003204042358eef0a4e073c8418457016a2a1c4d9937f139628ac22780c1037902d634481891ee61abc40e87c1035202d486d41018d12062436486710d96108c20f815b02be320c6158c79005a15546c98c7f040e302443583b71fa902d634481891ee61a1c17f81a90d9219cc2358eef0a4e073c297850302fe182a00cc6890d0e0bfc0d481891ee6006202ac68903123dcc34382ff0d5e20743e081a90202015400ccb4316ca02d4297801880ab1a2434382ff03123dcc357881d0f8206a433a867300aa48542568b71023e30444e540b58d12062434382ff16862d9457b8f4280871a1c3448189006a02d405980b701da03d46b490bf084606a41f08f7305fe1abc40e87c1008604040908b4316ca3d0c2f8862326362d7a090c68700aa12b408b811f19ce272a080c68903521a1c57d8ee916f5010e07a80f1016e02cc343890524da0c6c0e18dab189900d60de86c921de00d436486870cde1a1433981210006077c43d825507a6081461488cf0b9630dc080883d04061fec62380430aaa312a090c6870006181201ac6c90d961a243398197031200b46418c9902ba135c20a8411081a055c0a58c3517d63254645836f184600d46c781c50e1a1d3448283971eae04840c6926d184e11943d98042832f1b24343866f0cea1b2c342819700060c8487784a50336069c051821101520b041c58ccb0dd502a6343800304aa1a141e98bcf0d1202a41068b87168e1f2451842118d0a2c9a106c6750d9614bc625876d10a902a6342868917222db40548bbe81471a240d486870d0a27744eb89cd0b6a028c4d089e8834f000c36490ef0109065e0cb80ed01ea1a1c34280030c9e09541e9819b034e30dc1408bd8832f065c7ea86750d96032c3d382f506b9065e7ea80c9032d081e3388dce83bf031c05b8882839f1a1c342842f05fe01220e1c68722620c5412a413b8d0e1a1412a813a837b000c7ea868506961a1c3448255187a0f4c451891503121b8c0a8837918e50676078821e83371a1c3428436832f20a44a641018d0e000c12a86850c9a181459a83d3186e31342e28c4e81fb14ac07e409f813e)) (q (ReplayFast.packedGroup 6 0x2812085c00b14ad040e005889c81eb002c55140f180162bd2071c00b1679036e0058b908163002c5df40ad80162aca055c00b16d9022600589e880eb002c51840638016273202bc00b138d012e005875e8073002c59c402d82fa00f200fc4930079002e016836b00160f640c4400b8016007c01689f91c72017a00fc039003e1aa4025860504aa0d2c02b827512f1015e01c804b0c0a1aa4005802d0696095400f80570d0219ec0a1897880af0dac1ae86d906c61754181817f0b2d012e01c8605001600b4011803917921b8c02582a5177625ec03188cf0d5201d41a587851331012e01c8bc90dc62eec00588cf005a0dac09d801f00ea1aa41ae836104aa0d2c33f817f0002185c30d82270a9602443268bf501e221d201cc02d06d6007c00580750d520a840d2815700720c5c18e831f0db20d2c050867f000200f483782270122188c0bb80f506c20dcc56e8b8880730a8487580b101420a7a016c02d00e6012c0058057015a00e400f807514be267c5528a9d1fc6209441387e50f320e0a025c057031200b400580670a3e132c025812f053d015e005802d00ae450c055405780ea00e40168a8702162aac02b8a7910363a941b480db1a362a7202bc01f00ea3f8c552402d84ce00b4354834b0016163c02585b9038e2e7449d8057044900b60058e391b8e077c55889fb0205007e005899d0016022400f804b1ade25da00fc02d003e0952044c02d003e09540c4800b009624d4319897705f2172c80f8679182100b609b800a803f002c2ca91e1126a053409b8f848017002c00f80a5003e00b408c8089226a1ab2044c01f005a0fbc8c0800b06ce007c016811907de16e45d48219019900b600f800b014a038c042800b06ce007c01681331b8e04647dc8525109e05540b781991a6e0e1c4fd83892126110432b83a70756352c6c29101011239ca066cb9d0cee164c06682bf0d9a1bc2071c00d003f007c0718266803f063c0ca812b016a0da4016800b08f2007c8328d610a6104ae03a8b210016450c071804b0256188c832847508fa3e4c4fd81e7084104ae071804b047e01d40168f69103a1dcc7a1924b150d038e0718521016a0522071c18f00ea0214071800b02660c7428e803d1662002c016812b2551065603a8b3081c72c8403ac0e300e90636280803c831704e401e4087807a3acc519407583b20c2403a808705fd01d61b5810080bf01d402f410d821a0b5a0bdc48b1f020d1c41f816d0fa607c4438416982d20ae49bc4175871633d20b4c6c5056e4aec3a087431df21e5c19c820f0741007e2b2811b0ada007c832416783961e92001c00305dd0596001849c82c7000c1eb415d80063bca0adc00310e5055e00190c68297000c1a9414980061d220a1c00306f904ee0018a188267000c8bf412180063c9208dc0031d71040600186ce81eb47dc780831281c7000c0ec90c705fd036e00586db1e860dcc26440c1899a22b440540198bba006202bc0030b1e05348348ab1173a0ebc099843302d2040c02b889b21e9015e2c7885f202638e46b98657203a105c20c8166807b038c0608ee501ea015c52e80db0d76030401e84db1e263f6c33c8adb22c20ea43ce40f580ae03047728ad880bb0a847c886d90baa0c0c2cb4057818203d402b8b1f0d76299408d805d013e188430e888f147205d4080405d94ca03d402b8b1f007a062c124811114aa4d349f7840301ba154c0e4845505c6017411b411b8242142c08d412181ea015c58f8a65013e048435d88f30009048607a80c110f205d458c409f8d76027a08dc0c1219200f2088c32706f21dd207acb1701c70264060c03d01822c7c58e8c050311030600180c101c600f458e800b01ea0aac02f8ad915260de437f811a81eb000c0718b1d018200f407a90c702422b645498b9306f20442090c0f5163a030400589f90079046e5c9811193fe2dc207ac0e3163a0304005803d00be28d2071c003163a00f437f82fe81832c7410a80c1162e2c7408c803d014a3ca42c7843d05a1030658b80a5227e00f2055c003000e3b6a051c9f90021017e2c780aa80ab0de43b887731d4a1e4478a9256807b036c01e800d00be03d45cf805509b23f6c5cd869d04ca0c9c4e780a30182038c1bc80eb0a3e1e3c0ca853481eb030402f80f502222cd41288a98822303d4124805f1532256406081112076268458f411180be229a07ac0a3018200f426c80571fb62c7c35d80f5152a27448a2809e81eb015c58f86bb018209442f789e31999030607a80c1135d04060028a36818303d404c805f007a28ec31080c081eb017c58e8003007a028c83e851f0d82136404c80db1fb6038c53288f3000a2c62071c9cf15262d345cd811f04ca03aa060c00d173d02d6001907c807b00f405a8099162d02d601e8057163e1aec05180c10eee1dc43bd87730fe23a943be879101c61b1c08d81a9064e495c775849f09a6082413280b51fb62e52071c0c10ee61e443b8877d1d4a015c58f86bb01461874532832706f21a6492b92e116d63bac1ce839b107611540e982ed01ba00fc00286308183156c53240b580ae2c7c35d83a526aa4c342698fdb19c22a5201ec03d0147028c55c403d962a2c7405a80c102d22c7c84388250fca00f44da81f321522c1a060c0a3001502d6051803903b22a4a051c05f1dca2c7202fc04b047e) (ReplayFast.packedGroup 6 0xc8c5e480ed00423434025c029004a01340b1813f084612c45a89306802300440268d308023013402380690726014442d83690022012c2c5815b180a05dc192867b06c21ba4149862300f72d4401c8077807a1afc10b800b024a088410892872295012e028836900d20e4c063804700ee012c32682ad0dda19ec665404b816a0da4023839310b6142c00880b3009a19448928623052601ec938804a80f7188c02686df099e012e10b8039024a012c4b44077808e01a41c98051016a035437585430a49014602880d100f60202028c02f009a01a40688651072601ec07086cd008e07dc0428f09039601f436f80b30172031403b81dd042e00e40058215050a418404a82571fea04f402893050f96055203ec0470dd6002415d807c81c307dc06280e120c20a12068c0690726193437680b904ee19ec05980c501a101ee03483930166031405c807b0c9a09dc376867b01a301dc1b28ee301a101ee03d86a1083a3bf2070c393018a3bec0f1924480f701a402381f70726031407086cd1df6078c03d924481c3104c20e8419072602cc06280b91e1210ec03d80d70dd601dc1b2806f1131035e33c84b5001101ee06b80c520c2261a034c04700d202ec06486430b120e44782867700121bb442f85470072146c03d80b5211a038432183910dda3c1402382f1028a095410a834b187220b2070c589008e00243218391060a0a8c4ba406980d2424a03dc38b00f646b43f5887a8103026403ec255050901a6023807f010201f40578017225a05d4050808500d2087c65e8039020606e40da81bf037a1af430f83270a2a3c2c0f9891d1a710286896804106d24532034c08100fe05d44c780688127005c10b80390016040c0df8587024d01a6896800f0042011c142823f04b6026415d8039020606fc0d486bd0c3e4a32032c0e108750176090811c809b1a9478981c31341011e033803d06ee063c2458047032a0034005838d0072160435f8667032d011e1bb800d00160e3401c858100ce00f435f815702aa063c8bc81990212065a013c0d50dd500161b9800701ce001401380390d7a0044005861d016a3454285810c804f039c002885b000e226c0b58027180a3f9c2fb402781ce001442d80070baa03cc1b481e7127a1b6433f83570c3604e40398230800b03cc0738007004e011c49a822f042e002c42d804d0d8206240b780e3000a065a026c027008e08bc00580e706e6001c026824901250136073800701e6009c1b482d3060e06a41b98172808f011c003836901e6009c169831701ce013436c816b0d020d5c1bd8508809b011c01c80110016160435e804b000e0da4079802705a60c5c07383730db208440d48325035e02b41129216808f0da4079802705a60c7c14a80e702e1009e07980e700ca0dcc00380270726002442d80390022012c35e81bb06d2001c0e98839027e059412c834b00a2011c0b0402781e6039c1b98069004e001c11f8093126a085c1b4800b0afe05f407181990d2a0134050803d01fa0c9402e404d8312086c026815481271aec332820f01e21dd405080fa80d3001c1b980e70022076402581bb01e60da441c806906ae046a034c00706e6039c00881d9009606ec07980651dba06c4049806883a70cc413141bb835204320d8c011065e09620d7c03d040e07bc1128608823700f4008804b03b2039c0d480f306d20d8c0b6820703de18a2079c06501e60b1c1ac811b054200441b481bb000e0dcc01c850b00960c1c35e817282e30e4c00482c082370a84008804b00721af40738373000e071408640f3854200e4008800b0c3a039c00380f3038a00e435e8373021b062410d8f2c81e70a84008829d06d2019407980070362261a079c2cb04b2014408640e781ce03cc0d5836911664cdc1de865681e7039c006800b000e0e4c23d8293054200e43288623229620044218189032e4b8407140e780ca039c0f492c681cf039c1b481ab1166001c1ca40e7801a0da41c981af229a1c82032c373000e076c07983690dc602d4032811b1a3605c42b280d50dcd019605a850b06d20c1c0f68007033a028c073806503a6012c7ee8188835f446c68d80d482e73adc0c440f38cae076c0038fcb01e6087c1b891491a761942061c2d518fa3f7a052c11f02a9001e061803906da04048a180a5000d030e8d0831d0bea05cc32b836d22860c7423a847d232214c40d7868d0532030c27241af86da040410081af130a29d20b9cdc7234218fc8a18c5908ea032c18e820502e508ce1cb80390022002c30e8c0502630714071821b02fa04c40c7416983e605a2005c00b165d04960058124844f002c13d422580160b1210dc00b05f5068e00581a28433002c2c140fb801603ea10bc00b1669085600583d28427002c453421180162d4a107c00b0e210836005860e8413002c1374207801610ba101c00b094907f6005902e83eb002c80241f1801611ba0f7c00b048107660058bcc83a7002c9d241cf80164e4a0e6c00b2685072e00589d2838b002c9ae41c38016244a0dfc00b118506f6005887c8373002c4b041b58016238a0d3c00b168d066e0058a8c8333002c5814197801629ba0cac00b1429063e0058b108313002c561417d80162c9a0b7c00b1219055600589be829b002c4eb41438016264209dc00b14fd04be0058a228257002c52241198016))) (q (q (ReplayFast.packedGroup 6 0xcf2033c06700ee0202053c08d0d7a122c5628196806300040ab80308147201c0cb40318146002c05380390b0200c4032806906d60834002835f1a2a1a040d480810856428a053c03100d20dac054403186d600c405380a9854200141b040a7811a038c051800b041a001c0c4809f032d00c60b680e30146002c0be852b0062083460289ef033100c62958005026e0ec476082170856188c01892db09d500f603480650079025608f8088802f0dd400b8199023e05741ba815480ab08746ac4017822e00046938c41224601541594013802e043c009403580ba063200cc9ed126a484400c8612802f0f840098035082e0fc41f4840b08fa11e4005841900023014048801703ea025435d80e2812b00bc1294017800e005a048c2490015005e00b834b012200ac12c88ed1e7a38fc1114091869625f400080250122025493793b8812b005c16e8365128e095477888ec812300944f380ff12d500d68b28013806a085c1f78012806b11e40538417006a024404a809d0a5e06dc4c685ef157d02762f78b22812b00d400085ef166d024601a85ef161900d620b84cf0d1619ec4c68475083212bc04c80a708f211ac6f9803501222adc5868b7b13960de41328327111500d6074800115d62f0c5da89df04ca0c9c0f9809d0f1e293c1b980b503ce464c2598034812300040548adf012206dc0759055022e0252054d35700220de414740a794d602642f78a688143007c04ac05d096d024e0e680b10a52036a046c50d02f9021e26e854e807b141401e40818a0e00f203ec433007901ee0c2803c80ef10d401e406f89ee00f2035c187007901a60bf803c80cf126401e40658a3a00f202ec51b0079016628c803c80ab147c0604051817a077a026c69d1e0d012e28980de8093144c24840478fd21e647ba40438d7600de00080e2805f065c193802f042607f40e2850b099a45ac08b8335026601540c4402f838a084c03380e2804f050c0f981188013010c20c8027161a107477e8ec30cf2054c25c847903520022013c41d008200dc0178ab708323bf433c8623004e02640008479053628240238b890eb62a3a023c6bb011a0b34543403781de3b0c0a3804300821ff40008037008e11e40248ed71182215a024c04b0b8e060c74a40478086104c02087fd0c9a012201bc04308261ff476181531dfa11e41b981470c9a009c0008a2f009200dc2e38047009739142618d96806f0fec1fe80611cba36947238d8d1ab60b840e8826101f200dc06981d680933a2472c827f1c79011e33d867908ba40a42a288550686078c36685fa8083010c020841d004e3bf433c841908f20a6c23a80ef1d86054c0178043082601bc0a380470132095433d80011d4e21546858e4d009a01242f7804a809b19dc82c804d019608f442f802b06f60f7a025c04b009b03140cf404b8cee0004065885f06f60f7c2bf8e4d047a00ac08992550bda021a023c0991dfa19dc33c80010d9a1944698819f1792364c8148e4d06f6140492a8087059a0122021cfdb02be456a020c479161a002428581a909a605e47614009805e009c04c846b00d6000420e80090082400c59b86bb0d8e1dec2ac8a4124d22a7a020c25500020104023852f0086228c70d40438d76010c4fa824927dd010e02193470ead011e528805915dd0106520805915c1002604c800115ca2a945e18379001100be20e898c804f0084188815f1319008620e8ec301de3f6c77e867b02a6106433c83691d4e104c05a800108f211d40378855004e00840178c910ca21b8c0f0893105b900be33b867b000208e40fc40219dfa19dc7ed84130832026410e83df06f60084837402786d219ec753835d20ce060414e806507be00aa010c0010c9a029c06140118312026455e4009954a292403c8ae48003004400080b50142193c32b86410e420e4c004851b0a86009a004c0110c9e002402e84d100220004050864f0c82195c3908393063e188c7c187fb00820da402680d500a20084192822b06c20a4c03d400980020284008864f0c82195c3908393063e188c7c187fb00820da462c804d00120354028802100960c9411586b506c200e41498076801300040088369009a069462c87fb267e0ac2000c02f0002011c2688008805f00040238009002200bc35087fb010a071401c86bd0576080c02684271b02097c1b9838b0219017602686411b0100be02680110ff60004350804700120aec04980111f06193c32b864112f600bc1b38bc8805f00043708623005e00443fd804700120aec3508203001600e433d804d06ba0a4c8a587ff0fde107c1f08215041100be0238001001219ec33c80110ff60214026840f01ae3e6c25c86cd0eaa193c014892e802717bc00540018b120044146865700d228a45e4897b009a0004340805d00d200bc5a8801280d3004432b85890ff60e2c78c939b06423b14115401384aa0d2c4764001809a058c00887fb002644e4824802f04aa013408e8b51042a0d2c7018e0d01520002028c021199632b2010c6e70dd60e4c656401380421624008804d04e600bc009939b20461bac1c9865712f60144789834a80a30954476404b85d20d2a009c02f0b12008402380110ff60214009839307161b9432a819d177625ec0254013808e00443fd80850dd20144014801306ba052c5ed40518022195c017858906ce) (ReplayFast.packedGroup 6 0xa03ed0eb1d8241bc15080710cfe16a2034c32706f21a541a082910efd00760348009003a12da00ac141002901de0a9801480eb057c00a4069829e0052032c04b00462bea00ac02d0029017e032806880b30da402f805880db002425b404180da1c2c0d6402584e209cc014911e801b00340124011801a0042002c041000901ce006819e80e30034371406f801a1752034d0c90009019e2af800480c700345dd40579376001202acf130009014e74b800480a320bc002404b89aa0012023cefd000901160068ae68087003455a403d801a237201cc00d158100de0068abe806b00345004031801a27f2017cacd000900b626d8004804f003455b400b818e02dc064845b0015008e2698004803b48240024013821e0012006cee50009002e6bb801e8013001474b8efd0cf619e476185230d9a2634009800b001205647c18657003a2fe436c400b800a3bf433c8013001a1b3404c914d00163b0c28f867b0a46008c074847508fa32dc01381e50039009e0028e97131a0682009c0050132095402e8523131a147c74b8053004a008c01384250026386a013c005131a0094011847d08ea3bf435186770cf601743668661105e00a40138651220643d41ae4027800a026412a8d310c9a0a12011c0051dfa1a8c0114025800a00240388f832391008e327842708ce3602010cfdb00090076006800b003a03a47098656803b0014366800b001a3f6c2bd829500ba147c00084b30a1626341f4801d08ea01442ea864f125e008414e802a8043001421381471dfa19ec00084ff01321afc08a816d004237941348ccd16410086002800109fe02647ed80211b3e377c04e8b7a8043001404c8fdb000226343c285ef161a00c487d848b01ed007636682db001615ec14a800d09661c8414e830e801b12d4869829b09724664005800d000a001c63b811700ba1b344c6800100423f6c27f8cb7060e24843268efd08b219dc014821d084a198430a801d006209e200ec0050d7e263400e803d04d24a0c54e401d8bde177a00acec30009003600284b91d86054c214400b800a00547ed83f10972011422c40078132001604380070312002c006800101c606540028007031e05f410d8155008e4422002c0050059006603f8068800b00640058005038e073a00cc18f00160034011817d0cbe055200bc4d10969002e00e8087032a00dc003802f000a002c0f68e930435002e0fa86bb000e1b1c3cc8f750311001e0008005000e002c0128023005e0d9c00c81d9002d00664f68019004e0402012c005000e002c8b281f48017001c0058005007244d401a86ad004a204a01cc00503fe002a01ac00b000a0fbc01a402586ce04cc012805c806b00145d485bf0b72404c89a81290199007e00f80348017002c10b85ef0072001c0fa4039800a001c10a8217001615fc5138067005e3b52013c66100b9006e0628f1a802f06549658196800b008c0418017035200140038001011a009c01c801b010a04ea01cc09500a9006e7a487c700361dec35d86652716042a013c017000a001c00080b1025603d435d8017035202349654017833200340488017004e00e200bc08d001a002c002801706721ddc3f88ce1133a085a013c001001a0244002801706721dc4005858101c6063c0138327032d009e35d84830d2e1bea002c023000a062401380010352023402181910112232c031404381562bec02b8073034d00160cc800d0016009c000808d0086007435d802f004e00040468253049600140d140438322007404440278312008c1f08001011a00bc03b81990086024c013804b00de09148fc406f8d76199404a83370111012e0178001011a01f435d87e7107e012a013c0010216086401391cf00e9012e017806f00c602249ba804a808701dc0068215005e020c046804323f1025635d80da8127000405886bb029a04ac04687c920b64ce4005408f84ca16b2046c023010e07d4006817d0332020c0c791d3032d021e003807780020012039cd65027501be08f816880ab4a0c0cd4031961a14dc88b400580aa0164039800b000a00e430e80310261016602c80b480ab01cc0058005007218740ec8031005e01bc02a85810c3a1b1c3df80870ef6499c051406f80e6002c00280390b0218741b48d1b014e08cc55b4055805e089c0f8809f00f90016002807300620da415083b11d820d8431b806f00ee015403d40779d8218dc74786390e4201dc835406f8c6e0a841b482d3127a0c7c080806f012e00546ac407785423e44198836906c20ec4059808f113e01dc5ee4087a50602b2042c12f057a02aa041c0a5033101f604a80aa80cf1afc02e8132804b00941978ee7045a1b4c44f4053914636ac0a88915025a3a6201ec01113724a94534402380620004011803d003b06ac029800b00ce00c40428001180a089401681ef0126065c35f8621064e007421589ed22be085a029c053035101a6041808080a700c4042808d0246014a033c0310329017e665808680a70dac034801f00a6148c1b5806900ce064c7ac8f9e807b017c0a4402d80d200b2011c8fd004500b60008065005a020c05780b9017602f4011803d02ba21aa016c1ab00ca00040188085015200b403e803d010211a444b40a986d60e041b183610cfe378a016c06500620214033836b0326082c6498be117ba00ac1b1802d217e)) (q (ReplayFast.packedGroup 5 0x5ec53140158026000412482af002e17bc12485e90afe1b04631833907c60f943b887790f8a005486d8a8e802b1a5400c90db0029006619584890df5005e1248106802b20fc3fa80030dae173c2e8845100c209840b383fe802715fc2f78249002e039424184870912099412485ef0d3a0c9c2bf83e509464b9c74685e90ee2016c3ab877f0fea0a2c026866d068a07ec32487ed01b21cb40e8822908a61672005c00304ca0de497085ad108219a440740098026002400e8e92801300c4004802300ee01b2004c0310046002425a83e90016109c497864e801700740118009006212dc0238015096a002c09a805309fe19dc00c847d003e07ac00d861b069a040200dc0190046002423e801f018a02d4029801a803f008c00480b5008e19ec0298067004e095469882848033008c004803112fe12d41f484b7020a01fc0158047001604d40298677016a301444f80c50032006e1a1807280330a9c30d400b8062017400c800b0316007c035807b107a008c21283f107d2109c98980bf1245002e00d800b004616ca00dc03100ba006401483690066020441e800100363024011842512fe0fa49cc813d0c2201ca019c07b00021532014c00110aa19ec01440318cf200a60118046804f01c403187a706c90076011801c804b09240128a54801f00bc00780031655003e0018037001e00961bc8003064e156c12481b70ee204449a684550efa072417180dd1dd600fc13f8f4d0c61003e0018005805e29aa001c007000618942e08623000a17142e1802d004a003c2f78aa6804b17046988e3c801f20f44c18054800b001c00186250c5618b42e08623005a003c002821d0dde0142002c025005a193c0028f34801f00b4311800f0012009c70d800704aa06cc0804027805a002400380b51229003e02a8677005a188c00385c1005200c401389150c9e0014212809b0066003c1fb83d10c2a0924553400f80b6193c23a8651001e013c39081d50382033c0204031805a001c10e892d006100a6016827100520b94018c45900ea001420f40279be2173470a40178b62492a001c265000601a400b80030afe0c9c3128623006a009c1b980391d8200c2013c6950d760d043bf87830e0620443fc88470ba6009c36d84c10916120c03280431b4a005405040358bde000a00bc003064e1aec934862104961ddc3b88ef90fe21df41cf823b21ba12041f085c51dd61efc28584a1002e010a001c6250c46000c1558035000e011432880731b2619dc02a403580060de403c4003864e1894311800306f2294c3c087931ff9000e00386d1007a011401a8ec120de0da4150807d00de19f433f867703ca) (q (ReplayFast.packedGroup 3 0x2c00380250009001e0078007005a000c0108aa4801f002c0178003161a14bc0db4009805e004c00580070032003c0018b0d002a14bc00881b70011005600380148023144c00840198006005a009c04b0025005e0008b36802b2ebc0128a9e8027008423c85b30075004634b852f0092178c7c083e108d6210421187cd080d00260048a7a8017000c01780368007000c00580108007001c00580150006004c5344015801600045984013864e0de4047400b8012004c02180150bde002c5304015802600240008b048027005408f8013132e00040098a710012000c12485ef002606ac0d48a6701164c144d38a6d00be) (ReplayFast.packedGroup 1 0x1600bc0018009000a015c33d8001009611e401d876b08d201640064005800a000400a8b36800b00bc00180170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30808 : (runProg 6 (evenMask 217) (s30808,get4 s30808 0) p30808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h100 h102 h107 h116 h118 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,Z5241,Z787,Z787⟩,⟨(R Z1788 u36 36),Z6078,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2735,(R Z7522 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4119,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z980 20),(R Z5472 u91 91),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2083,(R Z6559 u28 28),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z7787 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4532 u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1174 71),(R (R Z5713 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u125 125),(R Z6878 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3333⟩,⟨⟨(R u93 Z637 93),Z4716,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1577 u29 29),(R Z5800 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2512 57),Z7104,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z5273,Z811,Z811⟩,⟨(R u100 Z1866 100),(R Z6218 u44 44),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2790 62),(R Z7578 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4319 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1058 93),(R Z5490 u91 91),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2141,Z6734,Z2141,Z2141⟩,(R u121 Z3045 121)⟩,⟨⟨(R u26 Z460 26),Z4560,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u120 Z1228 120),(R (R Z5732 u38 38) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 Z2390 126),(R Z6922 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3385⟩,⟨⟨Z682,(R Z4962 u91 91),Z682,Z682⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5827,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2567,Z7275,Z2567,Z2567⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z869 26),Z5293,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1977,Z6370,Z1977,Z1977⟩,⟨(R u120 Z2859 120),Z7620,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4362 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1101 u30 30),(R (R Z5604 u38 38) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2204,(R Z6796 u28 28),Z2204,Z2204⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z575 76),(R Z4602 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1363 u28 28),(R Z5754 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2441,Z6976,Z2441,Z2441⟩,Z3454⟩,⟨⟨Z705,(R (R Z5011 u38 38) u102 102),Z705,Z705⟩,⟨(R u1 Z1663 1),Z5855,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7364,Z2613,Z2613⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4082,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z921 20),(R (R (R Z5454 u38 38) u91 91) u102 102),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2018 71),(R Z6442 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),(R Z7738 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4462,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1137 7),Z5633,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2304,Z6833,Z2304,Z2304⟩,Z3255⟩,⟨⟨(R u76 Z593 76),Z4668,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5775,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2481,Z7056,Z2481,Z2481⟩,Z3524⟩,⟨⟨(R u71 Z745 71),Z5049,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨(R Z2660 u116 116),(R Z7470 u44 44),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z794,(R (R (R Z5259 u38 38) u102 102) u107 107),Z794,Z794⟩,⟨(R Z1817 u107 107),Z6098,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2744,(R (R Z7527 u28 28) u44 44),Z2744,Z2744⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4211 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u20 Z989 20),(R (R Z5476 u91 91) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u57 Z2093 57),(R Z6614 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7828 u44 44) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4539 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1183 20),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2347 u125 125),(R Z6883 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3352⟩,⟨⟨Z647,(R (R Z4926 u38 38) u102 102),Z647,Z647⟩,⟨(R u93 Z1582 93),(R Z5806 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2524 57),(R Z7165 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z833,(R Z5278 u107 107),Z833,Z833⟩,⟨(R (R u100 Z1870 100) u116 116),Z6294,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2840,(R Z7589 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z310 7),(R Z4330 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1072,(R Z5497 u91 91),Z1072,Z1072⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6746 u116 116),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3071⟩,⟨⟨Z473,Z4567,Z473,Z473⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5737 u38 38) u102 102),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2402,(R Z6930 u116 116),Z2402,Z2402⟩,Z3417⟩,⟨⟨Z690,Z4986,Z690,Z690⟩,⟨Z1638,Z5833,Z1638,Z1638⟩,⟨Z2576,Z7295,Z2576,Z2576⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 (R u20 Z879 20) 26),Z5298,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1987 7),(R Z6386 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2866,(R Z7629 u44 44),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4425 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1107,Z5609,Z1107,Z1107⟩,⟨(R Z2213 u44 44),Z6803,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z581 76),(R Z4618 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u76 Z1439 76),(R Z5760 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2450 u107 107),(R (R Z6997 u28 28) u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3470⟩,⟨⟨(R u7 Z714 7),(R Z5021 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5862,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,(R Z7401 u28 28),Z2625,Z2625⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R (R (R Z5458 u38 38) u91 91) u102 102),Z935,Z935⟩,⟨(R u71 Z2023 71),Z6502,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4514 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1145 7),Z5641,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2318,(R Z6839 u28 28),Z2318,Z2318⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u76 Z597 76),Z4680,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5784,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2487,Z7069,Z2487,Z2487⟩,Z3533⟩,⟨⟨(R u71 Z751 71),Z5056,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1740 100),Z6018,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2664 u116 116),(R Z7491 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z798,(R (R Z5263 u38 38) u102 102),Z798,Z798⟩,⟨(R u100 Z1849 100),(R Z6130 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2761,Z7532,Z2761,Z2761⟩⟩,⟨⟨Z287,Z4227,Z287,Z287⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5481 u91 91),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2105,Z6650,Z2105,Z2105⟩,⟨(R u57 Z3021 57),(R (R Z7838 u44 44) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4547 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1199 20),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u62 Z2358 62),Z6890,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3372⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R u93 Z1594 93),(R Z5816 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2541 121),Z7199,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z5283 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u38 38),(R Z6334 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2848 u56 56),(R (R Z7593 u28 28) u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4335 u91 91) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5505 u91 91),Z1082,Z1082⟩,⟨Z2177,Z6761,Z2177,Z2177⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z484,Z4576,Z484,Z484⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5742 u38 38) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2408,(R Z6936 u28 28),Z2408,Z2408⟩,Z3430⟩,⟨⟨Z695,(R (R Z5002 u38 38) u102 102),Z695,Z695⟩,⟨Z1646,Z5839,Z1646,Z1646⟩,⟨(R Z2584 u58 58),(R Z7303 u44 44),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4062 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z5306,Z909,Z909⟩,⟨(R u7 Z1995 7),Z6402,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7649 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4430,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,Z5616,Z1114,Z1114⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6811,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3211⟩,⟨⟨(R u76 Z585 76),Z4630,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1479 93),Z5764,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2454,Z7022,Z2454,Z2454⟩,Z3477⟩,⟨⟨(R u7 Z722 7),Z5031,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5958,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7418,Z2635,Z2635⟩,Z3733⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4100,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5463 u38 38) u91 91) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z6526 u116 116),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2951 121),(R (R Z7759 u28 28) u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z5648,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2323,Z6851,Z2323,Z2323⟩,Z3318⟩,⟨⟨Z621,Z4688,Z621,Z621⟩,⟨(R u126 Z1546 126),(R Z5790 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2498,(R Z7078 u44 44),Z2498,Z2498⟩,Z3563⟩,⟨⟨Z768,(R Z5215 u91 91),Z768,Z768⟩,⟨(R u100 Z1753 100),Z6042,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u20 Z2675 20),(R Z7499 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z802 76),Z5269,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u100 Z1857 100),(R Z6162 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7561 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z4237,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1051 93),(R Z5486 u91 91),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2126 121),(R (R Z6694 u44 44) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u26 Z446 26),(R Z4554 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u120 Z1217 120),(R (R Z5727 u38 38) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 Z2377 126),(R Z6897 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3378⟩,⟨⟨(R Z676 u30 30),(R (R Z4957 u91 91) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1614,Z5821,Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z7224,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z5288,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u102 102),Z6354,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2855 120),(R Z7601 u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4343 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1095,(R (R Z5600 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2186,Z6790,Z2186,Z2186⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R Z514 u12 12),Z4588,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5748 u38 38) u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2430,(R Z6944 u116 116),Z2430,Z2430⟩,Z3446⟩,⟨⟨Z701,(R (R Z5006 u38 38) u102 102),Z701,Z701⟩,⟨(R Z1656 u128 128),Z5846,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2607 u116 116) u118 118),Z7337,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3691⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5432 u38 38) u91 91) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z6418,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),(R Z7714 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4439,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u118 118),Z5626,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u76 Z2287 76),(R Z6816 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u76 Z589 76),Z4644,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1487 93),Z5769,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7031 u44 44),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3512⟩,⟨⟨(R u71 Z736 71),Z5042,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z5974,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,(R Z7446 u28 28),Z2652,Z2652⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4108,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z973 20),(R Z5467 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z6550 u28 28),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u121 Z2956 121),(R (R Z7765 u28 28) u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4526 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R (R Z5709 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,Z6866,Z2332,Z2332⟩,Z3324⟩,⟨⟨Z629,Z4702,Z629,Z629⟩,⟨Z1560,(R Z5795 u107 107),Z1560,Z1560⟩,⟨(R Z2505 u128 128),(R Z7085 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3569⟩,⟨⟨(R Z780 u12 12),(R Z5220 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R Z6062 u28 28),Z1765,Z1765⟩,⟨Z2725,(R Z7512 u28 28),Z2725,Z2725⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,Z5243,Z788,Z788⟩,⟨(R Z1790 u36 36),Z6082,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2738,(R Z7524 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4120,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z5473 u91 91) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2086 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7791 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4535 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R (R Z5715 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2344 u125 125),(R (R Z6879 u44 44) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3339⟩,⟨⟨Z638,Z4720,Z638,Z638⟩,⟨Z1578,(R Z5802 u107 107),Z1578,Z1578⟩,⟨(R u57 Z2515 57),(R Z7134 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),Z5275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6226 u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2825,(R Z7584 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4325 u38 38) u91 91) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u93 Z1060 93),(R Z5492 u91 91),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2145,Z6735,Z2145,Z2145⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z462 u12 12),Z4562,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1229 u84 84),(R (R Z5733 u38 38) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2393 126),Z6925,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3386⟩,⟨⟨Z683,(R Z4964 u91 91),Z683,Z683⟩,⟨Z1633,Z5828,Z1633,Z1633⟩,⟨Z2570,(R Z7287 u44 44),Z2570,Z2570⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z873 26),Z5294,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1981 7),Z6374,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2860 120),(R Z7625 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4364 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1102 u30 30),(R (R Z5606 u38 38) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2207,Z6800,Z2207,Z2207⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z576 76),(R Z4608 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1364 u28 28),(R Z5755 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2443,(R Z6980 u116 116),Z2443,Z2443⟩,Z3456⟩,⟨⟨(R u7 Z707 7),Z5015,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5856,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z7390 u116 116),Z2619,Z2619⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4083,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z922 20),(R (R (R (R Z5455 u38 38) u91 91) u102 102) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2019 71),Z6446,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4464,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5636,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2310,Z6834,Z2310,Z2310⟩,Z3256⟩,⟨⟨(R u76 Z594 76),Z4670,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5777,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2482,Z7061,Z2482,Z2482⟩,Z3528⟩,⟨⟨(R u71 Z746 71),Z5050,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5998,Z1720,Z1720⟩,⟨(R Z2661 u116 116),Z7471,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z795 76),(R (R Z5260 u38 38) u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1845 100),Z6114,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2745,(R Z7528 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4212 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5477 u91 91) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u57 Z2095 57),(R Z6622 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R Z7830 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4540 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1187 20),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2348,Z6887,Z2348,Z2348⟩,Z3353⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨(R u93 Z1583 93),(R Z5809 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2525 57),(R Z7167 u44 44),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z5279 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z6310 u28 28),Z1871,Z1871⟩,⟨Z2842,(R Z7590 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z316 7),(R Z4331 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5498 u91 91),Z1076,Z1076⟩,⟨(R Z2161 u58 58),Z6751,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u76 Z477 76),Z4568,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5738 u38 38) u102 102),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2404,Z6931,Z2404,Z2404⟩,Z3422⟩,⟨⟨Z691,Z4987,Z691,Z691⟩,⟨Z1640,Z5834,Z1640,Z1640⟩,⟨Z2579,(R Z7297 u28 28),Z2579,Z2579⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3915 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z882 26),Z5299,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1990 7),Z6390,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,(R Z7630 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4426 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,Z5610,Z1108,Z1108⟩,⟨(R u100 Z2279 100),(R Z6804 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z582 76),(R Z4619 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5761,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2451,(R (R Z6999 u28 28) u116 116),Z2451,Z2451⟩,Z3471⟩,⟨⟨(R u7 Z716 7),(R Z5023 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),Z5864,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2629,(R Z7409 u116 116),Z2629,Z2629⟩,Z3718⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,⟨Z943,(R (R (R Z5459 u38 38) u91 91) u102 102),Z943,Z943⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z7753 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4515 u38 38) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5642,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2319,(R Z6841 u28 28),Z2319,Z2319⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z598 76),Z4685,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5785,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2489,Z7070,Z2489,Z2489⟩,Z3534⟩,⟨⟨Z754,(R (R (R Z5211 u38 38) u91 91) u102 102),Z754,Z754⟩,⟨(R u100 Z1741 100),(R Z6022 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2665,Z7496,Z2665,Z2665⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,(R (R Z5264 u38 38) u102 102),Z799,Z799⟩,⟨(R u100 Z1851 100),Z6138,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2764,Z7536,Z2764,Z2764⟩⟩,⟨⟨Z290,Z4231,Z290,Z290⟩,⟨Z1023,(R Z5482 u91 91),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z6666 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R (R Z7844 u44 44) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4548 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1206 u56 56),(R (R (R Z5724 u38 38) u102 102) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2360 62),(R Z6891 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3373⟩,⟨⟨Z663,Z4936,Z663,Z663⟩,⟨(R u93 Z1595 93),Z5817,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2542 121),Z7206,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z5284 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,(R Z6335 u44 44),Z1911,Z1911⟩,⟨(R u120 Z2852 120),(R Z7594 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4336 u91 91) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5508 u91 91),Z1088,Z1088⟩,⟨Z2180,(R Z6762 u116 116),Z2180,Z2180⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R Z491 u90 90),Z4582,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5743 u38 38) u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2409,Z6939,Z2409,Z2409⟩,Z3441⟩,⟨⟨Z696,(R (R (R Z5003 u38 38) u102 102) u107 107),Z696,Z696⟩,⟨Z1649,Z5841,Z1649,Z1649⟩,⟨(R Z2585 u58 58),(R Z7305 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4063 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5308,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7676 u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4431,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u118 118),(R Z5617 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u76 Z2284 76),Z6813,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3228⟩,⟨⟨(R u76 Z586 76),Z4632,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1481 93),Z5766,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2458,Z7024,Z2458,Z2458⟩,Z3503⟩,⟨⟨(R u7 Z723 7),Z5034,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5962,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2637,(R Z7419 u44 44),Z2637,Z2637⟩,Z3735⟩⟩,⟨⟨⟨Z194,Z4102,Z194,Z194⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5464 u91 91) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u100 Z2061 100),(R Z6534 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2952 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4521 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z5649,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2325,Z6853,Z2325,Z2325⟩,Z3319⟩,⟨⟨(R Z625 u29 29),Z4691,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,(R Z5791 u107 107),Z1553,Z1553⟩,⟨(R Z2501 u128 128),Z7079,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3564⟩,⟨⟨Z774,(R Z5216 u91 91),Z774,Z774⟩,⟨(R u100 Z1754 100),Z6046,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u20 Z2681 20),Z7500,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z803 76),Z5270,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u100 Z1859 100),Z6178,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7562 u44 44) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4239,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1053,(R Z5487 u91 91),Z1053,Z1053⟩,⟨(R u121 Z2128 121),(R Z6702 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u26 Z450 26),(R Z4555 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1222,(R (R Z5728 u38 38) u102 102),Z1222,Z1222⟩,⟨(R u126 Z2380 126),(R Z6899 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3380⟩,⟨⟨(R Z677 u30 30),(R Z4958 u91 91),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5823,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R (R Z7253 u28 28) u44 44),Z2560,Z2560⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z5290,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u102 102),Z6358,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 Z2856 120),Z7602,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4347 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1097 u30 30),(R (R Z5601 u38 38) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2187,(R Z6791 u116 116),Z2187,Z2187⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z515 u12 12),(R Z4590 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1353,(R (R Z5749 u38 38) u102 102),Z1353,Z1353⟩,⟨Z2431,(R Z6957 u116 116),Z2431,Z2431⟩,Z3449⟩,⟨⟨Z702,(R (R Z5007 u38 38) u102 102),Z702,Z702⟩,⟨(R Z1657 u128 128),Z5848,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7347,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4078 u38 38) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),(R (R Z5434 u91 91) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2012 71),Z6422,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),(R Z7727 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4443,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u118 118),Z5627,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6817,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z590 76),Z4646,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u93 Z1490 93),Z5770,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7032 u44 44) u116 116),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3515⟩,⟨⟨(R u71 Z739 71),Z5043,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z5978,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R (R Z7449 u28 28) u44 44),Z2656,Z2656⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4114,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z974 20),(R Z5468 u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z2074 100),(R (R Z6554 u28 28) u44 44),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2957 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4527 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R (R Z5710 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,(R Z6867 u116 116),Z2334,Z2334⟩,Z3325⟩,⟨⟨(R u93 Z631 93),Z4704,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1562,(R Z5796 u107 107),Z1562,Z1562⟩,⟨(R Z2506 u128 128),Z7096,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3570⟩,⟨⟨Z782,(R Z5221 u91 91),Z782,Z782⟩,⟨Z1779,Z6066,Z1779,Z1779⟩,⟨Z2729,Z7516,Z2729,Z2729⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z790 76),Z5245,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1794 100),Z6090,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2740,(R Z7525 u28 28),Z2740,Z2740⟩⟩,⟨⟨Z247,(R Z4195 u91 91),Z247,Z247⟩,⟨(R u20 Z983 20),(R (R Z5474 u91 91) u107 107),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2089 57),(R Z6566 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7792 u44 44) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4536 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,(R (R Z5716 u38 38) u102 102),Z1177,Z1177⟩,⟨(R Z2345 u125 125),(R Z6881 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3341⟩,⟨⟨(R u93 Z641 93),Z4730,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1579 u29 29),(R Z5803 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u57 Z2516 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),Z5276,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6238,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2836,(R Z7586 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4327 u38 38) u91 91) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u93 Z1064 93),(R Z5494 u91 91),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2154,Z6737,Z2154,Z2154⟩,(R u121 Z3055 121)⟩,⟨⟨(R u76 Z467 76),Z4564,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1235,(R (R Z5734 u38 38) u102 102),Z1235,Z1235⟩,⟨(R Z2396 u102 102),Z6926,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3388⟩,⟨⟨Z687,(R (R Z4980 u38 38) u102 102),Z687,Z687⟩,⟨Z1634,Z5830,Z1634,Z1634⟩,⟨Z2572,(R (R Z7288 u44 44) u116 116),Z2572,Z2572⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z5296,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1984 7),Z6378,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2862,(R Z7627 u44 44),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z330 71),(R Z4366 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R (R Z5607 u38 38) u102 102),Z1103,Z1103⟩,⟨(R Z2210 u44 44),Z6801,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z579 76),(R Z4614 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1365 u28 28),(R Z5757 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2448 u107 107),Z6986,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3458⟩,⟨⟨(R u7 Z710 7),Z5017,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),Z5858,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2620,(R Z7392 u44 44),Z2620,Z2620⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z926 20),(R (R (R Z5456 u38 38) u91 91) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2021 71),(R Z6454 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R (R Z7750 u28 28) u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4466,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5638,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2313,(R Z6835 u44 44),Z2313,Z2313⟩,Z3257⟩,⟨⟨(R u76 Z595 76),Z4671,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5778,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2484,Z7062,Z2484,Z2484⟩,Z3530⟩,⟨⟨(R u71 Z748 71),Z5052,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,Z6002,Z1732,Z1732⟩,⟨(R Z2662 u116 116),(R (R Z7484 u44 44) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z796 76),(R (R Z5261 u38 38) u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1846 100),Z6115,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2757,(R (R Z7529 u28 28) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R Z271 u38 38),Z4215,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5479 u91 91) u107 107),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u57 Z2097 57),(R Z6638 u44 44),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),Z7831,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4545 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u20 Z1193 20),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2351 62),Z6888,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3355⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨Z1588,(R Z5812 u107 107),Z1588,Z1588⟩,⟨(R u121 Z2535 121),(R (R Z7168 u44 44) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R u65 Z843 65),(R Z5280 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z6318,Z1888,Z1888⟩,⟨Z2843,(R Z7591 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z317 7),(R Z4332 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5501 u91 91),Z1077,Z1077⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6754 u28 28),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z479 76),Z4570,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1251 57),(R (R Z5739 u38 38) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2406,Z6933,Z2406,Z2406⟩,Z3425⟩,⟨⟨Z692,Z4989,Z692,Z692⟩,⟨Z1643,Z5837,Z1643,Z1643⟩,⟨(R Z2581 u58 58),Z7300,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3967,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z884 26),Z5301,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1992 7),(R Z6394 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2914 120),Z7631,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z334,(R (R Z4427 u38 38) u102 102),Z334,Z334⟩,⟨Z1110,Z5613,Z1110,Z1110⟩,⟨(R u76 Z2281 76),Z6807,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z583 76),Z4624,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1475 93),Z5762,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2452 u107 107),Z7003,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3472⟩,⟨⟨(R u7 Z719 7),(R Z5027 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1675 1),Z5871,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R Z7413 u28 28),Z2632,Z2632⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4095,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5460 u38 38) u91 91) u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6518 u44 44),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7755 u28 28) u44 44),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4516 u38 38) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5643,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2320,(R (R Z6844 u28 28) u44 44),Z2320,Z2320⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z599,Z4686,Z599,Z599⟩,⟨(R u126 Z1541 126),Z5788,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2493,Z7075,Z2493,Z2493⟩,Z3545⟩,⟨⟨Z758,(R (R Z5213 u91 91) u107 107),Z758,Z758⟩,⟨Z1746,Z6030,Z1746,Z1746⟩,⟨Z2668,(R Z7497 u44 44),Z2668,Z2668⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z800,(R (R Z5266 u38 38) u102 102),Z800,Z800⟩,⟨(R u100 Z1853 100),Z6150,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7550 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4232,Z294,Z294⟩,⟨(R Z1044 u29 29),(R Z5483 u91 91),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2117 121),(R Z6682 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R (R Z7849 u44 44) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R (R Z4550 u38 38) u102 102),Z436,Z436⟩,⟨Z1210,(R (R Z5725 u38 38) u102 102),Z1210,Z1210⟩,⟨(R u62 Z2364 62),Z6894,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3375⟩,⟨⟨Z665,(R Z4953 u91 91),Z665,Z665⟩,⟨(R Z1604 u91 91),Z5818,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2544 121),(R Z7217 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z5286,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,(R Z6342 u116 116),Z1914,Z1914⟩,⟨(R u120 Z2853 120),(R (R Z7595 u28 28) u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4338 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1089,(R (R Z5598 u38 38) u102 102),Z1089,Z1089⟩,⟨Z2183,Z6779,Z2183,Z2183⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z509,Z4586,Z509,Z509⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5745 u38 38) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2411,Z6940,Z2411,Z2411⟩,Z3443⟩,⟨⟨Z699,(R (R Z5004 u38 38) u102 102),Z699,Z699⟩,⟨(R Z1654 u128 128),Z5842,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2586 u58 58),(R Z7322 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4064 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5309,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z7693 u28 28) u44 44),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4434 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1125 u118 118),(R Z5619 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u100 Z2285 100),(R Z6814 u44 44),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3231⟩,⟨⟨(R u76 Z587 76),Z4636,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1484 93),Z5767,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2463,(R Z7025 u116 116),Z2463,Z2463⟩,Z3505⟩,⟨⟨(R u7 Z725 7),Z5036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5963,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2638,Z7420,Z2638,Z2638⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4104,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u91 91),(R Z5465 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u120 (R u100 Z2062 100) 120),(R Z6538 u28 28),(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R u121 Z2953 121),(R (R Z7763 u28 28) u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4523 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z5652,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2326,Z6863,Z2326,Z2326⟩,Z3321⟩,⟨⟨Z626,Z4694,Z626,Z626⟩,⟨Z1558,(R Z5792 u107 107),Z1558,Z1558⟩,⟨(R Z2503 u128 128),Z7082,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3566⟩,⟨⟨Z778,(R Z5217 u91 91),Z778,Z778⟩,⟨Z1758,Z6050,Z1758,Z1758⟩,⟨Z2719,(R Z7502 u28 28),Z2719,Z2719⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z804,Z5271,Z804,Z804⟩,⟨(R u100 Z1862 100),Z6190,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2777 62),(R Z7564 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z298 u102 102),Z4248,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1054 93),(R Z5488 u91 91),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2131 u107 107),(R Z6710 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u26 Z457 26),Z4558,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u120 Z1223 120),(R (R Z5730 u38 38) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2384 126),Z6919,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩,⟨⟨(R Z678 u30 30),(R Z4959 u91 91),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5824,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2563,(R Z7254 u28 28),Z2563,Z2563⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,Z5291,Z859,Z859⟩,⟨(R Z1922 u102 102),(R Z6362 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2857 120),(R Z7614 u44 44),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4350 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1098 u30 30),(R (R Z5602 u38 38) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2188,Z6793,Z2188,Z2188⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z520 76),(R Z4592 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1358,(R (R Z5752 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2435,(R Z6961 u28 28),Z2435,Z2435⟩,Z3451⟩,⟨⟨Z703,(R (R Z5008 u38 38) u102 102),Z703,Z703⟩,⟨(R Z1658 u128 128),Z5849,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2611 u118 118),(R (R Z7358 u28 28) u44 44),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4079 u38 38) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5435 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z6426,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R (R Z7728 u44 44) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4448,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5628,Z1129,Z1129⟩,⟨Z2295,Z6822,Z2295,Z2295⟩,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z591 76),Z4647,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5772,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7036 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3519⟩,⟨⟨(R u71 Z740 71),Z5045,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z5986,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,(R (R Z7451 u28 28) u116 116),Z2657,Z2657⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z976 20),(R Z5469 u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z6555 u28 28) u44 44),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u121 Z2961 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4528 u38 38) u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),(R (R Z5711 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,Z6868,Z2336,Z2336⟩,Z3326⟩,⟨⟨Z632,Z4706,Z632,Z632⟩,⟨Z1563,(R Z5797 u107 107),Z1563,Z1563⟩,⟨Z2507,(R Z7097 u28 28),Z2507,Z2507⟩,Z3572⟩,⟨⟨(R Z783 u12 12),(R (R Z5236 u38 38) u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1782,Z6070,Z1782,Z1782⟩,⟨Z2731,(R Z7518 u44 44),Z2731,Z2731⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z791 76),(R (R Z5258 u38 38) u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1797 100),(R Z6094 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2741,(R Z7526 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z268,(R (R Z4210 u38 38) u102 102),Z268,Z268⟩,⟨(R u20 Z986 20),(R (R Z5475 u91 91) u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 Z2091 57),Z6610,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7827 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4537 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R (R (R Z5717 u38 38) u102 102) u107 107),Z1182,Z1182⟩,⟨(R Z2346 u125 125),Z6882,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3351⟩,⟨⟨(R u93 Z644 93),Z4732,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1581 93),(R Z5805 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2518 57),Z7155,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z5277 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z6286 u116 116),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2839,(R Z7588 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4328 u38 38) u91 91) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1067 93),(R Z5495 u91 91),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6743,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨(R u76 Z470 76),Z4566,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5736 u38 38) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2401,(R Z6928 u44 44),Z2401,Z2401⟩,Z3390⟩,⟨⟨Z689,(R Z4982 u107 107),Z689,Z689⟩,⟨Z1637,Z5831,Z1637,Z1637⟩,⟨Z2573,Z7294,Z2573,Z2573⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z877 20),Z5297,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1986 7),Z6382,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2865,(R (R Z7628 u44 44) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z331 71),(R Z4367 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R Z5608 u107 107),Z1105,Z1105⟩,⟨(R Z2212 u44 44),(R Z6802 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u76 Z580 76),(R Z4616 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1366 u28 28),(R Z5759 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2449 u107 107),(R Z6990 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3469⟩,⟨⟨(R u7 Z713 7),Z5019,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1669 1),Z5859,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2623,Z7398,Z2623,Z2623⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,(R (R (R Z5457 u38 38) u91 91) u102 102),Z932,Z932⟩,⟨(R u71 Z2022 71),(R Z6494 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7751 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4467,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1143 7),Z5639,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2316,(R Z6837 u116 116),Z2316,Z2316⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z596 76),Z4676,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5782,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2485,(R Z7064 u44 44),Z2485,Z2485⟩,Z3531⟩,⟨⟨(R u71 Z749 71),Z5053,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6014 u44 44),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2663 u116 116),Z7490,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z797 76),(R (R Z5262 u38 38) u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u100 Z1848 100),Z6126,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2758,(R Z7530 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z285,Z4221,Z285,Z285⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5480 u91 91) u107 107),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u57 Z2099 57),(R Z6646 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),(R Z7837 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4546 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1196,(R (R (R Z5721 u38 38) u102 102) u107 107),Z1196,Z1196⟩,⟨(R u62 Z2354 62),Z6889,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3359⟩,⟨⟨Z654,Z4933,Z654,Z654⟩,⟨Z1589,(R Z5813 u107 107),Z1589,Z1589⟩,⟨(R u121 Z2538 121),(R Z7198 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z5281 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u38 38),Z6330,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2846 u56 56),(R Z7592 u28 28),(R Z2846 u56 56),(R Z2846 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4334 u91 91) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5504 u91 91),Z1079,Z1079⟩,⟨Z2164,Z6759,Z2164,Z2164⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u76 Z481 76),Z4572,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5741 u38 38) u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2407,Z6934,Z2407,Z2407⟩,Z3427⟩,⟨⟨Z693,Z4990,Z693,Z693⟩,⟨Z1644,Z5838,Z1644,Z1644⟩,⟨(R Z2582 u58 58),Z7301,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,Z5302,Z897,Z897⟩,⟨(R u7 Z1993 7),Z6398,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7641 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4428 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1113,Z5615,Z1113,Z1113⟩,⟨(R u100 Z2282 100),(R Z6808 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z584 76),Z4628,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1476 93),Z5763,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2453 u107 107),(R Z7020 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3475⟩,⟨⟨(R u7 Z720 7),Z5030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5899,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z7416,Z2634,Z2634⟩,Z3722⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4099,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z966 u84 84),(R (R (R Z5462 u38 38) u91 91) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6522,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2949 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z5646,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2321,(R (R Z6846 u28 28) u116 116),Z2321,Z2321⟩,Z3317⟩,⟨⟨(R Z620 u29 29),Z4687,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1542 126),(R Z5789 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2495,Z7076,Z2495,Z2495⟩,Z3550⟩,⟨⟨Z761,(R Z5214 u91 91),Z761,Z761⟩,⟨(R u100 Z1752 100),Z6038,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u20 Z2670 20),Z7498,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z801 76),(R (R Z5267 u38 38) u102 102),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u100 Z1855 100),(R Z6154 u44 44),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7559 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u102 102),Z4236,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1046,(R Z5484 u91 91),Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z6690 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),(R Z7852 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R (R Z4551 u38 38) u102 102),Z440,Z440⟩,⟨(R u120 Z1212 120),(R (R Z5726 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2367 62),Z6895,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3376⟩,⟨⟨(R Z675 u30 30),(R (R (R Z4955 u38 38) u91 91) u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1606,Z5819,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R Z7223 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z5287,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u102 102),Z6350,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2854 120),(R Z7596 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4339 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1092,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1092,Z1092⟩,⟨Z2185,Z6780,Z2185,Z2185⟩,(R Z3120 u128 128)⟩,⟨⟨Z512,Z4587,Z512,Z512⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5746 u38 38) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2413,(R Z6942 u44 44),Z2413,Z2413⟩,Z3445⟩,⟨⟨Z700,(R (R Z5005 u38 38) u102 102),Z700,Z700⟩,⟨(R Z1655 u128 128),Z5845,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2596,Z7329,Z2596,Z2596⟩,Z3690⟩⟩,⟨⟨⟨Z87,Z4070,Z87,Z87⟩,⟨(R Z913 u84 84),Z5312,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),(R Z6411 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z7695 u28 28) u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4438,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u118 118),Z5625,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6815,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z588 76),Z4642,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1485 93),Z5768,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,Z7026,Z2469,Z2469⟩,Z3509⟩,⟨⟨(R u71 Z733 71),Z5040,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z5970,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,(R Z7421 u116 116),Z2651,Z2651⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4107,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z971 20),(R Z5466 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u120 Z2064 120),(R Z6542 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2955 121),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R (R Z4524 u38 38) u102 102),Z386,Z386⟩,⟨(R u71 Z1165 71),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2330,(R Z6865 u44 44),Z2330,Z2330⟩,Z3323⟩,⟨⟨(R u93 Z628 93),Z4696,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1559,(R Z5794 u107 107),Z1559,Z1559⟩,⟨(R Z2504 u128 128),Z7084,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3568⟩,⟨⟨(R Z779 u12 12),(R Z5218 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1763 u102 102),Z6054,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2722,(R Z7510 u116 116),Z2722,Z2722⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z5272,Z808,Z808⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6194 u28 28),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u62 Z2781 62),(R Z7568 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4318 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R Z5489 u91 91),Z1056,Z1056⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,(R u57 Z3034 57)⟩,⟨⟨(R u26 Z459 26),Z4559,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u120 Z1224 120),(R (R Z5731 u38 38) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2386 126),Z6920,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩,⟨⟨Z680,(R Z4960 u91 91),Z680,Z680⟩,⟨(R (R Z1630 u30 30) u64 64),Z5826,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2566,(R Z7261 u44 44),Z2566,Z2566⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z5292,Z864,Z864⟩,⟨Z1923,Z6366,Z1923,Z1923⟩,⟨(R u120 Z2858 120),Z7615,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4352 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1100 u30 30),(R (R Z5603 u38 38) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2202,Z6795,Z2202,Z2202⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4600 u107 107),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1362 u28 28),(R Z5753 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2437,(R Z6969 u116 116),Z2437,Z2437⟩,Z3452⟩,⟨⟨Z704,(R (R Z5010 u38 38) u102 102),Z704,Z704⟩,⟨Z1659,Z5852,Z1659,Z1659⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7360 u28 28) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4080 u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z919 20),(R Z5437 u91 91),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2016 71),(R Z6434 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R (R Z7737 u28 28) u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4452,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5632,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2300,(R Z6829 u28 28),Z2300,Z2300⟩,Z3254⟩,⟨⟨(R u76 Z592 76),Z4649,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5774,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7055,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3521⟩,⟨⟨(R u71 Z742 71),Z5046,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,(R Z5990 u28 28),Z1706,Z1706⟩,⟨Z2658,(R Z7457 u44 44),Z2658,Z2658⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4118,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z977 20),(R Z5471 u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u120 Z2076 120),(R Z6558 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2962 121),(R Z7778 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4531 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R (R Z5712 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,(R Z6876 u116 116),Z2339,Z2339⟩,Z3331⟩,⟨⟨(R u93 Z635 93),Z4714,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1574 u29 29),(R Z5798 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2509 57),Z7100,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩,⟨⟨(R u76 Z785 76),Z5239,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1787 u36 36),Z6074,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2732,(R Z7520 u116 116),Z2732,Z2732⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30808 ok30808)
