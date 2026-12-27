import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s33334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 101166075904032) (lf 57349)) (node (lf 6778363941) (lf 119852807929896) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874309) (lf 136347495776332) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 6125057697579801018376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 110510650499205) (lf 15301640203) (lf 909828290939273254) (lf 110510650499205)) (node (lf 130304007577741) (lf 94565114232876) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 1130514566271811592) (lf 5704933395) (lf 5704933395)) (node (lf 2056315) (lf 8781316788803793485836) (lf 2056315) (lf 2056315))) (node (node (lf 1543675923) (lf 7822239228152575868956) (lf 891817186803892286) (lf 1543675923)) (node (lf 101717107957927) (lf 12885524544) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 137999044706330) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 6493947549655459119124) (lf 3424537) (lf 3424537))) (node (node (lf 8043492070650799079562) (lf 11543085096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 9150539929242110165056) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260004) (lf 1130514570432561222) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342661) (lf 909808493958610964) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597573) (lf 1138695) (lf 107757508788256) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1144040757645852712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118760746303624) (lf 9150611997831264501844) (lf 118760746303624) (lf 118760746303624)) (node (lf 811059) (lf 8781397851398063046664) (lf 811059) (lf 811059))) (node (node (lf 24740957888517) (lf 1117002667811340360) (lf 828759099868315690) (lf 24740957888517)) (node (lf 7449468971) (lf 109963377180726) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429731908) (lf 1103486371706159116) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1941725) (lf 7969687071156861091852) (lf 1941725) (lf 1941725))) (node (node (lf 1946329107) (lf 7379562406379015110684) (lf 1071967769371410506) (lf 1946329107)) (node (lf 9076626847213796245654) (lf 14227767372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 138003608223776) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 891794094777696276) (lf 3326241) (lf 3326241))) (node (node (lf 103914386137229) (lf 100061329932328) (lf 103914386137229) (lf 103914386137229)) (node (lf 55530505183301) (lf 1026930672914759752) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 6493884492663606050824) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293521) (lf 6125057705276382412822) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630585349) (lf 1116978477548142599) (lf 7010555471708161441828) (lf 4630585349)) (node (lf 26940786647049) (lf 119858310889516) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 1144050653250650198) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 7305793433487435923464) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1117012563684425818) (lf 891809488611885104) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 8412616117599299239990) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 1130512368053829652) (lf 52232775721031) (lf 52232775721031)) (node (lf 9408965512754617893054) (lf 828759097855049740) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5838921751) (lf 981870486714155036) (lf 5838921751) (lf 5838921751)) (node (lf 11732417495893667069982) (lf 15301640278) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202699612319) (lf 137999850012710) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 8191093040436098662420) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 17046683688) (lf 6375596055) (lf 6375596055)) (node (lf 1026930679425286276) (lf 1144024264971305032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139051561) (lf 666607517010395144) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277151) (lf 972878684648833046) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221798021) (lf 12214951990) (lf 7305793448880598712356) (lf 13221798021)) (node (lf 95668988559498) (lf 9150485875051465343020) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 666607519896076296) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 5534689831825006821388) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 1116978477548240924) (lf 108864000032838) (lf 1187857)) (node (lf 417811) (lf 9150539923744552026166) (lf 417811) (lf 417811)) (node (lf 66526426865737) (lf 1130514567211335702) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 891789699013197836) (lf 3326217) (lf 3326217))) (node (node (lf 5972860937) (lf 85769021210652) (lf 5972860937) (lf 5972860937)) (node (lf 1144019320927797406) (lf 139653412798566) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007363) (lf 16845832272) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 101165002522644) (lf 3522869) (lf 3522869))) (node (node (lf 3422871587) (lf 1144024264971190312) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 1117009263874179148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941733) (lf 693629111553441800) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 82470352060438) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548869) (lf 3391869) (lf 792724797103849504) (lf 548869)) (node (lf 125905692565637) (lf 136347495612456) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1026937269984608340) (lf 57729259970569) (lf 57729259970569)) (node (lf 15973843120) (lf 7305649318299359805448) (lf 15973843120) (lf 15973843120))) (node (node (lf 109960827576454) (lf 1106026) (lf 101166210678822) (lf 109960827576454)) (node (lf 8707709976289488486564) (lf 8486484153190006341676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 134699302060040) (lf 14295916739) (lf 14295916739)) (node (lf 2089211) (lf 7010438364923710062604) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 819740901202378780) (lf 891820483728162884) (lf 10134659219)) (node (lf 135802505339063) (lf 126456722931776) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675162) (lf 134701180551200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 7305604288900155785236) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 954857684640038952) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1035933474257289280) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 81370840432660) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 10470121500) (lf 108858631045152) (lf 1597575)) (node (lf 127005875364007) (lf 819749695282135084) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829174317131) (lf 1026940568519524438) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056437) (lf 792708308187611144) (lf 2056437) (lf 2056437))) (node (node (lf 81000834017446539126980612) (lf 125351037075467) (lf 972870984980430890) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (node (lf 12544200349672429617172) (lf 1130525561656688652) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2089087) (lf 855760899175350284) (lf 2089087) (lf 2089087))) (node (node (lf 5704491029) (lf 8412580074508629049372) (lf 5704491029) (lf 5704491029)) (node (lf 12886417590) (lf 15435874380) (lf 12886417590) (lf 12886417590)) (node (lf 14832803997) (lf 134702523777060) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 999880487445200916) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873420) (lf 1116992771199516712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926090784102505085681668) (lf 1144024264971223112) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 5534689829625983565832) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424597) (lf 7231862349700968775702) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 109960223064104) (lf 792723701350400036) (lf 2483200005)) (node (lf 10920940888539839889416) (lf 136350985551916) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928551710733) (lf 9371981937213971415130) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007253) (lf 882780300735184904) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 774704900767809564) (lf 891817192172601406) (lf 1433745)) (node (lf 11215908654132681310224) (lf 9371846809433940754486) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 1130534358286712852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 909828289194442764) (lf 3227907) (lf 3227907))) (node (node (lf 86871553228934) (lf 1116978477548535836) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691372719) (lf 17046683734) (lf 106115691372719) (lf 106115691372719)) (node (lf 14899970264) (lf 1130514568553513002) (lf 14899970264) (lf 14899970264)) (node (lf 3457325) (lf 7453232284685629177876) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 105558888153128) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1026930673317609544) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 5682272789415183171592) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3375461) (lf 7305766419586253045782) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 12886040640) (lf 7969885242734605287460) (lf 319495)) (node (lf 24741897609229) (lf 1026915279751970860) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 137997836353544) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 6124985642184786214924) (lf 17114783927) (lf 17114783927))) (node (node (lf 5435957261) (lf 774704902915325980) (lf 118759604551760) (lf 5435957261)) (node (lf 20669939748) (lf 1035927976699150390) (lf 20669939748) (lf 20669939748)) (node (lf 14564368585) (lf 134700241584150) (lf 14564368585) (lf 14564368585)) (node (lf 3260685) (lf 675621310113693716) (lf 3260685) (lf 3260685))) (node (node (lf 1261056276323024904) (lf 8486484144393913319452) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 175926223028256) (lf 7822320312737077985344) (lf 175926223028256) (lf 175926223028256)) (node (lf 55531981545509) (lf 16845832296) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162431) (lf 7231979442191768993812) (lf 3162431) (lf 3162431))) (node (node (lf 12013838499) (lf 125351037075496) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 126450683002956) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 7305604282303086018568) (lf 69826438324327) (lf 69826438324327)) (node (lf 3309935) (lf 101165404782618) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286739) (lf 3506557) (lf 104465953177632) (lf 286739)) (node (lf 125355399856260) (lf 119853881704488) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 1144030862041071700) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007735) (lf 6272640657369000624136) (lf 1007735) (lf 1007735))) (node (node (lf 221195) (lf 16644137080) (lf 7969849215037097885734) (lf 221195)) (node (lf 8707709976289488437388) (lf 1026915280154820652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981901281160872082) (lf 666609718919331852) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 893021) (lf 6125012663782550487052) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 116558702215196) (lf 107759119499332) (lf 10403111059)) (node (lf 105015642841239) (lf 116561655005256) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810525) (lf 138000520839200) (lf 1810525) (lf 1810525)) (node (lf 3326235) (lf 693635713455046676) (lf 3326235) (lf 3326235))) (node (node (lf 18143888187405) (lf 1035922479140667432) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8412697187890150195264) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 1130534361910591562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 738672804677025814) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 85771235721244) (lf 828753601907441700) (lf 1335443)) (node (lf 1035927981531652230) (lf 8412535047308448284716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 1144034160575987798) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 909828288926007304) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 136348770959436) (lf 7231979457584931782704) (lf 95118293049477)) (node (lf 11745452199) (lf 139650191573046) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 1130485979774369812) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902398014) (lf 76971182915596) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 954848892909928580) (lf 8043681221830785957916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 14227783764) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418639) (lf 1130514568150859812) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 6493992585651732906004) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 622632) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 8486457146985404858440) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755045) (lf 6124985639985762959368) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 7010510428015306260502) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 139647037456424) (lf 999900283352629284) (lf 10000343173)) (node (lf 10994466657705893576714) (lf 8486367059599694495788) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 9371981942711529554020) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 891787499989942280) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 900805692213231644) (lf 104465953521726) (lf 1695883)) (node (lf 106114751766673) (lf 1026920777310109750) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511405016791359471638) (lf 1130493676490096662) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 7231979437793722482700) (lf 3350935) (lf 3350935))) (node (node (lf 2214780949) (lf 8412670146501176623132) (lf 2214780949) (lf 2214780949)) (node (lf 140200686117023) (lf 136354072559706) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 7305676346494193844244) (lf 3260721) (lf 3260721))) (node (node (lf 999903581552459926) (lf 105560230330408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687948871) (lf 9150620998433449492552) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288167125515646877738) (lf 828744803935240200) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 7305793441184017317910) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 622603) (lf 972867686445547556) (lf 1368199)) (node (lf 11068532859376786243596) (lf 954857684774584364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 1130496974085505032) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 7010429357724455305228) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288604689) (lf 8412490002516081475612) (lf 130854232637544) (lf 3288604689)) (node (lf 1499191) (lf 8412697182392592056374) (lf 1499191) (lf 1499191)) (node (lf 136354006204616) (lf 1130493676758532122) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211535) (lf 7010438369321756573716) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 9150611967044938924060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 900825485704495168) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134568226422340206628) (lf 1130514569895690302) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309887) (lf 7969849205141493235732) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 139646433067048) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 1026940568519524428) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 792708304429383688) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391859) (lf 84667764310042) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 122058139484192) (lf 1106053)) (node (lf 56627600613411) (lf 125351439925288) (lf 56627600613411) (lf 56627600613411)) (node (lf 119310502125705) (lf 9150566961834990714964) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007715) (lf 7453232278088559411208) (lf 1007715) (lf 1007715))) (node (node (lf 1269899) (lf 109960223178824) (lf 7969885243834116915238) (lf 1269899)) (node (lf 4228259887) (lf 1116987273641803820) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076869) (lf 137998104789004) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056381) (lf 7231817308207136849932) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 126454307012636) (lf 972886377069412422) (lf 14161240211)) (node (lf 135801968320663) (lf 126457259802696) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 138001997414432) (lf 6241820749) (lf 6241820749)) (node (lf 3211553) (lf 792714901499150356) (lf 3211553) (lf 3211553))) (node (node (lf 10478164982626875768844) (lf 12214255656) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 9371972915721065496640) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 891795194289324054) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 981870490002604060) (lf 6494019616045590200356) (lf 1089541)) (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 113263322349706) (lf 126450951569494) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056403) (lf 101164197412872) (lf 2056403) (lf 2056403))) (node (node (lf 774704907479523466) (lf 119855827861590) (lf 855780693203468336) (lf 774704907479523466)) (node (lf 16040452263) (lf 864791191127326774) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 137998641659924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555360443678942) (lf 7010501415318493364236) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 116558702747780) (lf 9150485866255372320796) (lf 116558702747780) (lf 116558702747780)) (node (lf 12684992669) (lf 14227947604) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 101166210834470) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 7305649324896429572116) (lf 3522857) (lf 3522857))) (node (node (lf 2080595991) (lf 15301640232) (lf 2080595991) (lf 2080595991)) (node (lf 125907571875973) (lf 1026930672914841672) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500754985) (lf 7010429355525432049672) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359067) (lf 7969741119849947774998) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 94563100622859) (lf 855774094523088932) (lf 11074117765)) (node (lf 783720904639398026) (lf 8043681230626878980140) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 9372063008604333998182) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 972852292208951304) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433759) (lf 981870486713860124) (lf 107764488208452) (lf 1433759)) (node (lf 864788446912544912) (lf 8043735279319965663286) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401685) (lf 134702523662358) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 882782498147827724) (lf 3178761) (lf 3178761))) (node (node (lf 5972959255) (lf 9371900838335818137628) (lf 5972959255) (lf 5972959255)) (node (lf 1144019871287656622) (lf 136354743648356) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7181492323) (lf 134703463465030) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 855785094202769428) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 109956934729768) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 981901273039798348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742765) (lf 675614716265152520) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 891795194960723990) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2751602697) (lf 704523) (lf 792724800862027814) (lf 2751602697)) (node (lf 95119232770189) (lf 954857686116761644) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010118275088) (lf 1130507969201946632) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 136905708437720) (lf 666609716033650700) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11879456909) (lf 100066027552796) (lf 7969876249829001691198) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 9150611981338590085174) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 138001058578458) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 675621314945531924) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 1116978477548781596) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624304816) (lf 1026926274868248640) (lf 106115624304816) (lf 106115624304816)) (node (lf 130307497681093) (lf 1130534361105285182) (lf 130307497681093) (lf 130307497681093)) (node (lf 3522881) (lf 7969876226739257507860) (lf 3522881) (lf 3522881))) (node (node (lf 3020234789) (lf 1035944469373550632) (lf 3020234789) (lf 3020234789)) (node (lf 57730333745223) (lf 125351439925324) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 909801896485847048) (lf 16040911055) (lf 16040911055)) (node (lf 3424633) (lf 855785094605422618) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 882795691481792544) (lf 90117)) (node (lf 6778298373) (lf 125351037157416) (lf 6778298373) (lf 6778298373)) (node (lf 44535120437257) (lf 139646433312844) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712428351662) (lf 6493992579054663139336) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 79174032212100) (lf 15301959780) (lf 101166210482214) (lf 79174032212100)) (node (lf 103915460010125) (lf 1116987273641639980) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 137997836746760) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 675616912067182604) (lf 1040507) (lf 1040507))) (node (node (lf 1812111379) (lf 819740899860201500) (lf 972881979022901310) (lf 1812111379)) (node (lf 101717107957911) (lf 116561118134336) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 1130525562596212762) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 828747003763834900) (lf 3490073) (lf 3490073))) (node (node (lf 981871590655615114) (lf 864785690750451752) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033730115) (lf 9371900858127027437632) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 138001997496390) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 8191264177221939052564) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138823) (lf 85771235426332) (lf 909835981346619424) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 139646433312808) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118760746287240) (lf 9371972926716181774420) (lf 118760746287240) (lf 118760746287240)) (node (lf 679987) (lf 7305676339897124077576) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 1144024265575612488) (lf 855785095679164458) (lf 42334217805837)) (node (lf 4228243495) (lf 12214435894) (lf 4228243495) (lf 4228243495)) (node (lf 12544200349672429731860) (lf 1130507969470382092) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1941693) (lf 747674506507845644) (lf 1941693) (lf 1941693))) (node (node (lf 237589) (lf 7822284264148849655836) (lf 118754235842640) (lf 237589)) (node (lf 9076653869361651826838) (lf 704588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853149) (lf 16442523680) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 909808493555613716) (lf 3227941) (lf 3227941))) (node (node (lf 846763051944411276) (lf 981884780365135912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042054213) (lf 1035937872303718472) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 7231754255613330292744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 6493992586751244533782) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 327687) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 57727649128485) (lf 125355869110316) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921869) (lf 1026940568922259546) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 7453367386077380771848) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187979) (lf 126453166194790) (lf 891809490222497840) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 8486403093894271664182) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 1130525562193559572) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 7010555458514021908492) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 1026906483658948636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732696719620923834398) (lf 15435874390) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1144036915530023070) (lf 134702523826218) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326251) (lf 738671709728833556) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 900825483422728232) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 8412697192288196706376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 7969660047360073564168) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 900819990092513334) (lf 882795692287361060) (lf 7231862348606289805445)) (node (lf 1417261) (lf 9371846803936382615596) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 5682263784414951669772) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 1144000075715117084) (lf 1071965575314260038) (lf 1140957193)) (node (lf 12282388643) (lf 9371900852629469298742) (lf 12282388643) (lf 12282388643)) (node (lf 5973385289) (lf 137998776270870) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 76972793921548) (lf 3178765) (lf 3178765))) (node (node (lf 5972959241) (lf 1116978477548617756) (lf 5972959241) (lf 5972959241)) (node (lf 1581121) (lf 16643981418) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 134704671424600) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 972878684514615316) (lf 3359031) (lf 3359031))) (node (node (lf 6644097059) (lf 116553870311464) (lf 6644097059) (lf 6644097059)) (node (lf 1035937878814244998) (lf 1144030862041055308) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941677) (lf 6125012661583527231496) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 972859989864153110) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 101166210138144) (lf 155659)) (node (lf 94569074278532) (lf 139646433148968) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 1035944469373567060) (lf 57730333810761) (lf 57730333810761)) (node (lf 15973843120) (lf 7969732104954111623176) (lf 15973843120) (lf 15973843120))) (node (node (lf 109960827576452) (lf 868363) (lf 1071957877524906022) (lf 109960827576452)) (node (lf 8707655931444491223180) (lf 981879283881033772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 137997836943368) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 7231799293808627335180) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 9150404801462079504412) (lf 7969885260326791331908) (lf 10403094675)) (node (lf 101717107859607) (lf 12885770304) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 137999715434528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 7453178241490100633620) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 94563771711528) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 105560230510656) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 138002265931850) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 972858890352525332) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 900805692213133319) (lf 118754235842592) (lf 1204363)) (node (lf 819750800901554310) (lf 7822239236948668891180) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 1035947767908483158) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007267) (lf 855785093397463048) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017453136398098442) (lf 125353654517836) (lf 855785096081817648) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 1130534357749841932) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 882782497342226444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670547) (lf 900805692481929244) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 868428) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 138001058660388) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 81370840039444) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 1144014369366392872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 954873077937373256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108012517094375590) (lf 5682263782215928414216) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473749) (lf 7969732112650693017622) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 9328754728) (lf 855785095276511268) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 139649520484396) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388872717) (lf 1117012562409242714) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 7453376393276635529224) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 819740897712603164) (lf 909831590682116158) (lf 1695889)) (node (lf 106114751783085) (lf 954863182198439990) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 1130488178931875862) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 101164465651724) (lf 3252619) (lf 3252619))) (node (node (lf 100065692762246) (lf 1144000075715411996) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691372703) (lf 125358956118106) (lf 106115691372703) (lf 106115691372703)) (node (lf 1818844) (lf 138000118448170) (lf 1818844) (lf 1818844)) (node (lf 3178801) (lf 7969741118750436147220) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 981890277923356712) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 9150611991234194735176) (lf 47833655337027) (lf 47833655337027)) (node (lf 59930564976683) (lf 675614713043927048) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 855766397941694486) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 13422878792) (lf 891802893152731172) (lf 581639)) (node (lf 26941055082509) (lf 94565114150956) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1103472077786349576) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 12348883024) (lf 2214731785)) (node (lf 20669939732) (lf 100062672371766) (lf 20669939732) (lf 20669939732)) (node (lf 16711885013) (lf 137998776467478) (lf 16711885013) (lf 16711885013)) (node (lf 3293453) (lf 6051207677487115059220) (lf 3293453) (lf 3293453))) (node (node (lf 1261056276323008520) (lf 981870487788011548) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 175926222913568) (lf 900825484362317888) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 1103489673596534846) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211583) (lf 7305766418486741418004) (lf 3211583) (lf 3211583))) (node (node (lf 15235063971) (lf 126450682921000) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 7114244172) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833871) (lf 693629114774667272) (lf 61030076833871) (lf 61030076833871)) (node (lf 3342703) (lf 855768595756744730) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 108863999754272) (lf 548883)) (node (lf 1026915284114751620) (lf 1117012562409111592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527523827993837576) (lf 8412697198885266473044) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 974947) (lf 6494001586253917896712) (lf 974947) (lf 974947))) (node (node (lf 352267) (lf 900825483422728203) (lf 855775195645329446) (lf 352267)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1130484879725854732) (lf 1744981) (lf 1744981)) (node (lf 208915397443676) (lf 6272586616372495335436) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013723795) (lf 10469687324) (lf 972885278631592004) (lf 12013723795)) (node (lf 100617327796375) (lf 13422477384) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 16443179040) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 738671705165398036) (lf 3391773) (lf 3391773))) (node (node (lf 51129505521677) (lf 94565113888808) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235342531) (lf 8486484164185122619456) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 138003608223824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 747680004065984534) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 954848891969896476) (lf 7010510435711887654948) (lf 1597587)) (node (lf 8486322024707295297670) (lf 819749697295401004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1035953265466703958) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 101164197216264) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 981901276328181844) (lf 7305766433879904206896) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 864791189785149494) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 693635714730115092) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204310388959) (lf 972854491231813644) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 116558702747794) (lf 8412616103305648078876) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644571321) (lf 119860995244116) (lf 16644571321) (lf 16644571321)) (node (lf 12913148743045081579550) (lf 137999715794980) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375401) (lf 828752501322055700) (lf 3375401) (lf 3375401))) (node (node (lf 2214846487) (lf 14227767336) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 954873079279550536) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273498697) (lf 6272559592575707807752) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 7231871356900223533078) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074084997) (lf 11543085063) (lf 101166076461092) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 900814488574951468) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 1117018059967381604) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 8781541966586139164680) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 85767007567900) (lf 1071961177267748926) (lf 1302663)) (node (lf 12953460909) (lf 100062672289846) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215052822) (lf 1130494776001740822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 1543675913) (lf 8486457122796149047324) (lf 1543675913) (lf 1543675913)) (node (lf 140200551833775) (lf 139652607492186) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 1130507971886301232) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 765693307493105684) (lf 3309873) (lf 3309873))) (node (node (lf 2214846493) (lf 1144019866924613672) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 9371981927318366765128) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 7231799291609604079624) (lf 1941613) (lf 1941613)) (node (lf 3539301) (lf 7453367393773962166294) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 1138764) (lf 828755801064947750) (lf 1630343)) (node (lf 97318390292645) (lf 8043735273822407524396) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 1130500272620437512) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161176) (lf 7231790286609372577804) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436088337) (lf 8486276978811053899804) (lf 7305793463174249873470) (lf 5436088337)) (node (lf 34638307680295) (lf 8486484158687564480566) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 1130494776270176282) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 7305586274501646270484) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033204142090) (lf 9371972895929856196636) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106115557171377) (lf 9150485886046581620800) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134550210374361710628) (lf 138001460625470) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3350935) (lf 855765300040679444) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 116554004594728) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 1035947767908483148) (lf 48933703852103) (lf 48933703852103)) (node (lf 13503516619794991923246) (lf 101164196823048) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3252619) (lf 972862187813208090) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 12348882976) (lf 1138821)) (node (lf 56628540153895) (lf 1117018059967332392) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 9371927890719907987540) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007699) (lf 7969741112153366380552) (lf 1007699) (lf 1007699))) (node (node (lf 1400971) (lf 109960491614280) (lf 909818391173873702) (lf 1400971)) (node (lf 7449485359) (lf 1144008871808679980) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076821) (lf 1130494775330652172) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 7305604284502109274124) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 10469851164) (lf 108858631127110) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 13422641224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 138002265882656) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 101165002129428) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 900819985864507432) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 954873077803089992) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526567) (lf 5682227753418909384712) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 82468741054486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 1026906486276390940) (lf 828755800930730020) (lf 872488965)) (node (lf 26940786663433) (lf 11543347244) (lf 26940786663433) (lf 26940786663433)) (node (lf 119860593516682) (lf 1117019159478976598) (lf 119860593516682) (lf 119860593516682)) (node (lf 2056371) (lf 7453340364479616499720) (lf 2056371) (lf 2056371))) (node (node (lf 774704907278172292) (lf 126453166162006) (lf 7305793455477668479024) (lf 774704907278172292)) (node (lf 16040583343) (lf 900819986133090358) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 1103472078591655956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443678910) (lf 828753600296828940) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1237015) (lf 9371846795140289593372) (lf 1237015) (lf 1237015)) (node (lf 105565801250972) (lf 136353669906516) (lf 105565801250972) (lf 105565801250972)) (node (lf 14967070879) (lf 138001058676774) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 7453223277486374420500) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 15435874344) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1035937872303800392) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273269289) (lf 7231790284410349322248) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391835) (lf 7010555464011580047382) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 94567328743468) (lf 7969849213937586257956) (lf 13221601413)) (node (lf 783720904639398026) (lf 8412616112101741101100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1144050653250650218) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 74773770665992) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 1026906483658653724) (lf 972885284000301124) (lf 1695903)) (node (lf 1466419) (lf 8412670160794827784246) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 138001058545686) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 882782499758440460) (lf 3211529) (lf 3211529))) (node (node (lf 5972877321) (lf 981870486714236956) (lf 5972877321) (lf 5972877321)) (node (lf 1144019871287656606) (lf 139653278580836) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15504023779) (lf 138001998348358) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 882806691967041556) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 1026930672914726952) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1026937269984591948) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315693645) (lf 7969669054559328321544) (lf 7315693645) (lf 7315693645)) (node (lf 3228009) (lf 7969885235038023893014) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4899086345) (lf 1138774) (lf 855785095410728998) (lf 4899086345)) (node (lf 103915728511141) (lf 981879282807259180) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1103489669972656136) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 7969660049559096819724) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 11879456905) (lf 7084369465202851627036) (lf 8191237178713918963774) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 9371972910223507357750) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1130507970409906202) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 6051225691885624573972) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 1144000075715657756) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 1035933474257207360) (lf 106115624272048) (lf 106115624272048)) (node (lf 125909316706469) (lf 1130514570298343492) (lf 125909316706469) (lf 125909316706469)) (node (lf 3547567) (lf 882786897804951572) (lf 3547567) (lf 3547567))) (node (node (lf 55528357437477) (lf 116555346772008) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 1117018059967332428) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 74772159660040) (lf 16040911023) (lf 16040911023)) (node (lf 3449251) (lf 7969885237237047148570) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 972867685371379744) (lf 155653)) (node (lf 88255274378863047984037892) (lf 126450683002920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 1144050653250650188) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960177) (lf 828752500516749320) (lf 16040960177) (lf 16040960177))) (node (node (lf 900799099506311300) (lf 15435874315) (lf 972878685722574886) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1144008871808516140) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 1130522262853320712) (lf 5839151171) (lf 5839151171)) (node (lf 1007723) (lf 6124994649384040972300) (lf 1007723) (lf 1007723))) (node (node (lf 1812127763) (lf 8412535038512355262492) (lf 104460584615998) (lf 1812127763)) (node (lf 105015777091751) (lf 119859653066816) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 137999044902938) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522841) (lf 7010456383720266088468) (lf 3522841) (lf 3522841))) (node (node (lf 981870491076804746) (lf 900814488306286632) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 981890277923536960) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 1130525565549002822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 8781559987581718446100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 819740903416971292) (lf 108857020432416) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9371981933915436531796) (lf 1663051) (lf 1663051)) (node (lf 13651140118577370775602) (lf 765686710423339016) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 80999653353768227677749252) (lf 116557561364556) (lf 101166479114282) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 12544182333624451366932) (lf 1130512367516958732) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1810621) (lf 765688905285763084) (lf 1810621) (lf 1810621))) (node (node (lf 5704491029) (lf 864776896133988380) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 14630469708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810645) (lf 16845176864) (lf 1810645) (lf 1810645)) (node (lf 3309861) (lf 81369229426708) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 1026920777309929512) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 109958276939848) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 7453115184498247565320) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375445) (lf 828752501456273430) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 1105960) (lf 7453277329477995986980) (lf 2483134469)) (node (lf 57727112224777) (lf 126455380754476) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 9150612001129799385178) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 882780299124572168) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 1117019160754192486) (lf 96764003221552) (lf 1187975)) (node (lf 11215841098488869093392) (lf 900819988146356278) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 134700107366420) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 855785093665898508) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 1035913683047907356) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251527134608588390430) (lf 868438) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967087321) (lf 1130507971483648042) (lf 14967087321) (lf 14967087321)) (node (lf 3375405) (lf 828753600833699860) (lf 3375405) (lf 3375405))) (node (node (lf 10671579287) (lf 105558217064488) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 8486484168583169130568) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282128667113555558440) (lf 8191020976244990836744) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342687) (lf 101165136936982) (lf 3342687) (lf 3342687)))) (node (node (node (lf 73735) (lf 1035927979182309430) (lf 882795693897973796) (lf 73735)) (node (lf 26941055131685) (lf 954857684640301100) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1130485978969063432) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 666609712812425228) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 6715389547731715719196) (lf 111063023091786) (lf 2214731789)) (node (lf 12282388627) (lf 981884780365398070) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 1130522263792844822) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 972854492306014220) (lf 3195149) (lf 3195149))) (node (node (lf 1261056276323024916) (lf 1144000075715493916) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356162593) (lf 17046683754) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 138003206307928) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408183) (lf 999900282278887444) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 5771984936) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 119852807929932) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 828747002958528520) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 747682203089240090) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3441021) (lf 972868784883023904) (lf 286731)) (node (lf 125355869642914) (lf 1026940568519524392) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 116555346788436) (lf 48933703852041) (lf 48933703852041)) (node (lf 1949872) (lf 738665112659066888) (lf 1949872) (lf 1949872))) (node (node (lf 1138699) (lf 1138794) (lf 7231979452087373643814) (lf 1138699)) (node (lf 8707709976289488486540) (lf 9150566939844758159404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 1130534357481406472) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 7453160222693544607756) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 109961632350236) (lf 891820485338775620) (lf 12013707411)) (node (lf 135802102669479) (lf 136352327729216) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224362949183415074970) (lf 137999849668640) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 693635711844433940) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 981879282806915112) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 1116998268757917760) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 1130525565817438282) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 999880488116797460) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 900805696441352220) (lf 130849266532384) (lf 1335435)) (node (lf 1035923583015338118) (lf 819749695953223724) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 119853881704534) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 882806691161735176) (lf 2007219) (lf 2007219))) (node (node (lf 86321394720901) (lf 7114162187) (lf 972878686393663536) (lf 86321394720901)) (node (lf 12819243183) (lf 12214681654) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 1103464382010146836) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 891789696731185164) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108525670533) (lf 7822320292945868685340) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 16643981388) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909938767) (lf 1130507971080994852) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260711) (lf 6125057704176870785044) (lf 3260711) (lf 3260711))) (node (node (lf 990895282651824268) (lf 12885426216) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681115941660810297348) (lf 8043735289215570313288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 666607513789169672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490133) (lf 738672809240461334) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 125351036780555) (lf 909828290805055524) (lf 4630814725)) (node (lf 1400875) (lf 864785692227010604) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1144034160576118874) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523817079) (lf 891787498379329544) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 10469310492) (lf 104465953325118) (lf 1302667)) (node (lf 11879702701) (lf 100061330112566) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 137998775877654) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 999900281742016524) (lf 3293443) (lf 3293443))) (node (node (lf 100066162565254) (lf 954848888681562140) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200686117047) (lf 126458467762266) (lf 140200686117047) (lf 140200686117047)) (node (lf 1818840) (lf 1130525563669954602) (lf 1818840) (lf 1818840)) (node (lf 3211569) (lf 8781397857995132813332) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 1026926274868150312) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 9371972920119112007752) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 6051207670890045292552) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 7969849206241004863510) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 13422362635) (lf 909817290051633188) (lf 1122439)) (node (lf 59926672416805) (lf 1116987273641558060) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 1130493675550572552) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 774704903586414620) (lf 118759604682840) (lf 3288473609)) (node (lf 169328146415636) (lf 1116992771199778870) (lf 169328146415636) (lf 169328146415636)) (node (lf 136903762026697) (lf 1130534358420930582) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326221) (lf 6124994653782087483412) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 9150566931048665137180) (lf 1269787) (lf 1269787)) (node (lf 106115691421881) (lf 8412616123096857378880) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930162274341) (lf 1130511271360757822) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 7453340371076686266388) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 7114162216) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 136347495612492) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833839) (lf 738665108095631368) (lf 61030076833839) (lf 61030076833839)) (node (lf 3482023) (lf 882790193923620890) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548899) (lf 3359103) (lf 12348686368) (lf 548899)) (node (lf 125355869642884) (lf 1144034160575987752) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125765) (lf 8486484175180238897236) (lf 119310502125765) (lf 119310502125765)) (node (lf 974931) (lf 828753600028393480) (lf 974931) (lf 974931))) (node (node (lf 614411) (lf 1035933476740448320) (lf 7969876236634862157862) (lf 614411)) (node (lf 3288719403) (lf 9371972904725949218860) (lf 3288719403) (lf 3288719403)) (node (lf 51132995625029) (lf 1130485979237498892) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056429) (lf 828747003226963980) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 119857237147676) (lf 909835983359918150) (lf 14161207443)) (node (lf 105015642742935) (lf 119860189937736) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869901) (lf 16845832224) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 747678904554356756) (lf 3490077) (lf 3490077))) (node (node (lf 10477894764999764770828) (lf 1116987273641295912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 9371927879724791709760) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 16845176912) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342667) (lf 101165136347158) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 954848892238331932) (lf 7453232293481722200100) (lf 1597603)) (node (lf 26940786663461) (lf 9371765739143089799212) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 125351439925334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 972878683709308936) (lf 2023603) (lf 2023603))) (node (node (lf 702640716170477700) (lf 1026937272601968724) (lf 855780691592855600) (lf 702640716170477700)) (node (lf 16040452267) (lf 8043645207327418089526) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 1130488178797658132) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310257855) (lf 6493992581253686394892) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 116558232961156) (lf 8486403079600620503068) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 125358553464916) (lf 12953559213) (lf 12953559213)) (node (lf 105785658223678075989245982) (lf 1130496976098770982) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408169) (lf 7010501419716539875348) (lf 3408169) (lf 3408169))) (node (node (lf 4228128799) (lf 704552) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 9150539933640156676168) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 6493920521460625080328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424599) (lf 7305658333195195957270) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 7231979450987862016036) (lf 13221568645)) (node (lf 10994736874783114616842) (lf 7822320301741961707564) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6376005711) (lf 1144039658134257764) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 909801896888844296) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 954848888546983964) (lf 891820490707484740) (lf 1433735)) (node (lf 11879686289) (lf 1144014369366573110) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1130496975025029142) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 855760901994168332) (lf 3514795) (lf 3514795))) (node (node (lf 5972877333) (lf 954848890023739420) (lf 5972877333) (lf 5972877333)) (node (lf 140200551833759) (lf 126459138850916) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 134702926594110) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 7010555462912068419604) (lf 3326257) (lf 3326257))) (node (node (lf 4362346525) (lf 109956263641128) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 1117002666804592712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742821) (lf 7305586267904576503816) (lf 7315742821) (lf 7315742821)) (node (lf 3359079) (lf 882787995705966614) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 828759099599880230) (lf 1122313)) (node (lf 103915728511147) (lf 8412670155297269645356) (lf 103915728511147) (lf 103915728511147)) (node (lf 1513254010252525584) (lf 134702523547656) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 206716307046488) (lf 7305577262904345001996) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5436219409) (lf 774704904928591900) (lf 7453367415764194721854) (lf 5436219409)) (node (lf 34638307581975) (lf 9150566945342316298294) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189259) (lf 1130496975293464602) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260687) (lf 675621313334919188) (lf 3260687) (lf 3260687))) (node (node (lf 10404368998033136959498) (lf 9150620974244193681436) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 869299194305118384) (lf 9371846814931498893376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568224772871192612) (lf 1130525565012131902) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 981901273039798312) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 119853881704524) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503584176538181550126) (lf 882780298318970888) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375481) (lf 6493992588950267789338) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 104460584468512) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1144039658134208552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760746303684) (lf 8486529211176512684116) (lf 118760746303684) (lf 118760746303684)) (node (lf 1007667) (lf 8191102041038283653128) (lf 1007667) (lf 1007667))) (node (node (lf 1663115) (lf 981894679258415176) (lf 8781559997477323096102) (lf 1663115)) (node (lf 3154468903) (lf 9372062976718496792620) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1130496974353940492) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 7453178237092054122508) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 136349911810076) (lf 972886378143219782) (lf 1220629)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 16844980256) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 855765297221861396) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 100060658843688) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042021443) (lf 109956934762568) (lf 55531042021443) (lf 55531042021443)) (node (lf 127008828350631) (lf 630578716770140168) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 972859988789952534) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 1035913685531148316) (lf 7010528450110397169700) (lf 1409359877)) (node (lf 57727649128487) (lf 116559775957036) (lf 57727649128487) (lf 57727649128487)) (node (lf 119860392116362) (lf 1144040757645852758) (lf 119860392116362) (lf 119860392116362)) (node (lf 1859795) (lf 855758701360300040) (lf 1859795) (lf 1859795))) (node (node (lf 385035) (lf 136348770959446) (lf 882802289357127728) (lf 385035)) (node (lf 1450033) (lf 7822320307239519846454) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 134702523645972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443547838) (lf 7010510422517748121612) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5838659603) (lf 954848888547278876) (lf 5838659603) (lf 5838659603)) (node (lf 1564735) (lf 139652204838996) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 1130507971215212582) (lf 17114587343) (lf 17114587343)) (node (lf 3244331) (lf 738671708118220820) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 868392) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404162) (lf 109958277021768) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500738633) (lf 7305577260705321746440) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 855785094336987158) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 1026915282100977708) (lf 8191210142822503530532) (lf 11074183301)) (node (lf 95669055742090) (lf 8486403088396713525292) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 1130480481410842632) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 972852293282758664) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 1035913683047612444) (lf 107764488405060) (lf 1695919)) (node (lf 450611) (lf 8486457137089800208438) (lf 450611) (lf 450611)) (node (lf 5973401673) (lf 1130507970141470742) (lf 5973401673) (lf 5973401673)) (node (lf 3227913) (lf 891789697402585100) (lf 3227913) (lf 3227913))) (node (node (lf 2214764553) (lf 1026906483659030556) (lf 2214764553) (lf 2214764553)) (node (lf 1144019871287591070) (lf 15435907174) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789635) (lf 138002266783818) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 891813891221798932) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 1035937872303685672) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 1035944469373550668) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693613) (lf 675614717875765256) (lf 7315693613) (lf 7315693613)) (node (lf 3309929) (lf 891795196571336726) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4899282953) (lf 14630871130) (lf 882806693175001126) (lf 4899282953)) (node (lf 97318390243469) (lf 1026915279752052780) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1130511267736879112) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 8191020978444014092300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 96766755176584) (lf 7379517370382741323804) (lf 882809987549134910) (lf 96766755176584)) (node (lf 11437512780695877238806) (lf 9371981917422762115126) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961290) (lf 1130512368456482842) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277079) (lf 6125012668180596998164) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 9372062967922403770396) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115490054320) (lf 954868679890862144) (lf 106115490054320) (lf 106115490054320)) (node (lf 130307497435301) (lf 134703328395332) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 891794095449096212) (lf 3195205) (lf 3195205))) (node (node (lf 6778331173) (lf 1117009263874179112) (lf 6778331173) (lf 6778331173)) (node (lf 57729259986953) (lf 1144039658134208588) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718415) (lf 972852292208558088) (lf 17114718415) (lf 17114718415)) (node (lf 3473785) (lf 747687700647411744) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 90166933094432) (lf 286725)) (node (lf 125905692565667) (lf 7114244136) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 981901273039814740) (lf 48933166948361) (lf 48933166948361)) (node (lf 1949932) (lf 7231862342004387381256) (lf 1949932) (lf 1949932))) (node (node (lf 109960357789828) (lf 15436177510) (lf 999900283486847014) (lf 109960357789828)) (node (lf 6936768500368374268044) (lf 8412697176895033917484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 1130525561388253192) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 828744804203675660) (lf 1007707) (lf 1007707))) (node (node (lf 3422773267) (lf 8486322014807327686684) (lf 972881980096708670) (lf 3422773267)) (node (lf 105015777091735) (lf 125357211287616) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 1130534358689366042) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 7231817312605183361044) (lf 3162395) (lf 3162395))) (node (node (lf 981871590588432522) (lf 94563100622888) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277955) (lf 1026926274868330560) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 138001997692998) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227975) (lf 999880487445594132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 10469212171) (lf 972886377069330464) (lf 1335431)) (node (lf 127005875298467) (lf 7379517379178834346028) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 1144030862041235540) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023669) (lf 828759097586614280) (lf 2023669) (lf 2023669))) (node (node (lf 81000833945388945089052676) (lf 119856096297036) (lf 891806191687614506) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 119858981978166) (lf 7449600047) (lf 7449600047)) (node (lf 12544200348022960848916) (lf 137998105182220) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1126034063100707004) (lf 101164465258508) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 696341) (lf 8043645193033766928412) (lf 696341) (lf 696341)) (node (lf 136902151184567) (lf 15301640268) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810589) (lf 138004682096672) (lf 1810589) (lf 1810589)) (node (lf 3162407) (lf 972858889278324756) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873428) (lf 100062672109608) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042021381) (lf 1117002666804346952) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 630578719991365640) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391829) (lf 7010501420816051503126) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 1138728) (lf 792723699739787300) (lf 4630618117)) (node (lf 57727649128457) (lf 11543593004) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132458688525) (lf 1035947768177016922) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007269) (lf 7969876220142187741192) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 136348770959466) (lf 882809992917844030) (lf 1302673)) (node (lf 11215908654132681342992) (lf 9150485880549023481910) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 137998642249748) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 882806691430170636) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 85769021128732) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732696719070564040734) (lf 16643981398) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14899970264) (lf 1130512369530224682) (lf 14899970264) (lf 14899970264)) (node (lf 3440941) (lf 7010510426915794632724) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 954868679756480552) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276696404100) (lf 8486529204579442917448) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13282196222757367775272) (lf 666607518621007880) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3514795) (lf 7231979443291280621590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 12886007872) (lf 891802891542118436) (lf 188423)) (node (lf 26941055131661) (lf 981879282807177260) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1130488177992351752) (lf 14966972619) (lf 14966972619)) (node (lf 17114783975) (lf 6051198665889813790732) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 7379472334386467536924) (lf 111063023288394) (lf 3288473613)) (node (lf 100067571941522) (lf 1026920777310191670) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901705) (lf 1130525562327777302) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 5682272796012252938260) (lf 3244301) (lf 3244301))) (node (node (lf 1261056275651919880) (lf 8412697168098940895260) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926223028272) (lf 139654620758136) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 16443179112) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 101165002719252) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 119852807847976) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 125351037157452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 7010456377123196321800) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 765696601867157530) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 91266444738592) (lf 548875)) (node (lf 1026915284114751620) (lf 1035947767908483112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1117009263874195540) (lf 57729796874249) (lf 57729796874249)) (node (lf 1933488) (lf 8781388844198808289288) (lf 1933488) (lf 1933488))) (node (node (lf 106507) (lf 16643981323) (lf 855775194034716710) (lf 106507)) (node (lf 8707709974640019669132) (lf 8486529189186280128556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 1103463281961631756) (lf 14698569875) (lf 14698569875)) (node (lf 1007709) (lf 675616915288408076) (lf 1007709) (lf 1007709))) (node (node (lf 14161191059) (lf 10469605404) (lf 972885277557784644) (lf 14161191059)) (node (lf 105015642841255) (lf 13422395464) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956382669815962) (lf 138000118136864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 7969687075554907602964) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 1026915279751708712) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1144019866924793920) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 138002266128458) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 6125012669280108625942) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 900805696709787676) (lf 6494001601647080685604) (lf 1597579)) (node (lf 1035927981061849222) (lf 8043600165833586163756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1117012562409111638) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 891813890416492552) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 9329000524) (lf 101166881767472) (lf 95118293082253)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 675621316220600340) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529086) (lf 909804095509102604) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85771907383428) (lf 900805693153017884) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513974) (lf 17046683724) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451415) (lf 1130512369127571492) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 6272631656766815633428) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 13422362664) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 8412670170690432434248) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870067985174806694) (lf 6051198663690790535176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 828753600967917590) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 972878685588357156) (lf 9463472261)) (node (lf 58826892337187) (lf 8412580083304722071596) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695823) (lf 9150621013826612281444) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7969885227341442498568) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 864776894657396764) (lf 972881985465417790) (lf 1433739)) (node (lf 12953460911) (lf 981884780365316150) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 1103472078725873686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 101164465848332) (lf 3318163) (lf 3318163))) (node (node (lf 819742003734659206) (lf 8043735265026314502172) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117039) (lf 14630600794) (lf 140200686117039) (lf 140200686117039)) (node (lf 1802456) (lf 138000118644778) (lf 1802456) (lf 1802456)) (node (lf 3244337) (lf 6494019607249497178132) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 1035933474257109032) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1035937872572366920) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133265261609034) (lf 6124994647185017716744) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 855766399552307222) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 13422911560) (lf 90166933454884) (lf 1237127)) (node (lf 11068532857727317475340) (lf 1144008871808434220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040845519) (lf 1130494775062216712) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264484952) (lf 828743704692031500) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957257) (lf 8043555121041219354652) (lf 122058139566174) (lf 5435957257)) (node (lf 20669825044) (lf 1144014369366655030) (lf 20669825044) (lf 20669825044)) (node (lf 16711885001) (lf 137999044313114) (lf 16711885001) (lf 16711885001)) (node (lf 3162383) (lf 828744804740546580) (lf 3162383) (lf 3162383))) (node (node (lf 10404098780955983101962) (lf 1026906484061798428) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691421873) (lf 8486403099391829803072) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134568226422340206660) (lf 1130512370872401982) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3277119) (lf 855765298430066708) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 136347495530536) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 139646433149004) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438324303) (lf 747672307484590088) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359091) (lf 891797393312579610) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 118759604551712) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035953265466703912) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 981901274113589332) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 7305658325498614562824) (lf 974899) (lf 974899))) (node (node (lf 1155211) (lf 109960491532360) (lf 7453376409769309945894) (lf 1155211)) (node (lf 3288719399) (lf 1035922479409578028) (lf 3288719399) (lf 3288719399)) (node (lf 51132995624981) (lf 1130488178260787212) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056413) (lf 7010456379322219577356) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 125354795368476) (lf 8781560015069509140550) (lf 12013756563)) (node (lf 135802505322647) (lf 125357748158536) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869853) (lf 138001460477984) (lf 6241869853) (lf 6241869853)) (node (lf 3178785) (lf 765693303332274196) (lf 3178785) (lf 3178785))) (node (node (lf 10478164982626875818004) (lf 1144008871808172072) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 8486529200181396406336) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 1130534363252768862) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457357) (lf 882787994900365334) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 85771235803164) (lf 747687705076613156) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 1144039658134208598) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056419) (lf 999900281473581064) (lf 2056419) (lf 2056419))) (node (node (lf 774698310208405636) (lf 116557561544788) (lf 7969849220534656024624) (lf 774698310208405636)) (node (lf 12819226791) (lf 8486367065097252634678) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 134700106776596) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773386943) (lf 828752500785184780) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954848892909928580) (lf 900805694495195164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559197) (lf 126458065109076) (lf 12953559197) (lf 12953559197)) (node (lf 14967070927) (lf 134702523793446) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 7231862348601457147924) (lf 3457321) (lf 3457321))) (node (node (lf 6375612447) (lf 14630469672) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 9371900862525073948744) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755017) (lf 828743704423596040) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 747680006884605974) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000375941) (lf 11543863340) (lf 7305766427282834440228) (lf 10000375941)) (node (lf 10994736874783047434250) (lf 900814489246040108) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449747535) (lf 1144040757645885542) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 909801898499457032) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 85767678656540) (lf 909834889216999492) (lf 1695879)) (node (lf 12953460881) (lf 954863182332723254) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 1130500273559961622) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 7305793435686459179020) (lf 3383707) (lf 3383707))) (node (node (lf 2214780937) (lf 9150539909450900865052) (lf 2214780937) (lf 2214780937)) (node (lf 864796144030826654) (lf 15301689444) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806339) (lf 138001461477438) (lf 6778806339) (lf 6778806339)) (node (lf 3375413) (lf 7969786154746709934100) (lf 3375413) (lf 3375413))) (node (node (lf 10625612834976808796176) (lf 954873077803057192) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 116554004594764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742797) (lf 7453160220494521352200) (lf 7315742797) (lf 7315742797)) (node (lf 3408231) (lf 7453376400973216923670) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4899020805) (lf 14228217940) (lf 7010555472807673069606) (lf 4899020805)) (node (lf 97318390292621) (lf 8486457131592242069548) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252492816) (lf 138001058430984) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 136905775325369) (lf 7453151215494289850380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731940489) (lf 9371720694350722990108) (lf 882809985938522174) (lf 9731940489)) (node (lf 65425170161703) (lf 9371927874227233570870) (lf 65425170161703) (lf 65425170161703)) (node (lf 51133398212635) (lf 1130500273828397082) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 7969669061156398088212) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 9371981903129110954012) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624304824) (lf 105558888251456) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134568226422339960868) (lf 138001460822078) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3440961) (lf 882786896194338836) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 1026937269984591912) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 1117012562409111628) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 891787497707929608) (lf 17114718439) (lf 17114718439)) (node (lf 3408249) (lf 828753601236353050) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 891820483057057824) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1117019159478976552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514207752328) (lf 1026937270387376212) (lf 110514207752328) (lf 110514207752328)) (node (lf 811091) (lf 747672311913824264) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 1035937874518523976) (lf 972868784883367974) (lf 1155085)) (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (node (lf 51132995510293) (lf 134702523580428) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 693631313797922828) (lf 2007229) (lf 2007229))) (node (node (lf 5704425491) (lf 139648446742556) (lf 1071965570348154950) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 139651399532616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810651) (lf 138003205521440) (lf 1810651) (lf 1810651)) (node (lf 3293473) (lf 882786895388737556) (lf 3293473) (lf 3293473))) (node (node (lf 103914386186381) (lf 954863182198259752) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 981894675969966152) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 6051162634893771505672) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260753) (lf 82470351667222) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 85771235967004) (lf 828759099465662500) (lf 2483101701)) (node (lf 57727112241161) (lf 11543429164) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982089117834) (lf 136347495776342) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 855758702970912776) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 1026940571136852058) (lf 882802290967740464) (lf 647199)) (node (lf 35737416622125) (lf 900819986804178998) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 138001058529300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1148555359906676926) (lf 828755799320117260) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5838725143) (lf 85767678951452) (lf 5838725143) (lf 5838725143)) (node (lf 69823350956087) (lf 14630469718) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587295) (lf 1130514568285077542) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 7969732111551181389844) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 16643981352) (lf 4228112407) (lf 4228112407)) (node (lf 954873085387358340) (lf 1117002666804428872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738601) (lf 7453151213295266594824) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473755) (lf 101165136740374) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 94567328989228) (lf 855774096133701668) (lf 13221666949)) (node (lf 94569476931722) (lf 900814490588217388) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1103463281693196296) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 1071931485487693832) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842271574581133446) (lf 85769020833820) (lf 108863999836230) (lf 7600842271574581133446)) (node (lf 417827) (lf 954863183674900534) (lf 417827) (lf 417827)) (node (lf 8120901719) (lf 1130512368188047382) (lf 8120901719) (lf 8120901719)) (node (lf 3293449) (lf 7969885229540465754124) (lf 3293449) (lf 3293449))) (node (node (lf 5972959253) (lf 1035913683047989276) (lf 5972959253) (lf 5972959253)) (node (lf 9371810785588483047582) (lf 136354877866086) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789603) (lf 16443179088) (lf 15369789603) (lf 15369789603)) (node (lf 3506485) (lf 909828289731313684) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 1117002666804314152) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 116555346772044) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315497005) (lf 8781325793804024987656) (lf 7315497005) (lf 7315497005)) (node (lf 3342697) (lf 909809593470238742) (lf 3342697) (lf 3342697)))) (node (node (node (lf 79791760605864921497911300) (lf 15301640199) (lf 891813892429758502) (lf 79791760605864921497911300)) (node (lf 103915728511117) (lf 1035922479141011500) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1130512367248523272) (lf 6107603027) (lf 6107603027)) (node (lf 136905573990584) (lf 666609717644263436) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1204243) (lf 819740899189112860) (lf 891817185193279550) (lf 1204243)) (node (lf 105015777091763) (lf 109964048269376) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350171) (lf 1130514567479771162) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408153) (lf 6272586620770541846548) (lf 3408153) (lf 3408153))) (node (node (lf 711654513434574986) (lf 819749693805658152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 8412670166292385923136) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 134703328591940) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227973) (lf 891794097059708948) (lf 3227973) (lf 3227973))) (node (node (lf 3020201989) (lf 1144030862041055272) (lf 3020201989) (lf 3020201989)) (node (lf 48933703852101) (lf 1144040757645852748) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114718383) (lf 74773770272776) (lf 17114718383) (lf 17114718383)) (node (lf 3506553) (lf 792723697592205344) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p33334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x347c0ab8c84a29b055c6774d03818e034c91a488980de04240a5414da5324a24665914d1a060734444814ca29b1a2c5a7929322994a7634b854aa5131a5c944810b23aa07242a55289a5321a5c3148639253a12ec275832f25114a7659c91f72532049c658529b88fe139428991cc8dab1b543d651eb855647aa94ccaad02822d1294bc12312354a56344837106b14a4e2978b44a5231934338528f81321a2c0c381830d321a5c018801d0216082c13e81ac8f77202c3dd51ef996a33bc0a8815d1996319c02991eea51b179c30447f98ff61fe2945c6f701814a2666d91f719f120763db87c710391e9e40587a6a50f10fc6b8528584c23512940d28122994a0e2d88b56a5030cfc556527d813249f293fc1c706c149f612f825d006203648ea51f7838a47da8e4c0990d16042c0cd81849973055c0a98cb8902b205c40a91c8a4f733d42e68cfea287450c63351d7a3ae2a3293cc10b241d47c606380cd23e149de15e92758d2a183a939c15118c5480603781cb240148e691c8602a4e3343c92dc15719a947be036830723de020a912d25b199606c4666472d857a48922f8c0690dea1cb406085f10449498e06092170e751b2e3458d492306351a362c0690536030437986cb0e561bbc362874b24c5488604d82b304ba098413181d92441498e344926323f149be3f9872aa4db08d411d8c6ca4d7072c18392688dbb1fcc36e526980de0532933c68b1902460c63f526581821bbc362871703ad498e178835906c60b22919c067018248cc0a152618d16497e04e843aa4bb0ba491bd1c50ce102de04b80b68dcb48dc372525b836606e467752598e7648de91b82c4a4af201437251f3a3e60b1289ec6250d2644f43f746b18dae1ac292ac6d7239102ce02c80b2a4a7201439d5231a4621caa928c069248148f6235923ca49f1bbc40186e2a49b1a6434b804f00a206aa925c78d0da3030436886f8a4931bcc060522f81821bbc37986c50d961b643c3922f00fd491e06083d50de649163f98786a4870764130524183be087a91fc38509920f6291ec68b0d12150a8fbc09923ed48ee8c18d84a473113c3a95237900a1d3291ac05101051bee3f986faa4671bec918c7f30de51d4e06086f7058e1b3e3678752a45f00241ea522d8b9a3382915c091012633d2914c0f501da320a913c2b700e20c14115470d8fce1c328f2c6990d12031c8f252258d2a182a911c68906e20c141ac5221852e01a434480c123ea1bcc1b186cb06b21cac178821ca43f025c05a5207a40e1c9a90ec8050e11486e2338542a4331c2490bc8050de148563458cc98132060a655ccc9031a025c6555213818e0b62908c0f70105483e0e391d4a41b04240a3520b8dfa48263f3872ca40f200c36c4215813608528afc09d22bd4816367872ea407013c0415201860e051a8ffc72f01821b3c37b51f78d1647da10ac2b304b90836106801f042947f620d91e8a3f702648fb51f983be08728fbc111030d47d616191f381821d2c40186ee999306240c5818d199232ac8f8c05701653646345845f08b636266c491831b2147be34491ed818e03241b051eb83ca08aa8f4c06d010d479e25a8134a3cb0df41ae51e38d2a18dc314805300aa16128f0d1330cdd477e34a8606a3bb01cc1c383e2a3b700848ecc0350415475e2978a828daf205436b8807900e1a4a8eac68b23a702640c3435b88d6151a1acc35b01b20d628e8c6890576180c06d835ca39f17dc35d41ef83de07c432146798c8a13b433c51cd8946472e3d686730dab1b543ff51c98c9a46ca8e3c2eb238b1fdc3acc80b0eb1470e3fb86728da71fe4369877706cd470636291bf8f3211ca8dec6650c8a0c9c33d51bb8cb60f3c26651b98cca1914193867ca36f07ac01b51b58cb21ac23b1c8170ec546ce34186b08eb71d6c1b486d30eed46c640a88170ead46be17591638d26458c3ad51ad82820bea8d5c2dd04360be23d4c7fb0f5146a634486610d75469e3af816b0e071b5438151a580fa13746ed51a38c8a198c33d91a186e218323dcc8170f71467e32286788ecf1b4c3b382faa33b13343d287b1902e1ec28cdc7fb0eb5466616b82cf01bd465e0fa82b504b546560a084cea3270cdc3534259856609628c8c2b104b5463e318862b09d619e28c6c659067e0be28c5c47d0941462600e8033077d461e036918581f6020a8c1c09d08ca0e3c21f5181821204ba8bfc9e317c216fc5ed517da2fa39641fa8e4ea2fb45bc72d83f91c9945ee0978031042145e60038001052e087c8bbc2c522eb1c9c401874a8ed3200c3b451738d1245c619a86a6a2df102c1f98e50a2db01cc1ef516b8f1245a63f386fca2cf034406b8036a2cb1a4c3e691638ff620320f5c1e903d6190a8b0c07308ca0f7a8afc467087d4576303860f055e456e23780dea2b3043c248515788a211d28aac06d0105454e08481308cff13bc33f51518c8a19fa8a7c6450cc219f28a6c68916c9452e03680fb010945262388783228f200c3cc51458d2e153a8a1cc8109f2321a8a0c69306ce20244058774a27f1454343842d0bae13f434987b9227b205c403513b856a097289cc6710ae244de3fb87cb90161f2a89ac6930e921fb440751338fea44c640b8814a25f194426f8672a25b04640c0512b8ca619ca894c489091600da893c61705d144960f682b10465) (ReplayFast.packedGroup 6 0xe1414f843f1a9113b666d8d77039613b266dccdb1a2e49d42f892231a29336e66d852b039e354a921c3d524834c243c14cdb87fa036c34480d90c06162403292410396055c66d524181b603343458d7308ee1e743f9878707aa0dfc1c2928699b749d42f88cb903a2488c66d523b8d124bca218c29f002600540ba843104ad48be032922ea413460c6c651758dde03026a9cd75039a055c66e4ceb881e11da66bd22b19ea077c37e4b9589f2030437888050e1205d239ed23b1b191c9e355836509f22e52362c68b0d8a346a2f8c5f125391bf68ff821e8d8b13e42e68b4e8be317c40e68cd30d8a08fc67546c58be2073466981cf19ba333431d862f064a1b1494093050dd632e46658091054603ac0d780db00ca1bf439787c30dee0304217926119c11bf61518689043a0cfc4e046c58be2073466986eb1972332c04881cf19ba0a8c66680eb035e036c06c80650d161a24362821f0b121bf43018cd719da164466f918319c2117406086ef0de2200c40286e30e76482466a85cd04ad1bf63758cb91996024466680eb035e019434c82bd06f22c2c37e8ced0bd645d2375c0d9019a07640ef826119a91b1603285f1039a073c66e8cd3199a03ac36282a30e4e200c3a586eb0592354a375c1cd0be233340758cb91996024466981cf19ba0a8c0d780650e5e1f0c37b80c10e561fcc3b6873d0dd6036c06c868b0c6e18bc344920919aa077c1a182570bde33b430185ab19c6460c2288ce0a41332e40e68ccb0122333407580d9019a0974964826325f63252362c2a3035e490492145f18c7618bc09d815725de4824362833d064a06bc17a82a30be2019497592418e561fcc3b68340a4431a2c22e846125c5344697080c08be332e411f8d05047e08dc11d82f5054606bc06d80d900ca1a240488d1125b64b740ef8ab106821db43b787f30fce1cac2f8822525fa349a362c6c525ad45d6152806501da4b6237ec29701b6036434486030b12087c8ba82c88d8b055c9838d2124124bbc65c8cef25ee1bf43628297053a344468782d304291b1665c8cef012206bc06d80d9019a01943448d1506e2344407686c51a4e180c2c482c90e9e1fcc395821f24824ba2362cd1108c648843628d0ea413055c65c92e5260e48246775307839e345a904d2ef02ae482497bc23f1a4948260ab92e51a420d8c37e8d168fe3202c3f886248dfb0414977815701b20194345868906b20bc437e8d1b09f2482414b829d1a22343c9648c991a3a110c4f3520980ca041437e8d1b08b602440d792eb0e5e1f0c37b92f701811bf60d780db01b203343459183087e346401a84c904c2050c68786fd053a48248fc52e5a5de055c09d8cb90c7618bc19e82f5064a4b949408cef05ea0a8c983530b84c60942983c091260e346468e81af00ca03bc1fb8453228d4c26401879908ed4c1e04881af00ca1a2c8c18d1b085e10b468e80ef01821bbc37988030fe61e64395847100fa4baa982c68b0d124b9419f8b52a6070174097530185a60de297fc6dd0e9d4a1606c80cd03b2077c94252fb80764bea97ec5890c054bee0c680a4a5f303ac97bc0ef1a394bd606d80d90d12116422e8d851b2e4bce2d18602a5e317346c652ef82ae34326a8c2a71aa14bb61b282c8a487036406691f9043a490c66a52eb81b203348fc821d25d3490c68752e782ae34826c8c4631b2148c69188222a5cb1a2c55352e39a36460c68c52e18dea4b7e3f3876ea5bb343c95c8d0aa5b703ac69252d981821bbc401874b05914b5e0ab8d169aa7354c17a8cd6a4ff1a24156927ea42f005c06092170d8d1d063e18740a5ab0c1c94a52d382124b3a968c2af0c054ae60f392b8829701bc0a552cf80de07340a4477f8fe61dfa966c1e705194b2e08492008f1b1dcc3c652c9812e09dc12e52c78f861c3a927d24f01814b1602c82792587079c10552c18de2030290cc0c1243205ba8a3c0c108ee451c37752bf855e181a953c09b254d4af64b7836aa57703e416c52b9813609cc12f52b78572182295ac30506f1489e0f2922699cb347c67252b38cda0cba0a3c06f0396051a958c66d06654abe199831ea5571a2495552ad80e247aa955c1c7055a0d72954c09304a14a962fc91de8307026434c86970d160aac16c80c701f2060c8ea810b03594a8e160836aa49b0aa41304cb5810e32d465cc1c9253932d604391d5021647dc65c8cb102ba3332276cd2502ae33aa043d275010e32d4276914d80da01448c244ed89da319a67cc2d3041513b64de914d09da05341858cf8a29b453466551ef8f461dcc37643df870e0f7a8f1c7410f861baa67bc0f904fa0b62059c09701f209f4059496f8ff21dda368c6d10f45021e4b78cf9066633dc0438c6699ef05344de815319960c2c276ccf3047e3412043c11d0d2e18a431c806d19ee4a8425d84bd09da01540434cf780da1a6434b81ab249a48424b7d2a518ce04744de812323de33c40fe896f19ee090c682496f80da1a6434b80fb034e020c8f1896ea3df4a946338cf9023a47bc95152a783da0ac413052a38d324a8c8c38378a54b057467752a3823a1a6434b86290c72018402c84bd03564a86091812712a91b363e186cca53f0aac11552998ce24a4e34987f71016202239bc7ed0e6d4a2600e804f035a061268fcd1f199a058c6324d1f82b605646344ce599ca)) (q (ReplayFast.packedGroup 6 0x1cbc39587c30fe6346c387876d02de07541a0473d9a6208e44cc43df9b160f240d780db01a607346c9873d01821bbc401879908ee0fa420083df1af502d66ba80d9018e034c06680b30d321a5c31d862f23e20c9405a86cb04c2007c0d48aad1936020c6374c9b85ea47e205ac63b0c5e47c41928d75012206bc06380cd016634d464d8d9519a631bc6a08d0d00ce0414027845101e6030437888050e1202d40b74d95818e034c0598aad05ea480c6324c9b8d321a5c0d48aad23f20bd46a08d0d1b2a326a8fccccd19c6365464a51f19aea073494e4d95831a110c4874aad8d162ab2218cd7501b610c48ef4aad955a365455351eb89922f928e0c02722af007c0414d97a49e02a26cac42d1545345668a80869aeb477c6ba84310d2e48f42a54d939b1603cc68d4d179ae603cc68b4d45816631a40798c82993b480c64e408b80aa022a69acd35053e0a7469e4d359a6a35126c8d2ab24fe0dc41904d8d889e11646558d6e99db33b42e68cd49a6b0a8c69a4d89885a455a6c3c0c123821bba698cd49257234c2276c065012a492c2764d85a43a1e126c1c7f10fad02d60c480b49af3030469386f09aeb1a5c6b0c46f0a9510de1c284369ab714ac94e4d53a46203026a8c29d23f1349e40287929a43026c15480de8e7b1a2c22a84510e7933ae03280c10dde200c36c807f000e1bf266ec2d501bd32e665186cb1a8902ce94e868b0d1202cc65c854299a30c541b04cc381f232d2660c68b087f027421f4cb9a53a11bc8ef4cb580e20aac06f44318c6e18bc34484309963100c2384cab857248ea218c2af086132a61b289208f0f1e1c6c08ca588a2360a3c3c45908a6362a37bc46f0a851b2e15492c88d8b00ec05445f181821bdc3e187e90be913b62288065070a13b22f7c06509db0fdc1ea442f885e030221dc09b056a098401a868b08d210fa218c5ab0c0510be37986dd00fd10a691d8d8281674be42f88cb901b60364345843b016633f48c1923b196902ce059843b197217c4953922b035e036c06c80650d161a2436281cf039a10bc655842909da460c0b98709100a1bc4060878716a62d3c0ab85ef1a4d10a665580b308761a2c344843116a62d3c2f78d8708522c92218c6cb1956036406d85f108761b140e7842f039a02cc93a8cb9254e48ac0d780c700ca1a2c06086f1100a1c2439d8793195232948c18431020a05d2218ccdd19c210c421b46cb8d961b12655c0d901b617c4362923b09d91b1636291de9953349c655826302ea004412846c58be210ec6548cb9254e48ac0d780db01b2019467586c50f46072c3b9842f0df31be4060434399ce13e467040b3887617c406d80d90d160d0c0e781cd085e02cc276918324761e1c0ab8cb08f0f33b422e8ce089db0734661442f885e0a7c1508d6f247635e2217d2a71a8a351c91d84ec816702cc1a181cd087632e42f892a7245606bc06d80d900ca1a2c06086f1100a1c2439d842f230648ec365816f0022041412b922d19d91b2e2f892a70f0e343a217ccdf020a05ba059c343039a02cc365842f19634884693442f8876036c217845d24c23482217cd87085e109c59540b3868607340e785f1254e1b2c05984ed1ac102ce1a181cd0d96062421d9275197217c4953922b035e031c06680650d16030437888050e121cec3c98d51194a460c0598d27260e346c21885cd086a0954051826301723262059c189039a49d465c85f1254e48ac0c5818d02ae32c464a80b319a132960c48d19031606346608ca5016647c46a98d2e9aa317c495392708d9710ec2f880db01b248ec3654343868635449738ce69aa30d0c34584f91986460c68d8d2182ae3382661c43b0d9734640ab8cde8d8b49d42f88cb903a2488c21d80db01b248ec6ad43438be210ec65492a70d9632e491581af00ca1a2c0e58d75053e030436286ef0de2200c40287990e121cec675816f0022094412b8263068636146cb918325e10d0e65c85f1254e48ac0d7806501821bd43f3876f087649d406380d909f2361c3558d51068532a606d80d90d1632a46c88d8525ea4822654d23b1b0a11546c146c5831217c4953843b0d96072c6ba829f197248ac0d780650d16030437786f10dea200c40287e70f321cec3b78ceb0d8a36146cb8d212306062c0c68d8d198632a42e691f104c60952362cd75053e1a2c27c8d870d560d0c0ea8d1923061b126c3c68b1b1133ae21d85f101b6036491d8d8719d6360a6bac68b1ade35d48c184f91ae11b2e36584f91a9910ee21d91de9ac335141508d7899a3335464a8cd123e2354e0ee930a9aa30d8c16c4cb58be24a9c65c8cb51a2b49ec68344378b9a10da66dc0c7019a02d23c3c5f1254e073492d44ed853e354221dc0db019a1a2c276845908a610ec6c544ed81b61a2406c86030b1217c465c92a7245606bc06680650d1613b466d8d4f1b2a0a7c1fb80c10de61fcc3c3843b07aa0e146c74cdb9a2a019406680db035e17c49538cb92456036434486030b1213b41fe8cdb08ee347268ac065019a036c0d785f1254e32e491580d90d12180c2c484ed07fa336c23b8d151b2607340ab8ce29a2b019406680db035e17c49538cb92456036434486030b1213b41fe8cdb067a49d4069852b03a211dc6a5829f245e09146998d61061647aa66dc68b0f3a1e8c3f987730f0e1be41ea80c106fe) (ReplayFast.packedGroup 6 0xd0e11a82c4842b14bc2968d11068d061e03983e6829b1f0c3b840b5a58e1cba041c0490c7618bc04191f71b21020e041869700920ab43448361039e152a041c0490c5e18ec0418321039635d2043c7730f29020e1788049055a0254344837125aa0d7491280cd01a6031c0e780b501060124156868906e20d7406380d3010e480c02482ad0d120dc41ae80c7030e0b62043c2f1029a0124156868906e20d740e780b318de450c04380b30d16284467b8c6d0472322a043c0b318d2021c34c86970d1606a462e818d12d5053605a8049055a1a241b8835d039e031c06980cd25aa489404a814d01074ae43658215249a098c00f80830166319c634914318da31740828045031a039405281710dc609464018706829b0124156868906e20d7406392d5244a03340a682d901a6480c0c3c6990d2a1cf4147414d816631bc638829d0b9a094464640b580920ab4344837106ba073c06d92d5244a1bcc3458cd3199633343758ce70686116c0a680b5169d053602492d5055a1a241b8835d039e332c1a18ccd057a0cf434c86970d161a0436581a9192a063449389410892111c8a040b5812a1a2466a8ced053a180c671858901e647fc1124049816a01240a687828307005c366872e809302d405981870092060c953869906f202d40a691f7016631cc6328c6906ca49cc0598c7118e61a6434a91c918ba0a341338a36830f053463c4183816a47dc31d862f064a1a640248379065105360a6872b00da1a6434b80832422031c384414d8216340c8ea40498dde02d402480b318f21cac0389184809302d4377807100924a7c01891d502da05340c1801f018e020a0c1c6ef254e02d40598c8118e21e1c2e68c8c80931bbc03880b5009203ec3958082818300cc1e240498dde02d40598c810f0e323405992a718e2173422e829f23ee31940338c69036a02541558c831a8a030437888050e761e4c024818304c6094c00a81dd086a31b42218cf718b9012637a87e70ede1bc440286c7053e02cc8fb8c6500ce31a40da809505e202643458363068a1aac64381c9247a061c9478c7f01fe042c636838518c6077402480168f0f02cc63481b5012a0aac953807101321a2c3448c9719721624301822d01b600c40c34783816631da377c0b50dde02cc3c18c788ddf02d48fb863b0c5e0c943778783a30e1cae02880990d321a5c34592888e1306b490a46f380ce01a466946ef82da05348fb809901661a2c3448c6f190231a46328069054602540da82f504a2323422e85cd18e249f495c86cb055209841318c6d18ba00c407280451b2e475421681c915ee1aac6434251812a01a405982af1906351422880c10de61fcc3958251044a07640ef826118e1094615780b30d121624301846d1916163c63f40b584a233fc05a92a71a2a325c67e845919f633d414f922b1a0234141fa8cef00d606d407991468c530794108442983ca083a12ac0c70196150a128d27523be4a7405a82ab0d1211bc64b86030b1209446b88d8d1ae6345c6b78d7700d60e141fa924284a302d464b92a7245606ec1288d491b16364c6c08d8f053e01ac22983f5228d09460dd80b505561a2494e846f0c06162464b92a7245632e407d88530c520b641318783053e1e1c12a84291a3a346469280e9070a0fd464c83d519ee1e14685880503ba1cec1284429853e098c64b885301f60aac34486030b1201c407980e5194a10a4410804f070a0774042825107d21d0c3c683d484ab0a7c13188530376030437888050e121cec12a82510022001c0ee8175085a365c37788219a6609f46534787992e11bc033806b1042337c0e68cb48ddf0a7c42981bb01821bbc3788803100a1e64384873b04aa09440088d8902e91e0e42992a700e2343c3c18d4a8c5302d464b8853254e48ac34482ab253a11bc3018589037632e403886290c6e1a541b182d30e7a16043c38843193a21fc6528d1d01d23262652c0f301ca329a43fc0fb2405214e22c8ca4908701ac421887f10a607ec6974c9d853e03ec0dd807101821bd43f3876f06820bc48ab929e8f0f03ec64b92a700e2343c6a587870f07353c6a380f307ea01ac1c283d50f06200c3cc84730886327265cc0b318e235146418c7f19160a7c228806b070a32ae1fa92469937498c12b4c9788da32aa556c09b227513ee0368053010913de27d84f7227902d605a92748edb1bd40604431948210b451d424d809e01b490840b59aea033406c81af016a33ec67f8cf3012a01a4151824d1a2a341c95c86cb04ba11746788c9704c601142188d9701ca33ba218c4431a01093667982a300d233fc04a81af01b6036406686890c063414680858908a210c495c86cb04c233c464b81d904720932218ccff1a02114406c80db0d12180c2c48d0519e602cc63381af086203a41ef8c9688630a8c03480b318ce335c11c873d19e1093607486fc816b477c05a8d3d1ae202cc63c84311aea031c06c80d3019a18a431b86951ae635dc3b6824d2572098465c8d2d0b02007c2218239010a27a420b856b1ad91db605a8d711ae611446ba80d901b61a2430185891aee34f49428069016631e404881af1a6a345c37e82391a5a1cf6029918687bf013c8c340b5a3be10c40488d75035e036c06c863b0c5e1a243018589016a34fc6c7806905460f7c1928ce1020a0bd439e81df044a))) (q (q (ReplayFast.packedGroup 6 0x48be32283c78672178c35343bd877a00841e3522d8c6e1a9a915c05b244b0e241df522385ba1d8417452218f5a203290cc521090e12ea90ac5d5227948463d387cb0ade187c250520d890e12f2904c1f705d1481e1da84bea4070b7419f82fa8ba31fbc3f285d0a3f318f42c0857f00c20e2c1df47458fc21d128f8c62305d5473626b91cca3cb1c5440651cf873212e28e4c64d0ce546d61d591978efa1e6a8c2d18505d546462af855d006d461630b8672a2f7121c2834cdd859a33728bac5ff01bd25be4b78368a2df135c8a151618d261844339515ba52619ba8abc2d30c15452e0f3825aa27b0254049913ca2874a4c339513d8aaa174289dc0690f1649149029249001a087a896c09508ba1e42892c01d04153c8e1c3841522d9360e6c185949d5f016c90f4d97a4ae1e126cac067099220248b581429b2701040768247081201fa1a0c29906ca4a2c0a683409b23149c0d64d8f9b1e37e40718eae9b1f03ac0728da49b1b0714088817e90a7140c4294d8b81d2011c22580a89b1305fc66481190a0d360602d80b69af718143534d77839605226bac6b706b916662cc859f0c8535ce35186069ae314a43534d6f89de0cca6a9c3930722190a6a8c093053e486264dc093053e326a6a7d207043d352e1c683be9a8f04d429481a89a8b00740a44d418bfa1ae269fc4550f2134f603781cb01bd34d6018812e9a670dcc3534d3185e249a2697c7a308ed34b602b80b69a4b00748aa4d1d83960ab41b8830706ad346e15782d89a33154c2ba4d1581f2016468a4d178672178c1474d1584fa02da688c1cf19dd343e1c083d29a1b01841df4d0b829200cc8b64d058a321a4a680c21f002a0f5267dc46b030d33c614b858d0be533be15d915a99db11ac1f24ce783961b92671c38719c311ac8b64cdf8896029a142c2e90eb21dd41b34283850a0a0c3534cd7870e45b266ac387077d334e32286a6999b1a8c3074ccb852e163465cd177043d32c62648142994f0e1c0c34ca5804e082a64ec51d18e5084e0f5821299331b7403f4c9788da0e1c1f04c958c4a1d5a646c05322a9322e2c78c8787020f52642c04f243d0a2e15d846d01bd0a1e14586a3050d320e19b81a699031adc15d835e98ff45942ba4c69852a31a263ec7b909f931e60e5926898ef015c05d4c738d261de41b4438d871a0e2c3214c71837a1e42637c45708e531b63b1875698d349641294c6780a24552632c1091a060522372c10902910c8e37280a486370c6c31a8322902f023c6cb46fd80d21bf2409c0691aa51ac634186b089db1164276481181de32c2407c45508ed202e14c92ec886f025421b480988b648fa402c68324a9200e02e917a8bdf114c2f746c5811e1b123fdc0b322851fce02e820a8fdb1a0c8da47eb819247923f4c40d22dd19fe322867e80ff019403f45d18d0a17422e7c6850b9d13f634384fc82df02440b7421d80d20872054c08f0151094e049825282e302440b84175812205d21eac06b07a9029604780a4886b025421a43d380d60f4a1ecc06b07b10f5e03583d682e702440b9422180d20882112c0690449087e034821e844701a4111414380ce050a219c0950865029e04780a68157023c05542578126095a356c6830d591abe34186ae8fcf01bc91a47b58ff61ed2380c7fb0e011f363fd87cc8fb7202c404471390161c4a00bc7f3002d1f1e3f987da8e471fcc3914791900645d2361c8030d851dee40187908ef31dec3bc47618ef61d8239cc77b0e711c163bd87048f6f1f1c3db47ad8f8e1eb238ac7c70e291f963f687e48fb31fb43ec47978fda1e5a3c7c7ed0f1d1f3e3f687ce8c4b205c31247e1902e1f823eac8170fa91dce3b987ea8fbf1dcc3ef47c58ee61f123d1c7730f451e063b987808f871f0c3f447dd8f861f72392c7c30e491f063f387c08e3b1f9c38e46c7900a1b1a3bec8050ef91a4e4098692901b2044349480990121a4a3f7c80f0d251b2640686928c4b1fbc31240178d92005a363c6c7002d1b0e361801698c706ec14f834098bb0acc1304af780d2354251bc071253d19e6331867892d71a248e749278136465a43fc09b2321096604d82588177025c05d45818c8e1602115c071045510e604e8438887b027421e423380e208ca117c071045d08b6038822c846301c411842618136098212dc09b04b5097604d825c84bf026c12f46c18d121b0235fc6890d7d1aee34486ba8d731a2435c46bd8d121af225dc6490975142634585088a171a2c285450d8d161432283c68b0a0d0f8603983e0829f01bc0a7408980da022205cc0970171052603781488aff191c2bf45878c8e161a2c1c6470b0516163238584897f192425f44b98c9212e225ec6490979021603680848cf7191433d467d8c8a19f2429c0992259060604c818082ff02640bf418581320612287c68b0a1d0f8e03983e287cb01cc1f24083884a020a421c0b324cd2086331919e8f2b0e3c8b0479380a6452a3c3c07122491dc60598c868edf02cc64247498166320a39dc0b319011cbe0598c7e8e5702cc63e4709816631ca383c0b318e11bd60598c6e8de302cc63646ef816631a2375c0b318c91b360598c628d9702cc633452d8166322a224c06f2419111e3f68748834b0cd414441a3834a1a940d143e787ce06340c58e7687cf3abc0c78f2285870a6407883650585) (ReplayFast.packedGroup 6 0x3df42078f7ea7774eec1fb83fd1f114eee03693bb1b814f66282937083c7078c0f08624a7af1d7439b8248a7ab0fbc72253d38aaa17542b84e298ab6160270fce291c3d4f462a9856e8b5b1d6417745a98b5a18c42d453cf83663f927f7c3f121b13a6e74d8fef031e3ab274dc19103163a6a9e6c6230c2e133280fc157203d48c63239230a79701cc0378f9902a63c829e4c64d0d594f1e13f82d8a70f199c9c34d799af210ca9e2c38508654f0e3fb93c18eb20ba26f0cd9b1b5a36640c68daa9b37366c6ce818f1bc1366e0c8818b1b354efe10085dd0aed4ef69d78e2ea77701cc03693b99b8e0fd46de53b780e601bc0368ddd07ea37529dac07300da37fc1fa8df6a76717842bf53318bba4cc29d8c33505a60df29d7c3f7080643529d6c5e50d4d4eae09384a8a75319948cf53a782b6058c7c9428585ba0a1264acc9505d14e9698a82e8a5ff4bfc16250059f56382c0ab9004a7473ee40ab900ca74338d40ac8dd0a73f05446e8539da73a055c0ae8eeea73b3c6c0a98f94a73708949058142a73337640a88dc0a72f009400c8134a033055c80c4e29846a38a29cac75905d54e4e0ab815d1de93f861fe8fe0a723163c6d8538f8d4e14a41df4e03847a380a42ec1f903fa21729c6c5230d4d4e2e038806d1e563c5411f8daca71308ec11b903ea70f01cc03885f70b594e162ad85aaa707455400f822aa7030a5c37e537f838a05229bec52303594dee1c083ed07a54de60ed9377854a087a9bac5290971326664c879c8e87013c3a151fd80aa47f2668c2b719a14dce06580c90d6e180a9b8c389087d4dbe081818f02e14db633486baa6d7140c8e952ab83de08aa003c267000e05bc00280112555001e387870d0e821ba4954800701494da627c8174a5570a54955536780ce070494553658a0a460a9b1c29d04494d8602f83c1078a12d4210474381ee0212129c2530e861dcc2f9535f88d20e5c21c535d8fde1f942e747bf8fca1efa9adc7e10ead4d66091812712a120ce091812710654d5e79c8f3f098a3baa9aac7f70f9615ba9a9c661233d4d462fb86670d714d3e327866ea683176c9a0534d80a247a291dc3a32476129430f86230aea4c54175523b8f561ebc3e7876124754d2e31082eca6930e8c9a3c5550add4bf630a861725f94d16293854aa68719a41a686bca6830e842de856ea67f1934337533d8d461a840d48d2d9a5a069a912c55b0afd1e5e2c0857f00c24892226c5df01461fbc3cb844ca6770ec41dc8036818300740604ea580b602ea743ce1520fa0fc483f4d4f9fce19e2430cd4f00fd19e633c889110c2211c067802d04563a9442b8feb019a025c43d882910e6028c7438ecf1d7616e42df82f5110e220c76285e106c24ce62fb8606a66f1ec426753358a3604949825333867a25ae333896a9d7f09ac75f533183f615da747c09d0132148c2854e8ba6623a3c2208e8aa663110c2228fd4a65f0a743c8532d8cc219ea995c6630cf54ca6016822aa64f147445253258a32450a457c5df115d4c8e78d8f03031a39ba42fc1272641216e42f885aa6430bac3b088010ce5217e2eb885ea63f147428b88a6a63b025c00d809b005a0844147531b812e026c14682870bca3c7298cc4e909714c5e2b893158f9e1d727f3c335012e026c1698fe6a6270b7409182eaa6230b74175530f88ba17c2986cf13031a399a985c26904ca3b0a7d0ceb904ce410278bc5550ae13a9633c832e9d27026c7498ea5031a063c78b4ea59d26025c04d8e6b03163a92457c5d9115d19e633c887b866e351a412c42d09f919e67f5930b10f6048c015801b025e033c016822b01864554412882309d620dc0a08525234a20bc90386791076084441e81fd04363e8297bc09d0132148497b530ba61221ee43d8860a613048c0938834a60f1464418487b905200ac00d812f1fd6025c04c9307028221ea983cee71cc2063477451ad8cbe46b2982c47d09b2128a97ec4a325f70bac97cc7610f5d351e04b802b003602646a381a2a5ef121c2864ff9803600b41054feb819a00ac0a74fe78bc60a3277fc7ef0f9e15ba749c097013602647498fe703223bfa78ec01b005a0842754d2f71ff13a5e74b92f91e3a063c75447678ece206a74bce971fd51b5636a84a29d3f06440c58e9e9e0b48842504e979e0a064474b52f9831606347384eb3831e3aca97bcec5031a404297ad24b07a54bce15881ed04594bc615592ee83eb27dc4f183a113ad07ce0f981f50c854bbe0f2822c8d8701a40ed86c2a5db025422d8790a5d7091c84452e981ce03c46ce52e780ae4b9a769c44108963b4a973c0f904ee02da972c46d07c94b8e139914aa5c33b3c0218f66902b20543fa52dda26e19c296dc5550ae94b6622184411ce54b5e949912aa5ab0ca433e52c989f210ca955c26725554b1e02e8134a55702948f192a8a53f0ab416c528f81360acc06f410182020414731528980c200da943c561250b19ac321528188c2162c1ea527f81ba032c116801f010949ee0e28111029d48fe232923ea4e7071c1598356a4e303e405b5267855a0d82931c5530ae149863ea87c8a4b7149435352598a4a12e292ac6650cf504e6085817e826704e400e8132a49b18f42bf52478a6e10e2921c4eb243148fe1c783e0a47b1f343f1523b85da18842ba52358bc2183a918c5e10d4d)) (q (ReplayFast.packedGroup 6 0x17549ae4a178b8616dc50b54979fba19caa4ac52f09f91ac632b852f0d61524e0ea9490a39f13548e748a1896e2282a48c33f28c9523e0e3835ca91b00cc0108134a91704741755489824e0baa95ed2bd0ce5521e2df8a22a90b0ccc69454838cb20cfc3575481872e10faa3bc6850ab2193c3f89476a8ff1eb43e85461a8c2206a5dec4d709c22ef2a3ec67328f71fdca0dc7590f4e506aa3cc62309451d6e3ad9310a8bb1a0ca2e54778fee19c2454c64d11521f8a9efc7db0d921fdc8cd93df0ce151d62ad9474a3cb47940cc5221a442129aa3ac6630b4951ce8cd82eea8e31d5c17451a5828246927eec5ad0fed1fa67ee87e8a8df455420f51cd88fa473294dc125253551b60108210a8d711a43054815902a19caa34c3cf0b25473609486512399519e3b082eaa8cb25bc895546384121612a30c7f92521517e8cd82eaa8bb1f6c3fb9290a8b71a0c3ed87f7267d20b625b882ca8b312a4a2bd2f905dd515633086bca897042c09b45d18d0a17542e8541ba3e2128a2e8c5550ba14ffe341864d22854a4e9498674a6ab19448a14d638656358a003c299000d113628e844c9aa306ec6a84c9b8376326a985c5b126a93e869858fa0a7fb03d41644d95838236529f9c29f068d332e11e8cca89db03bc2764ff38baa3fca677c09719dd4f5602293f2a6ff01a49ff4fdb87fa4f521fdc3fb1fb54da60de9368a69317549a44cdf81d2337a954c29f2551203e079880e901703c4405443788b210da404c06b10114c662929318a5d31144a0d52db8392501a683c04327f933fe2ea92da99a3072c6684cfd82224dfa67ac0ed25d133ce19f87ec9903073c64046c581c61b123f5c0f90fd510ee048868b012a33fc8c18cfd012633d49538cf30876341c31b862f289522e6069806d00e61cbc34580d70d1222e42a18770a6d707249b548538392214aa29d25f0872121c1c484bca8a31a842a5544f806a10e2a26c46f056a037aa25c5910b5e2212a24c46b1e4544f6100826e915b13a42a348a98ff219c242cc1e504551d162f088a90bc6174c047809310b20804456826f0e8a44f2a23c12726095116328866ea887195c356544189d250fe2439258a87b0d349b6543b8b6a07ec2ee9262a8730aac11854378b6a07ec2ee94358492498ca19c7cb0e6950c6018801d04214f1e15580f9278d50be0f2822ea69f1ffc9a7542d8c7e16aaa15c64106414d8e0ef9362a853017409b4eb38a263acaa13d0e721e217348524ff3874a4b6a759c51b0a322502750cea11d663fcaa12c5250975316632d86510cae31629edc3f727e145f6335855b0b493f767ee917c8fd33f7472d87e91cb93f767ee93daa8470e941d189d4a6d704649b54cef80da03dc677542183b60a8c10e4c8581ee32128a9c05122a5507e28f84870a1150762b18036a3c319348f086aca8370e0c220843290ff07b443f5419809a10042b583aaa82f04449005415a82a07e40fe88f0a82b232410088daa827178c16c43c78a4e0f1aa08c2ab0459503e14c80f5228d465e1ff844b01d2114c1c0919722924dea8cbc3ff0896011c07484d90752465c238540b8702114c22580471b16205c373813f248a0f4a9e5c08923d2032c9dbc02122d94dde2ed856ea6ab193c2a993550ce13f862c893768e471b9c3918204896f12dc7f0806f00da4edc6ec4fe1a79612dc03783f71fc14ed6289847f094112de9da84b700da502c0a98dfaa81b0dc4307540b82a212daa04c6ad226619ca9dac4b702a24ed27ecc1db1fb14ed69e583f72769501e2828180a80b082c2c253fb8bea0dc49fd54038f4e1282750c19103163a82a00c7830d4d4fc69f884030812446a652c27b19494fe60628019016d4f2e25b93f9280204749e54ca580323292a00d3f902ba12da9fec19127f94ffe04981df0d8d4ff607280a6a7f71aa41af53f980da01cc25b806f1bef37540a88df6a7ef467c31984baa7eb18f425e4e4d880239329eac3f527a922e629580d701a601bc0368029004a1a2c3758cc123aa13243fd88b8a7e709ac05453f1a212103c88653ef8bc248929f6c7fd0ce94fae3bc8366a7d336f477981571e414f9e3b082eea7cb194433953e3a38e19c29f0c3f9080a3902815c52b0a913f6e7ed910b082244327edc407081244721fdc3f107fa0fec8894fd183be1bf225bcfd1096e3f6c1fd83fd00de40ac0ab8fe2a777009400c8339025d4e5e2ee820105de409e98a85769fbb0fec1fe83f722453f6e7e884b700e601bc7ee8fdb02ae409a928c29d24a13f7625b841100e601bc81481571fb912de7e893bb07d201cc03693971c9e39341ff84b71c814e5e03683e9272e39641f584b71c8d4e5e03683e907e60fb425b8e44a3cf205494844b7896e153a810ce5107da39227ecc23527013f563458542896f00a400c84b7077d3f469dd8fd11fb23f5481083eb004a00648f3806d1c914096041873aa0434eec7e88fd91faa01b472d4da79caa11146d34fd580da0fd41f78fd51c893f667e893bb00e601b47268fd908023f547204fd99fa201b40398e509fa301cc0378fd108060fc47ec815720493f467e893baa03f40541fb90129fab12d49cb4fd1804a00648f3807300de3f541fb901f1fa13f567ea815720414f7e30b82eaa7bb1d6498853dba7b61034207911ca7b74464208911aa77701cc03693bb1b7a) (q (ReplayFast.packedGroup 6 0x1084a509154a68315549a053c184024f02923d2470a19574e2aa85ceaba310b45f651958a5e4652ae7c5130a322b3aae6c5130a322fd2ae5ca9127fd57262959344984f1a0c3428c26ab8f0cfc1b3519589064652369c6d322555716194867aa9cb0804a7255c3a3de11d2ae0c4ef0a9d56fe33294d0ab7b349c3cd55bb8cc65342adcd5b90a2614545f055b9983214645fb53318742170499855b78a7a1afaa86c47f2a1956d629484baa9770804a5d8cfeab6746641be55b18906262aa9cd5390ae150762b0941cab5f207426755ad8f461c82a7cc5550baa53e240ac64d1029470e8e18570a66f4cdc3fa51cf8402177464a847b0402194c16e82e90eba1d843e788010aea473c33953a5a74a33faad1c7cd23360bbc174811d0c42568c25e4f178baa3c5aa7cc5bf29f12a662ee85d5153156ae8f78470ab5303d423953ed8ef61b8a8e1c7cf27d9127e2df899e8937194c8e14499893e126424d9524ab4f17742ea8a78a26f1a145fc4f178cde44dc78b4c7d98fa1f2264ac2dd192952562169494ab4b0ca4996548985ba5222a76c20129d944260fe9108ab470e642ba547399e646c68d894c884df0804a39826eab3f07f4acf55a1aa8a1fc2acfd4c9262a3c5aacec2012b374e9478b5433a866092aaccc6870d0a310aacbc2b523511efe3df85ceab2b16cc9315593a62a15d2ac8c14114f92a46a618a90ab1f183cac6c73d083d562e6a981869fe71a148b28ff2ab13069c0d4958780ae04d2ac2c2b92555560e2bf958180c2082aabfc67322661abaabec5e70a565352a7ec46724bd22a6a7e88a8aaf71a1c3428bf4aaf3188caa65577a67615fa8ecc06123b20efaabac031006a1242a6dc12729b5316e341868518b555ce2338438a99f14aca6755718bfa181aab7c2b9045553d627294f4a2df19448b7556d8bc238a2ab5c1f70b0555a61cc95678bc2161aab2d5650bbe175c53c556597be17645325563803e00d41df5561a286556630a8f04a50b191c2ad9284989b1a146265161a2c21d84aac82e8aabf557c2db85b913ad4d3e3d6934eaabf2ec42e189f895bb194c3278adc85f30b7432982f895fb1934329864f15f955760a4831a8357026404b81aaaab71a1c3428c4aa2c320048b055598c3a185c8a15557871210e2601c64d26412a6e54d85d70bb229ba54dca9b0bbe300aaaad5550bae176453655559532177c600555389aa12faaa2c47b0c465512aa8c5e119a5553e31984ab233d55360fc82e8a88714bca2154fd8b6e4a44a2e87f5226213d627a94fcaa97089caa4c5ab0b4e551e236916caa8b522c25e554383ee4972a4ac483292951cea398746989b1a0c3438c4caa8307e4a6454fb8d0e53eaa9fc55b0b054c2e9858a96aa7b0e2421e553b899a1ed63da87bca8bf517c308861d26414f069489139a2721fdc31093c0aa73185c9d24fdd9fba19d2a99c5dd2a6554de24184fcaa470804a91475b824607543ad553585561822a99c20117f154c633585630c8554be10081fd132954b62de89c298631934618510984022632618c65118610fe6205840507f24422a91c6c923361f3417695230ae954ae2df88e2aa5344dc33748a98b6e22a49115527823a4c42a60c5e12981517e8a186c90c2e517aa74c55929d15496a718cfeaa470e6408e84bcaa434c5c177551f88d21832a8ec0f11fb1546e030805d097950162f09404aa330cfc8a055178bc2181aa8ac5d70baa2f6aa89c5e124be10f4234915728095446364919b05d20bac1009358aa1f181ca09860c850b0cfc14252dd8baa4b749a3550d8906303aa85c7cf287554262ee87daaa0f11f46175451a8a2181aa82c5e30c0d260e10081fd1305540e289851917e1449e3b09126aa031f343bb54ff8c9e450aa7ec5e90caa1ab2a7dc47f1e09470e16e87f1238548461d29210a9f307ec89c546ba8d6497aa7bc5d527fd53d6093947c950b28d40a08a84a9e707e44fb54f18fee048c2d652fba5f612a2a77c2dd282a0ba23c5c7dd0f1552d6a5a87d0a9db07f44cb54eb803e28daa74c3cf0b6e136c33987fd0fb2164aa73c2dd0cba1892a34c5590bd251a2a72c1fd1311538e98a82eea57f4afc30752d1a5a2183aa70c66b06411c063bb870102d5537e100949ba93644aa24fc6730fee1f2c3ac8cff093e0bbaa3cd47905d953763d69446a9b74beca2354d985de0bac3118617094e15ac33854d789aa450aa6ac6610d714d762f3935ca9835014a6054d38cc25346277919ea99f1ae42f385cea95b193ca5640bb80b202eaa66c5e7057a1832a65c20129930b7417453e7a7ce1a4aa63ce290b5218348be92aca983530421c54c584020bbaa61c5d52985501601a80212809530606e80cb2981488e2ac85e90b9d2fe6911869295232a442ee85db14d52a4654885df17f1530e2ec85d714d1530616c946aa80b0e5c1c49404a97f04a4a3e520985ba4822a5ec2bd0c1152ee98a82eca9731f443e987610f5a52e4176547da5fa51f23adc33f0eb552e631184a6a96f175c2ea8bfaa96b1eb425451c5a38a19baa59d46b087152c61c49167087152be0fe9262a95b16c433854ab8ebe1d843d686930c36129aa54c5db2615529e33486bca3e347c425354a5874a176c78254a3871e119421c54a1883a0154210549f83fa1a142aa85d5293b45942b8549b85ba4f0aa4cc6850aaa) (ReplayFast.packedGroup 6 0x462ab32c07300e201bcb31c66b2c5618fc1925661a7ea1612b2fc5e12cbb0ed4912565b856a59660f98260a843168caf9418383b6060ca1053fd85364ff29f9c1bb27e5574e2ea95d2a8171a2491853478baa4d1a677c1cf19dd4f5607393d4840f1794103503b8d0640ea987c067281513de34384f68683025498742d1836a0d02165c2d10596037ab2bc5150d9158fe28f963eacab017c8c48130aca715848b656518cc21ae415d9454ac9f4624af1564d8a9214942938132ac97178499c564980be0efab23c53f0a9525be4b78670ac8b048c99051758bfa45d2b21c5fd01bd590629e8d40869f0d441a780deac7f14e42a552d1a5a2181ab1ecf631c6a054c7e0563b80b6017c0d156398132027428655db87f6391caed8e5cac6f18cc31a811aac6b03dc05b54fb8aba0ecc2bf48a78a26146445347078e0e161a5b8c51329f52dbe5b785e916e158ce31f8631063d226e26f84e7113558c62d08642ac5f0cdc6c8562d839e0d72b15c66b0b55588e243848b23a5503621e8048840f157c1038580a8034a9c2d3819d8bf609820cdd40d0666067419c819b0bc2191c2939623041247a4a005629835a06a408592c6ac4f0b948e95625a4be0122b11c5e12c4231662af95d0987b316461e5621851e0a441668260ac3f1354a60c5270a9d4e7e28a8ba8a473139c58f51d98b722eea5dac519166d2dae5da84d709c22daa850d0531d9e09a4852419d8bc2587c71493ef00c2156c3238527281a066ca6091d904160ecc0f292392a9218cc335832b214214340ce927b23d24e769ce8df3273e36da850d40d2c3e4fbc2f086470336149c91c8d730bf2428291cd23928c1587ea06961d8bc2181cb03860e882701f420950a18bc2183c90990a0ac370b04b0cd2a302ba092a850c5430a9540ee3428b649d7f428475f903aac2f4e3c306522b813a48aab0ac9b10a3226cab09c05323d1584606180cf05b1583e2e185b714415016a028438ab070374ac1560d8bc24fbc8ec8e28ac1701548f45609a1563b14135904aa4270364909529fa4e24a7ab03d38f1a3557462f08580ab07032c16c540d8336178432383370a4e51840d481ad281a49e49804cdf808e337aa06c647066e1a9c31b92390b0a0cdc0d481ad2bea1fca0f4c63f03d2560a9bfc1c723a544960189124a58b30bcae88c3ea4ef01842bf5239917206a40d680992bea042c93c805f009248ae1c480369f3b10f42ae83890b091d363a68f271b86055c77b4dfd85a60a423a6c72d1bb605747ce472d82a2054c6fe427d865e4ec20cdc27d066e1d0c2f08647033614a435386370d161cb42c2805b2a2601243a68371245349dc38447eb896a153a3a6d3b10fd602da396c27d0c8e178419b819b0a521a9c39692290fd61d32914c27d06e248d23a6c059276202da396c6470bc20cdc29486a70d16544c024419b8bc2066cab3805b0e0f0efc2ae8580833709f419b83630e8617843238059258a149ca30922b0dde1e0c38393ef0e9a024c0cd86cb03620cbc96380310212082c375826305a6019c3848379052a48a43968349247148ae91583370bc2191c3538783281a01223a6d2c500b20cdc1b185e10c8e1a9c345872b0f061c1c366804b2c0e082c13182d32a261c24024873b052a489c1c186f5034e48a490782c701fe4dfc3a65607866e069cafac03500621a2c8e9920f01b6547e66080489aef0c846bb831caa1b18e43534b81856e08b213ec27d17021784a8680590416157c2bf52a58576180a901c6592405407e80f8df284fb2e049f785e10c8e0ce4952852728c218dc3458585087a09f4a8f860aabb70fbc727550d9702559a8b3c523091e05ec92385232bb6142421c817b22cd541ea869507183131b6a648c6d24054a962f0855d170215fa0bcc1790a112e0602d80970bc2191c5c08e290a4e57d419c80af040e09f414196070c1222e495283b30bf600dc06f812b02ed581e915864706720a0c8c48049241e5622b02c6332a91580e33595f10c855786af08b0cabeb183c95f92ba97a72f4c2dc89e0a71357d44cc4e279c4e38149c49030ac030c84affc1150c8557f64ff93b5142949c606480c706b92e0602d8b8124e248d2afdc3f5081e38baafccafd228557c617195f8aa3f4744353538f8192032c3014e27a71e389a5c0cb8104fa57c4a8f9556abf30b9401b55f1970209f419c85e10c8e57c2afbc6030c1957d619f89acabe70ae411655f1a8c218248e8d1d1009155fe326957ea8131934a044a238b72288a5c0c05b170105de0bb81a6abdf072c1ae55ed96c617a45af538f848208d470a4b818672178432385810c6e15749c74b7d96fa2e02af5ce39215e08ec84455e9a03638e40ab8fc4abcf14a48948037025612eaaf2c6410639389e83a93891c4d578e02f8134abc30cfc55755df8a4e334aaeec2e50639575eaeb9075047e389aaedc5230a0d46c68d894828d63145435855d98ca2282aaaec3332ab930f63278c3cabaf08f41238e14a64b135c99254618a4e1a9a8cad4612791296653d84dd14b12e068ca8b8096fb13945be5521891a10e28e7c2012a412efe235842096fb137c5be47b58f6a138c26c8bbea32b13645c64c0f8ca6473a538c4e509be29c25decbbd1766136c6064bb596d2136c5be47b5981e13745da465f8cbe120c21685150a5e46543da84fcabab))))) (q (q (q (ReplayFast.packedGroup 6 0x58040a44f01840244e2412c3c910493bf615b830525553bd60fe91389de717942c04e1f9de6387c7064ef39de608ec11b90489de740dc12090789dcf0f1427483c09d570b7c1754ea78d421a8c0d44e99a00e3eb40ab8e0c9d2b19342ee93c09d23192434585210d4d395632b95af236538f628f8527030138c629496809bd7013cb1a4981948607f44c04c7d8a2611fc2aa83a526ee10b463e4de380be12e2412d18b08fa46723d9c48310491d466f187510f6537a613580e722ed379e085810f0a11379629484bc9bc706443d94ddb8322062c7484dd9a192163c83d4dd58c6657926e4c0e300fd35e615a826099670d3c35e4c6187424dda5ffc4eb233d2a16530909b222a16448904a6194c2425c2c5909c94c3163c2c69116926324c40c7818b1d5524c674c81911fd91eee3dd8e748f6f1edc734484180420212415ce7b1e1e063479347eb9e0e063478f47bb9e42063478447b79dfa063478a47b39d4e062c74a4751831e3fa2391c1fd03f228c238fc04504d61c8c9ea4719a652037a276c1d70e3a1d42213c427274105be29287eb02dd10ae21581631f5510ae70581591b99109e0b181571f810c36118822d061a07ba183c3370351064e0f9825a82df14942a7816f02be0394b578193013e58bc021836302a210ac276808f0e4251243d98cfd2d624b3c01887b70362075c38c871f0e2e487492b814d2cee029c05284f304c6177c26783071c66110c71843078a2a0bc40478307061620ac72a8e3d084e1eea415c08f0886392c71d84530f77318c3dd8791068a4ffc42047bb85260a8c12d8e108f6f37a46f28deb00d6114c183830b1bce378c0da82a324c91ece07283631bb2375422987b3036237243db8dd70886570c68347b788ce4f623d9c04301ca075c38c921d24ae029c2218dd708ce4dc4279850526de3722390c5250a9513b629284eb23721524b58815f1bb510ae0ae816fad5e064c292854f09d213ac21587210a96153ca24816f036206ccb5b8cfd09da3bd20b7c54b0a9e5124072836303ae1c6490e8c6119fa4b3cb5b80ff02dd1c8629296af0326153c27484eb0856152c6e09449277110ae2a5854f28921354295809f2c5e03941b1892f127210ac6e08dbd08a61ecc6d481b303ae34bc39047b3a89236f422980e519fa4b3c6d580ff0362075c38c8721243a1e8c0b8847109e6110c6df84cf88ce4dc2215c65110560394047803b02ae29840eb871b0e321c5c92286dd24ae01fc0538a85127658fc49884830a2a133c3d987b70f761ffca9b866f0886109c21585b907aa3df2542c651102a50248e482a70fea1e443d8846109a5298632881b5102a24ecb1f893109064cda2b2c1591b510db60ab8ef883a70f04019812e83275abc29286490a9e13a427584b50326074c1b685e314c2028c5d3436dad5e14942a7854b289212d40c681912d6e33f46308dbd1b820fd46e341d383221b342a7854b289206340c480e5011e1a9c58e96b7039233f466484f30a0a074cb5a8c6106e60db46de8dc11b7e36d46dc806b08a60e1422182991af113b61fb8ef283275abc0c885250a9e12d436684ab09d613a42a594490c925acc0c986a722e213b40c886cd0312072467e8cc902fe58fc282801d0066045c1e08565196636f46e08da91b7e2a14221928517de0f3c5ff4cb3832231869c983f70af3055c779456594c6028c5d444ed83220634072809f011e0d8c7848f0d1e0601ac229837306da3c0474b8299036a1db496f90190689064eb5985250a9e12d4255854b0322064c0c681892d5e027c3248c61196658fc29e96b92d6a074c36694491e123c346d58ee7259e5ac4018803302260d34334830b0c86520474b8efd0af2159478582a30b1213b2659c5250a9e12d42748cb30ca22f0450585c300fa371a659c5d30a4a535c2a74caf803a5ab2630cc611966055c67e8caead7314fcb1f8cc8ad6f3c2478683f71b555ad69ce8cfd1e055aceb5781910a4a153c25a86cd09aa152c29581930c924ffc2e986a72812179c6b956b1839a49a2773cee702ae36aab57c52500aa153c27491e8950b2a140518ad502822fbab56c03307815aae0a88e6ead53112c68394190f031e0437656a780a6084410585e50afd5a960f682b104555a8e0848d03029d5a8642c805301924552b4fc05102695a76232838f030d5a6e89d83d52d33003c00a86fcad2f09146d8569587e611c20d2c5e303495a4e6668378ad23147c29c8508aa730ae41185395824e4e5289cd1390c2654e289cd1390ce15a3e094851b28f94bfe07692ff00fd5a362fb85a4ad17114423956898ab655b49f791db2d0f0184aa48227041522b629288acad0b0474a1256838c7a142428683972ae55a0689484b8acff14c43b6567d8d4a152ab33c51d28b94c0619a930098db147494947ed89ae599c8e446598cb231b23b3c6590ece1fb2600cc530bb63002217c065085d513e15a8469289e0982b3dc44128314dee22984c526f559e622c838507a559de08181b102e132c60e08cb0893b0e041f6849d075159d61a6832e9f57055c7d551738bc645cab39c1fd2749599619e9664ace31794912501985e20cba7e1cfc3203238dab37c33d2ab959b60949310a66f4cdc9f243f187e24442b35c529232559a628d84a89bff054c0a88dfe8dab1b5433751578bc6455ab33c7f70f4e) (ReplayFast.packedGroup 6 0x20be425813490474c7c41c85151061172e04b809925ee20a40d185cb0a364c9a2e5d3071069001e1f38007012e0264411883d113a20a40d185cb105d20f628a889690470f9c00385c3104620a4439851510f9208e04b80990346208c2e5c0970132068c336931f25ee4c2444d84f110550f9e00d80c307ce026401585cb031204bc41d8097024620ac2748085000e03340a4939d28be001c336885b1fce0cca41dc4d5101b14942a745cb800e0f9c2e5880d0a5220de26a854e901b137c41b45cb87ce4bdc00380970132172c40681a3107220fc41886870bae4584a7f81f72ada20f2406c0070056006c08e812f1b3620322e5c0970132172c0d18d9b023a20ea425c4e90a9d20ee003880d90b6517a2e5c007107616fc41143e7800e025c015801b013204d40d1930907ce20d4272947c87cf006c0158135114a025c04c81a32612001c74983e71096223445786850b961f6c40686c90fee1eb48cd94d910ed212e04c8097003600ac09a81a3261220ac452801b005604d404b809903464c241f3802f1dce22ac96c884a9157025c04c8f251e1a063473c48a5914a001c00d802b026a025c04c81a3261222bc45584e5106922be27288b691570f9c74985e10d0a172c40691af0d921eb4311919b05de07dc2c38399094e21da1f3c09d012e02641f38f0a914b025c04c801b005604d40d19309000e22ac45b88a50bae517a455d47d000d229e091945e912b0ed49269318911b139445a48878a4e4482441c52509d2481a425c007115616fc4254869812e026c68b486589d2509242dc8af10b5215e45388b30a2a2292414d2f70056006c09a47bf885a175c3df84fc8fbf103c2048f768e3309a41338f30800f001c068802f112245b4add8186849f18d431f85a4816700ec2e48dc9011b1f7c370402387fa4fc2003c0070166033c06180970036026c016889110ca008c3328847048a093c046931b2826334c147919f04221c649c288868e33351c26a8511019e00b411693ef073212c4984945910ed0236423802310ca030c06782d9048a091c032809d012e023400d809b005a02641058719207e41147fa90431d6a40e4116830b060a11641c283fd01c616247d1904107aa06e414f924a849f211c011866510ca093c33d480982464c3477d424f848a091c015801b049e0ce4434812f105207540918f1904f63c4a127c245048e019406780c3013a025c046801b013600b404c82d904161c647fa90431d6a40e4822830b060a11641c280e300763e8c820888d0372041442b829f049e485a011c02310ca0ca238cc0cf0186006c01682d904161fca011c023019a034406180cf0e3202740158099265a4cac33d8e01029e150c3018847047e421c7d790811fee41fc845858b101121968de8d4e8fe708fc1238245205d001e4418865000e22442f0802b003646f43328a61233e225404b802b003600b404c81a31b361fcc09a84b50b0d33d62218d869187163c7294895825e33d441e88950246230a67ac01b005604bc01680cf045a33d4a688e1c9b370ce46a34887910e211c2dd94d110dd33d604b80991b364e443dd4cab831e3a8a003c883003600b4ab6820b110621948be855b2c56001c53088912ada09ec9f7855b2c5619ac2c480d1013a025c046802f0056006c04d80990cf60c14180951f250a553c6a38135261236e46cc8db31b7a36fc6d58dc103760a7c22c83851955001e530866b019e033404b802b013602642f093ef2ada17dc7fc8fe7051a0d7434c8339112219ec981830119ea4a14aa793091b7236d46cc8db31b5a001c6d548659106219406880cf019a008c0618719270a198c44848c383aa36b2432cd4f1106298406880cf1122571433088650c06230c71147bb9d361eea461c0cf01a2180c01682331c96163c4614e1d904620f42dd882e9c33033c066867906ad384631a942c9c07399c2b58e729c03027404c86331b0b147c2864a618186006c8aa48839b0a221c44185b5108d23167018e009187033c0688603019e00b4119809d1c32026c5308e210b16230a432c0cf005a08cc066802b10ca1984462814f117a163c2c58dcf1c4213243598e1c90cb033c0668361111a3fac067802d0466034404d860310ca29842c7888694c338442e68e2090cb033c0168233013a38ec6eb8e1914c20bd443253a1885a22c26c2cd85112132ae03580e91955368692283d4901304144044d859106211c2e095bb10dd001e0dd818d000d20264048d8526d133d604b93a119ea36829d0c0e701ca37c2725ce530b1a385a711c09b1c4602747258e530b9a231ca3a88c2a6ef4f5c17642e7806a00cc173536f8bc6334a99bc529066e502a994c6850bae14743ed52658baa567a91bd34725ba1f4c30b9466a33b54a49a351778d223bd62df8ef4a2431a2435351178bca0eeca31509d81f2487a090c2e102420baa84dc5db227107860ed81e105d1425e2ed8bd6a0f3194c91b94c8a06f15cc80cc62105d1401e2ee8f009fdb0a5c10f496f8ca625ba4abc12712ad06ae08e869d0d3e19240d593089fd31a742a7449d8bf61822025c04b09393f0633583249f5b54e4a1c86089f5742247e282f521a11f5616e865d043655342ca87d50ead3df605782909e4f146c8d74d718c920ce46b84f0f83f64f4a784c35502913c1e1ca8501087d3c0e18e83210396)) (q (ReplayFast.packedGroup 6 0x1cc00380df251e0a4c15b82ad1cd639a473681df0516087c398877319e23e8e2e687c1a94639da3c4d1551b3107b60f68e6b006a00b401382a11d021e246888e7d099239d42d18daa8f130a549258e6c8a67119c73e43ab81f645547308e651f0239fc010803900a601547018e731cfe39e420080fb011217cc20c8e7508a60e047d187850f121df43e083ab1b3655cc21e8e7d09e61324299524d845600c40a5428b800e163c2c68e7505163a02008c589002239e22f9ce650203056473d4011856239ac04982ab1cda0ae474080670526037406c80f508ae1be49608773243a17cc2fa85cd0d521aac73b8e7d0a8613cc2828e63020205d2006c1bf00ce0bd40059249246649bc00882248017002c006939a9f0306cc0da8e61062a39c236cc0930b4639d40358e7f01c2032c06380c901861b646cc8ff91cf239947368453052a09941218f8123e51b662d18e751cfe038401f83fd048a01fc92686d8a60f0994162524d9cf2493422984571cea168c740524d9cca038406380931926323c926829f054239c4740859b0b424a24981c1571cc14a2618a814f2503044caff524d80ca055c3c88e61036206d47318e71062a49ea925ce6501f6055c6cc52419cee5a7473a4c8186e232028e0c2bd207203f28a3c455228d44666c28542a08739bc9138e66a07303ec20c902f8c1e1a842a75017800e39fa7fcc06d01f6037a7fac50523f53fae0da82990f213f9e049829f24913f461c692889f470f5494085890b1e3a0473491c12be53e5607a83eb0f3a38727c0c1b30362398467e8e629eef0fac739805507d247a2793c58f1cfd3c660f28e67238207c60f881ed1cd607dc06580fb1cda0a1c1328f19082e39fc2c18e030486263a78cc03522d903be077807e8b8b17141ea4f0b81ea11da1a1c26506851e2e1858e6e8b8b1e2c2e24f07a9d60212129c2a104a53ba62338f069d6b0c147374ea381263f42750c23d1cfd3a6e738880b1cc93a4e07881b710c1392e2298e7889ff03c47324317862e39ac92887310ee617cc2e693651ced0c5e23581cf00da324c64782b3251e4dac73281b31cc247ec6c6927b09fe0c5c72581929b6706dc7324ccb83623992430c58d047a2184049800d1cd6332c159826304b9218614b80690dfa47cc0ec81df04c6096473540038b1a36cc001800d10c134be3ca8e76885339fc163c45300d60fd4697842927fa08f41218e6f1cd2399c9138e651ce206d41639281001e503a163cd2f08524ff41218e671cde399411e8e69244e39c40da80f505360b1c131845300d6491492480931d2510a6214823d048639bc7348e67244e39941b28e708853162c1fa80f508a610a492083d48f8f49041eb442981ea0fd422984290f3a11da214c3811ce60054004829b01ea34bc16282630b160fd436e926f0f8e01fc10f85c51b3239a42b380550852399c1328e9390fe39aa697c3f501ea114c69787549ca711849af8e8089db39fc11c873d1ccd0b0e1618365036a13b2725c339015e06b25a7c685169d29be2ee85db14dd1d463a8932296132c1c19f8aa895572c2419f8aaa9be7405c6f9815b1f2938eeaf08b669c47056c0b081631dd13806091812711d505e629181789b73120c3df4b4f8d0e2d3a6dad2d91eed366e6cd8f81088a39e26cdc44b088239da68bc365207d326664c9039053240f264cc295053e410263dc0ef1932387263ac64505a60ccc6898c7b05a6366c63a8db505a631ec34f82d5059a178c68b801f009e08b4147819d0c0d36d60298db4992b11b464a4db58c8e18a264ad4210b4600d40c34c7598ea325434e92cf0a9535fe22983f308ed31d632282d3066631d266cc02107c131d663d8c950c4e18b432482d3064231d466c81512d3e32f263dc64505a60ccc63d4c9f803e487a63dcc7b192a192416995871c02344a63dcc7b1afe00fc322864905a6098c1998c9f01c6359c1228dc90db6495c0528189026636e46da4c9f8c8a0ccc64f413780ae04da70fc4411c3a173421ac79b1a4e10d2709c645290935fe1698e131afd3876220968a9c2732541698645290a19240ae92c71b6935fe3228d7e9c0305746da4db3854a08fc6754c958c8a0b4c1998db3192a042466c81571a2532566d982d30c8a32526dcc2d30c8a0ccc0ae8d129ac719146b14db58c8a0ccc65e4db3803a0b541698d169b5711b40c34c3b987616fc5024d7d89ae2ee263ac645065631d268bd1551b3531ee68b8c7b07d2191c32483bd1af9345e32282d30666345c2048d669a2f0b4c68b8d9b8c8a0ccc63a4d7f8666344a68bc3e9107d31ee1f48c7b0802100c41f8c8898f70fa43238649077a0fa46bf840f107e31ea64ac3331a26057465e4a6194c2414c84482371c712986530823f04723812530d031048a3852462c12712a522deaeb95ea916b07a410648b391663ff411f8dec9167091411c8dee915f068c19d489d822e05fa3f9ce1f113a1fcc46248ab867e2a82452c9831399227670f8243048a08e4709489b8bb62e7244bc5db14a522362ed87da90fb0fdc1f58e4890ef20fc30748738802446241fc0fb01110f0e00f8035078520f602f8109026920e628d851d17b920d62aa8653192920c63289324905718f4319968c904711f426b84a28b9704a479343e79d4220aa003c0970056006c04c83e70a22001c2e588230346) (ReplayFast.packedGroup 6 0x3a8c8b5c17508b2326e27984f7887e39da17bc00d047a08fc7368ff91b310bce821870d0222398c0dd80ff00664c241798e7722be13cc0ba42f380661b049848d310222398c048831903761b647348069022604548b5928b0e82410c96f870d01fe00c46498c8f04c2180c73586a90d66077c9f992a90c86326c0ba82f705e615442ec84f6a6130444731803320861c3407f8e7d08724b669b48e76a2d745ac73e845f248336ac73a516b9b5639d4ab984591ced410e3608d310222398c0dd86d91cd201a4048811502260c646498c8f0eda39e422984511cea39dc2cc969c8d831b04698c7691cf11e2e1308e6a8d833a0436081111cc6024418c81bb0db239a4034873f251648143c5858d1cfd1e2e36c8e69006200341308e6b1a624d8a39fc46108ba4902360c00d0d8219ac93446c18b123a040888e6303760cf436c8e6900d2024408a8113063203fc019801d0062324c64786430ab6098473581df0e7e4aa412b82630b9a39dc3c5876d1d461c340ba820f09e6399c8af81fb1cfa1b043558b5a8f1700cc22784388e7f024418c80ff0e7e494c38692c102ea118422e84f31cea460c73b46d98f161b627ecc00d24d13346018822c8db300c41154319a5b20a4c018822b25b20c6474082a727210c6696c829301fe00c436c846d08de11a473c8e751cfa39dc668823305e2365418c8e61099232c48b59678863300c496c829319a208cc6498c8f022a0c6418a8e712cb63f626cac3f71eee3662668c6d90c0216242348e7708de39f42368e7525b20a4c07f8031001a0984735829f1ce20d8466882f11b2a398236cd2d9052600940158031001a037c1308e6b053e39c411686d920854c0e11692e38b3658c296cce69053a39ac14987c78062098221ac4571cee366c3e385cd070610d28a3c1b7228d49367fc93648beb0d7c35485f4a02f06cc7324fd9853e39aa78cce751e32162c73f4f199cea0e0422983e91c070f54922879d101d34be7398e750702114c035809d07d21da400684671a5e3a04732841f00da03ec7fc8cb51a420ab47348e6b1ce216440da8da11fcd34be233800d055e33ae7fc841e8f8f1da43e0ce771b365a2a280c46d001a0abc80b8ff889870a5c07881db043e1ca4902877d098639f422a9367012a34ba261c46d0f2a51248b68e771ce60dfcb3d8e7e885f0aec036800d01f60dc480b964306bd0406006829305363fe473640bd907e39b2006c0bd1b3200341f487c71cea036c0639326817b003473c87c71cea036c20684031c0639ea006ce79001a1f1c73a84510f81003673c8769085e39946758d99017a39c40e58e61001a39e43b487c71cea140473481af018e056473d841909f620fc7338fd91cd902f673c8769085e33ac6cc800d1cca14047348069035e0a8c05e8e61039a451c73e40bd8f8e39d49c18100801b39e43b487c71cea140473480db012a024405e8e771cc60e3c0e281c7039239847388e7d001a130c8b684191cf533ae7328ceb0122398c0e2930299d739e43b4842f0a0239a40d78e7f047e3c64675523f847e39fa3b4c0f31cc910be2c487c71cea10bc6cc923f082e39fc73987690f8e39d4b4e8e790a0239a403481af01b239dc6cd838308e21e743cc877f0f2259ec14e82971cce39ac9718e6ca47f1f1c73a80db07c910be2c487c71cea39e42808e6900d206bc06d924d085e0f8491f83871cee025496c8d86a49b140478c8e68885f162499187c71cea140473481af082a39fc739823f008210bc3b4c0950ed11f1e73c85011cd201a40d787c71cc2072c0e281cd1ce2398c73e8e6505460244079924d1b320fdc8a3524da49a39e43e38e61038a398c04881af0a0239a40348e6501e6072c73882a3039a39f41f491468f8f39e422985011cd201a40d793091cf6399407987c7099239f40e781c91ce2398c1518091249249140ab8d99249a322e1f4841b1cfe322c73947c79cf2399407984530a0239a403481af018e055c6cc930d1ce2071c7318091264a1f1c924924507ae0fa404447c7a64a39e4732845301e6140473482971cda4e6c1f487c6a73739940ab883f1b314c962808f271cd14c3673c8e6508a603cc2808e6905463c9c006530982b23992926c0c701113c661518e7103963232701cf231ce5000e11f82a5000532369848e608ed35a7473b45c58d42183a280c50101b249347374501a61a380c7408c8d018e39fc2808e750b161712280d3251c06398403380d91e3208b41d5866b0b3a39b47378e810536399407882f1191a06bc6498c8f060a0c04738864306ca202c3a58769225a0d1473b86ab1cfa14048c153919d6a39c2986ce031d024c346cc4e039cc2323406380d9272208b4a1085891cea4d942e2ce7f22aa0224029805507d239cc70183811cf2114c2e25391818e007c8aa8e65260636629c1c0db018e1064993d3b701094c9606380d9270532366468e61018e03649928d9922aa007c3c5822aa64b323473080d91cde4c941858858991b4c9c6469365a6123662993c0c701b208ac00f81e522aa4c946cc4c8d818e04ec73f83ab1cda090c6468e66a64b399c1228e7ea64739ec0b18e64a63f149425e530d9cfe39bc98d80d9261a39a49848e61249b0c2c926531b88ae39e2986c23f054a06bc73280eb0006103c73c530982ae3992925c4c907ad33c6178822a8517))) (q (q (ReplayFast.packedGroup 6 0x1be43c6924b07b20fa400a83810dfa39cc11d960b1b3102d6168828b037a01e40b696370db239d405a84591cee394c2d540b582363a041128e710d6e0b4473680b5001a1f1c04881bd1cd201e473081b905a239b427f828b0b120c647508812844b0b4473681bd1cd201e473082f504490b4608d8e8100f23984015800d055e34c4926811b1d0201e473081b901221b6473a80670632113c234846f0df239dc73e8e790f1a0bca145c11b1d0201e473081b901221b6473a8067063239b427f82d10df21e34145846908de39dc73e8e7905e70e142648d9507a50a2e36c8e7500f23984006811b1d0239b405a828b037a39a417a8e7105e639f4264802b004a037c27f81b90632024403382d10df21f14019938f0d5214d427984f909ed0bce015802526e6037a168c0791cc206f4734828b05ea39c473680b502363a0436c8e75004a00ac006844f08be037c9b98e7c85171b6473a8e4b1cda089473884ff02363a0403c8e610372024436c8e75063203fc012802b2466132473e93731a21089627f878905a102d627f811b1d0206f473480791cc206e436c8e75063203fc01980dd05760ad47388e6b05ea02d48b582d082371b6473a811b05e639b208dc11b037a39a403c8e61055a39c417a8d310449046e69886d91cea11840de8e690b2201e473081b90122019c18c928b0df248143c68225023639b47508fe1002a05041ec411b80f239840de8e69044a39bc17a8e710db239d423081b906320244033928b0f86046c2c8800d27f5089636c8e7508c201e473081b90632024403386f90f1a4a2c90281bd1cd2164440981e3844a3a8400a81db1cda0f5473383e900fa1e4c6cc411b8db239d423081bd1cd2164403c816d1cc206e40488067063203fc64882f105ca046c23d8d3125161be49198813240a1e342658ea1044a00540ed81e307aa1ccc73c807d07ea092a0dec031051606f427f94111cd906f6145878900622e5415b82ab1ce239b40de82d0972b0a2c66847898db2392c73a428b80620a2c15b8eb504551cfe35b825485a301e4730809100ce0b44732428b9ce21b6473a8e4b00f21b640b6873f057234c42cd8e610372024473a8067063203fc019801d004a00ac018800d1926323c945876d029a45a41458cb11cfa11bc3c486a90a86123cb01822a8f134fcc3a0d2a71cd51cfeb1b824f0b4a18f408d4731819645b236cc0791cc200743988d990db247a2398c07919191b6620c85f28bdf482c9b1428b806233c210ed233037b0bc411740b58e1e05343a0870b24de077c17a92a9043a0b046314079806601e474080b5248206f403c8e81057239a414582b51cd6007406482af1cda0b2457b82f11fb10b2611d8788851706f403c8e81057239a403481111cc60abc73684ff05920374048831901fe00cc394926f243a45ac92440b5837a01e474082b91cd20ad473581df055e39b427f82bb1ce203740888e63022a044c18c8c93191e16242cc8e751cfe08f496f80b5043d01e60de828b1cda0aa41558e6b1cd217bc39480790b124944276923f1b3101e62f78729037a0a2c73682ab1cd201a40888e63055239ac0ef82c901220c6439f92c10db239d47f084ed00f2366236cc1bd01ba00cc0c345ef8222398c0de828b1cda0aa473582ab1cd2077c16480dd063203fc0199253243a095c0ba85cd19350a2e1458e691cde0c2c7ec428b9d420a2a179c4291cf10a2e98d806909fe0b240de81111cc6024418c928b0d9e481474d80dd01920acc73581df1fc20a2c73a42c98222332c731428b801a0a2c73f41bd9cca0b24740931b0222398c0d881bd0e6200ac012800d0bde037c07086d91cd20c640188ea30f1506f61798e75037a39dc2c4969c868313cc21f42f385923a04398802b004a00342f780df01c20bcc73886d91cd2044473183190b2211845ca41bd85923a04398802b004a00342f780df01c20bcc73886d91cd20444731831908ba06f473a8591172906f60de86a905923a040158025001a17bc06f80e10db239a403481111cc60c6401981870b12332c1a041bd9a3a39d41648e8108ba1094398802b004a00342f780df01c20bcc73886d91cd204447318115063200cc0c38589037a446473e4d1d85923a0436c8e690b223472164c2c90bde0bcc7388115022600cc6498c8f254a16242cc8e751a3a10e473b4d1d8e6200ac012800d0bde037c07082f31ce21b6473481111cc60c6422c8b959996024440982f118f106f604881bd10261f1e178836085931cc40158025001a17bc06f80e105e639c436c8e6900d204447318091063200cc01886b71cfa06f421c8e7708b64bb4945874b240a09847358af705e20d5c1b19199059239b2398c02b0bde1b6473486c185ee39fa2f7c2f31ce21b6473485ef1d4239b468e8e6e8bdf1f1c73581111cc604542f78e7508d611942368e7d0a1e39dc74084f90b9a28422f7ce790db239a469887c71cd6113c03481111cc6024418c80ff0bde3a0423784691cfa39dc0de8b948bdf077c22781111cc60c6400e8fe10b221cc4751878d037a17bc73e838508ce39da2f7c44f01960f542f78d9907d20212179c1111cc603fc36090430e1a0bcc237846925b239f2179d0430e1a1b0469881111cc61b647348115022600ac0188c93191e0bcc2c485991cea39fc17b878b25bf06ec18c80ff0066) (ReplayFast.packedGroup 6 0xae4a9c92f32be64bbc7c08e6b003e399c8aa8093017a39d40358e7f01c203ec7368e79052a0994121845323e502f608080871d0202f4236903907c9040673f80871d0214047368e7909fe001c036800b0b12168c7348297047a04043a7875524de1e8c10f81d903b6399c0298037070e0e3c7398e7708023872080c1011cd6021c74085011cda39fc2d18e69047a0a5c2c480bd1cf213fc73281bd058a398413191c103be399c26185f283bf014c9614101810e3a042808e6d1cfe168c734823d052e162405e84ff24a249bc3a783431cce014c81c91e8817b021c74085011cda11b473f80071cca01b400680df05260ae415a82bb1cd239ac738823d03be02f42c4821f017f49bc3a7880a817b39940438e81057639c40da82b51cd6024c2808e6d1cfe0ae4734823d00d20a4c27f8e7910161d2c3c884511cee0e3c6d540879cfe001c036800b010e16242c6858b1cd239d49798e6b1cf21da422b80bf1cce014c0f292ef006e03241bf8387071e02f47398e7707d2387a05fce7f010e162c73a858d1cd2162405f80c903e208b205fce7f010e16242c58e751cf2115c3b4858d1cd24bcc73582a1000e003405e83e9082e39cc23b84350f4211943678cb51cda090c98340bd810a49fc66c40879cf202fc73a8e7f058e39b441f80871cf602fc73a8e7f058e39b41fa87691cca106c73980791e32491473e879d1a5e1f02043c0bd110a02fc73a8e7f07ea1da4230806b000e35fc3ce87a3248a0f541eb83850982131473b8e7d1cc2021c23381010df102f605f8e751cfe0b1c73680fb07ea1da423085e7000e00342d48cb5017a078c739841b1cf635fc3ce924507aa0f5c1c284c10a6639da0f1c0bf1cea179c2d480bd1cfe001c00682c71cda03ec65a83f50ed2399403c8f19248a39f43ce84670f8102f673f82c7017902fe2f380bf08d6514205fce7f000e01b400580bf03c639b411e82431cd2399c02981e5006e0e1c1c996a683c702fc73f8007001a03ec65a84ed1cd102fe73f8007001a02fc73494cd1cda03ec65a40bf9cfe001c0808e65017e39f40db82231ce2078c73684ff043a202a111c4631cfe001c732800d1d2639b41568ff8817f39fc00381011cca088c05f81b5036239c418b8e62844739fc00381011cca078c73684ff043a202c738931b10c108760348e7f000e01b4005874f0e9649bc896821f26f239dc0ec8e67071e014c01b41e39cfe001c080806d001a03ec6908e6b24a21ca492981df1f46095a0dece650016202c73892011cdd046614b845307ea163c785879d248a49bc68040b588d20abc7fc40879cca00340db81b11cfa3fd4731407988a60fac643401588a63ddc78540119cea39a414b8769089e10a4740846f1cfa36546d98f272d35002e01986d91cea0054731800b089e117c22c80b51cf9002e69880791cc2405c0088e690db239d408c8e7100160ab415982bb1cda39ac740809303be164475093808017089403c8e61002239a40438e6f05e2046473886d91cea002c73e80670632003437c87731e4e06f47508e6d19020dc42fa8e80837b004473480151cc601e47308067063200c475186fd1cd6076c12c92731cce4ae4131836323ea39b2043c6d91cea0044734800b010e39f208cc6d91cea01e473080111cd2002c73e82f5010f021c08c8e81037a11bc7938319002239a401586c1102504660088e690db239d403c8e6100ce0c642c882252492204c922926f03c5021e0058e7d002a398c01980dd010e025405ac0b51ced021e0438e6d0192004473480791cc2019c18c801d249249bc08c8e81056a39ac1648af682331b6473a83190b223a841114087802239a436c8e7500f239840338319055e0aa47408e6b0b22024c8ff93628023046404380791cc20adc73881bf0021021e0058e7d02320ac473582b91d02024c18c82ab1cda13fc03c8e6100ce0adc73881bf0df2021c145928b029a037407f8031001a39941b2821d037e150c354814106890a2e00a8e630db239d42798505086e39da08cce7900f2398408c8e8105164d9208cc0151cc6046408b80311926323c981428b8db239d403c8031045639fc1d582c71cd908960058e7d002a398c01980951cee046e23380b58a0a10fa005c031001639a405a82b719e2002c73480791cc2070436c8e7509920c6407f8d312466024c3a040b59a6239c436c8e7501fe01e473080b519621bec0058e6903821324033831924663f9c73582b1037902d60058e6905e201e473081c1006208bc008822a801701e4730800b05ea02d4738400b8db239d408d8e810b2201e473081c109920c6407f8d31001648ca05ac0b51cda1b6473a811b1d021644112852b001a0bc4737837106be535419842258db239d403c8e6101fe0aa41568e6b1ce20bd42f78cb0823702d473682af037a046c73241bd8062024c3c5411b816a39b469880791cc2070436c8e7509920c6407f923302ae5aac17882f51b3210bc73840b580f239840e086d91cea019c18c801d09fe046c6cc8e65016a3a040de86f902b21e3473d8c8b23d106f601880931af239aa05ac4ff00f239840e086d91cea132418c85911d4202d208dc4ff00f239840e086d91cea132418c823b1e4e02d689d969907b1005636c8e7500f239840338319012206e40de8e6905a239b414584ff0b1202d473e84c908be)) (q (ReplayFast.packedGroup 6 0x37c67ac901102a23ef2151c2a3053e41ca6f4c333002137469af85069b934be41764b0996122d6a0a3c113028d36ce31f86350c7619040f994009b4318fc31a85a7061e1aea6ccc4ed0a19045e08b818495df194c3268aee8f67120c297953b0f6504fe2ed813e9aff03cc6bf487d87ea21f23d9c5150f65365622b95a899b300c466c4cd18c7a334211dc23b25d5116622c93c4918b149446243d98c560f626bac0fb1e0d330e04b8cc2834b0b4c0d24d718076372261ec66d187932c62f18cb09a7f14848bd4d31838a47ea697c5dd2a4534861f5930e9a3b178cb104d018baa566a678c5db1fe5336600e916699a31234b024ccb8bb2567265ac5dd227909be2ee826e8e5b05543964c3d8c9a30f2658c3351bf91ed63c087b4942f0b8ca9848118b7a285a355c387072212f222dc05d236d0c8e22d844125d256f440840e781ce0c8a2f8c6332855070e0e186ab0be132762f085f907ba531a64dd3bd21bd324e29284eb0a8d0f66318863f0c6e0f62648c12d02565072647c2b70461204e2a985b109ae204a646c9fb0b7e307a645c5e31ae1321e19e91ac990308b4978855f0b0131ee16b923498c717dca1e4c318bc60b4c2d08dfc985b198ca3a93851c520ae442c48139026462a5cac423194e108257bc3371d21248ea1d95012545231627584ba827f1464908413d827e04f490b48a38c8e4eb2430c5e322e120be2d985530bb645946304813a8fe15ba405c51b23991f1e324925a8f8b14fc29e91990d6e0dea3e1c1292cd11f0611a8de88f43028c28e913504e11e2e334831d1e120c823c4c4e518211e06273877389be13945d54769a24a50a23aac21b02820bf23a7c05f096a462409a474ba9c6498a3a0c66517fd004618f8321056e0042399d00b1f5e055c70a472989d64542124c73504911c960fe86c088e7114c23946f9808e0ea43c080a68d831fbc34987cf0ec21b0236cc5dd04021f2c3ac86c1a03215c20b4c06700ca05a22fac5c1139117ce0f685a68bdf466408c45a1841a08442f192cc8a6b11bc15d81cf0d6e149c2d080990bea0cdc0d6810b0d8214d42f7864923325a7c07e45ef8576073c35b83610d8214d415d81cf0d6e149c2d085f5066e06b40859279013211bc9b585f30d4e19ac2f7864305fe56ca360c5f50576073c35b85270b420cdc36081ac8dab11f432886d48d9f13a409a46c18d6e073c15d86c1237a0d82360c5270032042c35b833d0a5620bc25b88a111462054300c4df113117d615d81cf1ae917ce35b846f254917bea0e80510c0a03f22d0c30706b914d635b81cf0576344443d835c8a6718fc17282e326764eca280c123024e248a27fc6670a7a180435c44f78b62193c92e44ed82fe06140e48506899739142218e4288cb3a2c7e941f588ca07d44f444c3813e099c75f44c19aa645b20fac1f508ca0e7c4ed4465a84607d221bd5bb269910d609188c4885f116c96444298352015c0d344278d9218642b741f1866a07c20c0c10b03010f666a983e287af27842df8bcc85ef07f417b82ee87570eac1eb8df1046e40221ebc241046a37ba1d5cfff1bda08ec7fe43978bc64cf21cac39708790e4e3e58759269615c21a2c5db0baa2fd21a1c3a52ce50c662f182d30c1d0bce61886510c9e30ac179964b18510bce32882f31dea1754616431783aa327217bd3150ae50bd62f1860e85e7194450042d18066008409742c9824e048c4a742c7ac7a0b1c77781611ba10b1e0ad81551b6d0b1619b8376856b0cdc0bf42b399fa0c7a006c07100190ac614e8ea28553109c6f94293890e193490c84bd09aa0e648ce428b85ba591212bc63d276508968b19540843b135c10e4223867a55fa10fc0b70345087623e83a50a321282102c2dd272a1fdc89741f18bc63a420f7c73d0c1d07b631f86310639078e099939c83bf01b420d95e682330cdc1bc410189f247aa077c0f31a7d003e0f292f1041a56049f7400d83ca3f42005c00b001a052400740bf8b9a094a043c041010d02f6b5292ad051d02d61fb80ee810f100c63d4015846e076c01f80ef040a1c9436f400f9cc2003c9b2401183de08b2007c00d00da39fc00380871d0202d400780111cda0abc2fc80de802339e400780b50b1202f473a80871d0239fc003806d001a114c1fa80110572037c23480151cee1e741c28da0801f02d42c480bd1cea021c7408e7f000e01b40058c93191e032407d8e6d1cf2114c1fa80bf1cd2168400782431cce39bc029885903ca0c0401b92e31fa20dfc1ca8e7307aa39dc9228f94801f02d40438e81017e39a42d0859b1cfe03ec7368e79017a39d41fa84531cca00346498c8f001e398478587a10d9e202c9448e70801f02fc7348e7f01f639b473c80bd1cea0fd422980e1016a16240358e6500da002c0d98f0b0f3a1e843cc92450d9e0f5403c83d71016003c1c28e731ce21e4473b805503da48aa05fc0bd1cea39fc73c80fb1cda032c064800705ee046205ac0bd1cea39fc00381011cd202d406480cb01f60bdc73681191cf102d605e8e751cfe0404734858f010e3a040038e6500da00340088e6d055e02d473c80df1cee114c1fa846f070a380c73e40119cd202f473f800700da003411e80bf01be004473c40bf9cfe08f405e8e750b1e021c7408e65056a0aec7358e71017e49420dec05522a904060438e811cca) (q (ReplayFast.packedGroup 6 0x4a626b7c0f901711dae2da94ae803300643b54d1180323a8a246c0190919116e00c845a902f006440b4cdd8032380a648c01919211f1600c87c48a6700642994cb3803250722f7c0190bdd329600c960297ab00648c84bd1803232ca5e4c0191c610b2e00c82ca869f00641a74bc3803245d25d9c0192bcd2eb600c95f097570064ad94ba780324cea5cfc019251d2dc600c8cdc926f006468848b980324662459c01922b9037e00c80de806f006401b48a1803244a244fc5e32671225e2eb8bc890d7515ca23485d83aa0daa285c5392d22548428548458bb617545d248338a361464495420f9b12142a098c131162e2c3c58880d30bb60e9428c935309aa3c1423e8b12826304c458b8b0f162214641d285db163a14e49a8820e902716fc4d747e583fa154c265c2dd29ce51c21e2c5dd112d0ea649b94bf17a90aa626b8abe82632c3c09882a9175a2ebc5d987e51cd610b428a84cb29a90aa609882a9162a0ea458d42a9978611fc15493510a5644fc5e442a9978611fc28c8bc7179215641548e6b29a90aa621685d701a64d72098c3c517362e7c2898ba1174e2e942ea82a9026216fc4ea47e589062eaa3b9c5bf0b622772265c5e7293112de2168fd0878b2c5c58e8b1516220e942ed877316e10ea62168515074a11fc9a984d5276a1eac3d287e50f72574cabe84fc855319445ce413181a604c48ad420f9632204c589413189ae2e72080c4d71781035e29c86b881a71a1458d40c5808a09a40ee80a523c64aa2039d281029101c62658da280df0e041d4406d8a4a13c200cc019108900a62ed8ffe804f0cdc1be4019896e00644354025866a228a00cc0c506320064013889f0d422f442a280250552082c06280d700e201b4ae8956d14c218c496883710d790096012889f0a4a2f442a285270a3e4fe40698e3d003200a41e28027041e009409880d7087e01cc037883310ba3bac79c8f371e7a3cec77d800b1e82112c080489f818a22e4039807100da00a400c802704160aa45e88a61083e0dcc9188ee691331394a5f486782464f8a431c5252241213e0928eec8c030d3419242a980da01cc20f8bd10052006491a8ee681ab148490640c5804e0064154860100e201b406280d505b2082c3f9482d97fe13ac3199424855320b417a8c750bc622e4a3088b9105a178c3e382a90c02009400c813110664e2a416c2a905ea1804038806f00da4eec652938b1166387a154c2a910ce075442786a5067220b4ae08332909f219c0ea82f518ea178c15488b928c220b46b78bd09093041427981708c0312dc42490090c0213bc427485183aa5192300c899096e18049c38fc88c0322648078851113212dc5e888a1113e180403880730b52179c25b88671d2655fcb328862a01f12dc4108fc997a2227a44cd00f26a6214406a80d3201e4d4c8cf866506be12dc433807300e201bc5e8886311320cfc0a08fb11f92163c7e7500fa012213a806c2dd29b5402695882a8a003175c94c4fff8d0e595a627c55305ed2f46039806d08410aa65e8806f00da313c27482a8989f01bc0368025003204d49ce4bd1896e21aa4efc4b52bc5151e292854690971494425487d90fa277c62785c117a1277e2dd85b5179521f64ef8a1b0b66287a1f8c87d1cb60fc488d4ffd8c7e18d431d86410b5656141274ff5961e16f4593487da7b621f47284ff3a9560bac30e862324413f862f391b09fbf1a44a2c4fd98a5212fa7e9c55f03ca16027e8d3471f4748f4ae94eb19d62063c0c68f249d63002c0c58eb09f3f1a6c3034f958a3e14942484d179a2e40027c7c0c301093dde1328eb68e630e1c20b873090e70fbc4394e9da22644741f591229b931f0c0948dc888eb3ddc23a4d979b2e01e24bec08f012a3a724b1c97d12da14bc4b14aef8ca22bba7c0c451088611c47bbd1ef01513c662748e8d8a4a12fa3b5d129097906ee0dd93f30ed648740b9448d891e123401b4e8b80a608442ad96a688cb3a2c2328f811d1918a6029915501924bbc31481e51e32166cb534f199eee5a84029915501923c649774f8188963f7a7bbc05322aa0324977862903ca1674b5346298c5215f40f74f278d76150a49fc93d129224fc759916e9e3307948be82109e13115c23b462980a618a2783d02d205216448074eef80b2084275aceb5036206e47c94eb5a79e3e3a0adc15b201900f603f8d71007a002a756c4690871365e6cb8d8a9d47026ca264c71812231c2750c1c711393a6e14b80ed22f24bfa734c55303fa39a2749d12b2266520a740d2cf064939fe73f88e10b62237273fc5b50b7e25d273ec51d0a3224b256bcad709b213945764ad795ae137c57047198e32002a73dc1cb06ee484a73cc1a326fa34c273bd4ab05d5038e07580e31d59205e2f28817040e4cea660c1c908ce47540198cc09ceb18d431f85a695332a6454985d918a539ce351956d04f6183a738c339123939be2d9855318c139b633485390d7939ae295913e8b5f13042d74e698b6a15ca455c8ab163d399ea9589729ccb048c4864e63812e0a1a1adc6a506b5205e40b857e9cc3049c09189589ca7176c3924e4b9c9616fc2e18b6c9c9754b44e64817a32208242c347778886114440b436986d21dd43bb87590ff246124abc12312ad390e7958e1f9bfe3e7a701c63f05ca55da6fed68f121d37ce09181271221) (ReplayFast.packedGroup 6 0x93c30385e30c1a560c909866b0cda001c19985f304523fe403185a5083e158406093610b3b05249ce4063849e181c3508f9f23be178c30692130be608a42a784d5000e560c7fc8cc3041a19ac1ed859d082a2e8416d8da1175a018c08e8c0326423c6e3288ea7986e16fc5054ba1a42601cc33683330c860c7c94f80d722b24e722f9c6070bc6083433683330c1a560c90982bd0d42174c33580070b5239d42d381ed064217cca51863d067a33f469e8ff90a9e143407c8a6109aa3a9c4d68b4f191a45049f28eb313e50ace26f84e71625093e5d08e4b0cda149486b84d50666093c2fb85f907ae1934159864105b618fc990811d097a47f4791962b06264e72159c5f707ae13542f3957f067a19ac18e831f0bee0f5c26a85e72afe0cf467e94090a56507c8e487f70f961fe42fc864924be3fd402492e3095a0acc1e383c50c57048c0ea8f1a878b244c297891485672a447ff8a41136e2c549988b4a849f19b486b83330cd618ac11490430c1a181ca0980f90566093c3ca8f231b4e3fd2159d0db0c1a19ac31582290c0e504c07d85e324262e8432485250d2a410c336833309821694159896b078a0c54afd901f06bb3efc0ab8e32856709541ae82b32d05436e3908ba0a1af2e8486d90d721ca17dc1eb50e59742436c86b85fb0bf2179c33685470a56149435493c910321d64872864105b6522c25d50e5ac5a436c324866b1fab0ccc18f81cd1faa01ca86bc66b0c5608a42d290d709120e1c92c50db8a4a18f42b08de30782496286cc5a90b4e11acb294eef85123bbc1464d7d9fa227642df8d7c93b3276426b89d6a1af410c8b6462b8b5239d42d386370c56130406e90438196543a5d0c66d0f6a13c45d0502f8b7a26e21ebc3d70b8640ba81ccc75242540be2de8a1c991b2a4464650178d42181a646c66d0fee1fe480b917f191a40b69948fff129d405e75987daa01f54546464ba1877a19b419990db03ea16fc2e18ba11f922eba6f1cde3097540261b382bd205d3f462e185bd09c227da7e4c51929e93bee22d84bc97072e0c5c784cd17311e2626f87889d97146ca7a4e7d9846202c4b94e558bf20f742d444cd89be395209dc4830cd604ec297863f0999395623e81270ca24f943fb87a7094a15aca4b481da68611bca1e44cd8c9a19acb1585a70792179c266881d2791334628f8cd11b3104ee2978483063a0c8419e813b1ca938c628d851312cd17ce33582ad055e17ca6c8c13b255d2dd6113962a958f1a0c3428c5493c31a145ab492182120f9a44dc109064121461a580de906720cc73e8b9a900b0b74aa146d7865e368a154cb1d02032b1c08082a90dae36444028b1690270cf49804805900a07c471848059d8e53dc58d46d785522b1c36b88ab162e2c4428d8b0f0bb6204ca2e46d7958e2a84154890d23921fdc3ac966d16210aa65508ac705510406563810115420aa455086530262097c5ba84d50a4a034c58b890d0a9214ac58791b30bb6147436b42a982622f3449d865301a62ea42ed851d13c24a62080cac710a20aa4080813104be24846be8b6b09aa034c44d8b9b0bb639f4402489b89aa034c26b851b113620126becd7d175d248626a80d3125a24cc490892b1066176c402c7db2282201440c82bd0a56520c2a485e70d421822080c851026204045db42a990a20aa455e4851958e2a84098825f10a22dd657f94931219214649d885116e9368e01382c524ce073c9a249e18b7e2782563cefb158e3b2c6d1961f1f91368e329833d26022c5c6d18b1a9f9347243fa876316260b748d64897872e225a563cefb02622b245608ac50c9a3f2419e8ac71e013f269808a2729f2266a780d5c910293bee5508ecb15fe364489587f50ec62c4c0a092029d9704c458f4da3947253e44d74bcb82524f8a455cda31259097e4558afe83e707cc12f413182620f143308bfe878b0f1458e486f8bc61f1a41ac34d26010f160988649078a14948b98b171472080441a8b150a724d449a18b1915420b7427b4835826221bc32483c50a4a45cc58b84f317961a8c41a86692686590429f88b90c1d2f2e4379173179620d60698b1314722c5458d8aa10906080441a4bcb869a387c9a148978c9259aa422c845112e2e825e3c47b2d092eee2dc8bc6878b0f145dd851d161d2eee58e8b17078a2bfc42280d303aa1f6c63987f7067a44bca56896b17750f161e28bcb12723b2c4994c0f8aaa303a5e5cb17163a04c43248689078e28e45e58d9189be2c4a5e5c1310d222c4c7808201268a19442d894970a722c6408e93390d4636421e2c0d3078a24e4499892f0ca2137c8a185db12550f1609886490d120f1c5e583c51df52b1e56384df157d3beeb0f8fc8979704c43248689078e3bec52d8bcb0bbe2e827e4c0d3163a4d545894bcb81a62f2c9aa8bb89d9745dc4684ec987320474aa94ec7921a145c58a4da79d9636966d2844308823b1a6d2d0d708963b22038c0711b4e11042258da49d973b2c872844521b138661a68e19069d3d069bf91d31e7714fc35e4d918a7e3642782c3991fb13bee5e584df1771126e1cc954509353a8e26f8b9c9cd708044c24e319542537c51c42e785ce13022d7c63d0c8216ba6c8c5291b22588c0d34d918a5212f46c881a700b65ab48e94e1f8a7e0de4701c2d711722f0cadb4da39272135c4974d898ca2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12a4ab24d4388da575269fc22d2be654d269ec5e1000e161c62c8ba69a5b157c11681ec91e730f433987f70f4e40ec8a18a9b2aca1f0c3f688f30b72235a041c0831ab9344e6898d178c4611fc23e8dc912b5344e8e584a09a1b409491a4cc3882e18a49c24cafa3924ffc3fb94032ac925166d5860691cf239c2ef892a91e723cc2ef8944992b17849d98d0d0b01323619e8371251a55fa190c63f0641320e00385870b020eec5ea4c51ac26582c2c343218c620c84628831e861b0aac1864bd3ac1e2f4a628cfd3170130ee3428830984719a41aa8f3a9807137c5a04bbb89be13946044b979d4a37ac2114af789ca137c6054a718a322512510c3af176527ae28a85551b71274e28e89e89323147c35348a78ef2402200cc019112f225c4dc85b916a9225e2d885bf1375204e5cb85b913991dce28e8bda8be716c42df877313f21394409459b8b3617ca409c66d0b6216fc73f89eb0a3a229a408ca030b7230ca3b9c5b10b7e17744c84467a83e119c1ed45f3943a16e4628459b8b6216fc51044cd8cda16c461d438d887e00d412d421d90221dcc4088bbb13b5018e81789ae803308740318019063204cc19b93450a4e0e3406381c9085334b4183438d80c6006410e8133298213549a2852b18c619b4a468429067a0e3440a83d6871b5234099934518c6001c1c688b90a86183466c95870a690e3600380cb08d622cc1c6810b072d10a6a609345000e04642f7914d08d6166c278421d8a4a018c631903b06320874063834b0a9e212c2a584d5039214eca7e89d31522300c0248896843b018c6318429067a212c1eb880d09aa3c0410e442980c60c642928019000e10a419b93450256046409685ef05ae02dc29b91d3035110a6292884b0a9e08760318c6307ae193418c8a912076006426a8429180614dc10e442995220b44601843907b7121c2908d99021614321c6d5e32d3e107a10ec66b000e121c2908de71a7e507c0a494a30272324457b85a52c56181410e84288717001c45c849d01bd03068ab85e7102655fa00cc66d00320e2c031838d2982323418c8a9118c603041eb8d7d27fd03061c5806318c60e342a682552076030418c8a91003219b420e84231fd20f6c12691552c5e00742a79145191a124480b859905b629c42664547acfa0dda1c6c66d003213c426a838b0182018c18c8c63071a1514266841f07ba150c0e48c830be51336548866d049a330a1c6c66d0032018c63184d507160c645489345195d0e2e031838b09aa0c64106801918c619b400384f1071a10641ee84b10a5614ec45c860d0bce3254a0487f317063a9c2668a1c871b018c1c5866d003213c426a80c10632318c003841f049a58bc258852b0a7614dc45c860d0bce50245c18ea7024e002c2668973152a028c5fe40c180c60c64548801918c619b41de80c1071a3fa41c58c4d0a9a09546c095d52c5e0f6c64684910a9e451480b859905b6151c538d51114e10e360318c6300320c64548866d09aa47f41c68c2304aa3604661d62f195f151c646ceb322fe1474618c515129d151e2a385bf27fe2702611c06309aa0c645488c630a9614442a385bf2b9627022a3d3ff16b50e3633580070d1612c429d8537117218340ce8ccd06f20df449b82ff01fa0e3402d8ee68963147c2a5421d861e0872214cccd2cc60dd4180821c803312c406a866b00c6212c63183d70c9a1a0c00383191522149425e863d0912151c25f95490a56135411394090032179c601936b1ae610a22a3c06306322a4463183d70c9a1a0c9a28c230a8d158619a8c30896312c42b080630632212c631852504aa3604b17854f00c60c645488c6307ae19343418c2389aa300a258c5470962152a601d1431d8e170c817456180c60c644258c6307ae19ac243852124321354601852b289250242f38d730c1a169416b8561195e3604ab981ad1b31300e290854a9743001c127cb7105e9018e127884b00c52e6632488a11949087610e860c970727fc2df8c228da30d4c06f459ba6c2107a172c6a30c11087693a92e3033b1a6c307413b8d2e0f6c2cc81151f29045e64a8fc080c7093c03185f70bf617e42f383e90cd619b400383330276089c64a859b022e14ac5cc84d50a8a5024753819d2c5a1b447ea863b05ca0c4c5c18d7b278e2e84b4f8ff90392068c10e4ba1883e578c9ce4b8385ea2e0c106866d06662d6ca768d1720951b466898d551ab2357c6a181b500d603cc229847701260a7c3684b99884252848aa82550717147c2a7411780c604ec33683330bf617e40039345071604cc189830f0a961a8428f860f022e07447fc939c93a7193478d45f3a07632348e493e51d4d0e2e031824f268a04ec2cd8c950cda0ccc2fb85e70cd6152c34b869d0a3e190c1c5831f067a17cc2a6438b80e60454063849100420e2ca37413b8cda0ccc03185fb0bee274c172813b2c5a0c6c0e6955c8277153403185f9049e17dc2fd866d0666274c2a5851f24be1a843078511268a384426a8415083204ec099866d066616fc5308b2726b233dc6d28f6082772e6410e813b136d2e66a7a89f293a719b419980630bf617e42fb85e70cd6001c18e832119fa072c69e8149006604544e9873f0a3e491a4e9c33d0a9a4d142f9c4d52afe0874753422993a616fc5cc421d9cfa4f942df87f713fe27c43d3821c80c7) (ReplayFast.packedGroup 6 0xf5a080c66d020117f69d880192565044600c836702222b0452d89db0a6707e4a4d41d183a2392a088c01915de04421b3c0190cda16f408042f99d26179ca5e95c683a347243fa913119e63a4c231833f10021de43b187f70eb22134a64920305f252441b381b32a3904ee00c89a50b862b02088c5c30b7a3f4408889f705ba217a088c019133616f44d240198a66044400c813b076a1784b2586072ace53ec6d5958e827714cc08886690d120064323866d000e07442fe85e5040e0824a7d813b175a00dc45086431a7e15ec3008109263d04ee2ad800729f615fcaa48227027517f60e8811100321784299866d224a07a42fe85e10cd21a243238007266e14a419988ab001a1e2a2fec019022219a429985e1224a07a41a9964b0d12308c3e3814906760d345de41d18a66044400c86470cda07442f095d10c0e320c31e863f0abe17f4af988af0c0205145d048af803214cc0e895d10abe04442f086072be617f431f863d19061a24323866d000e180467e8109028a2f0c3e3860f117203e44574bd399fa589c1924b998c7a14e46e880d694bb146428a8a7289230ce445141eba24a476c105849103d50b2e165833506f1016602c805d0359285606c8072870f156c9c283872a9114ce08880190bc2181c2fe80070cd21a243238b99142a15ec52e85330762190c5e9835517424494b1f849097a7191c34486690af6001c299864306a6592c35e8bbd022a4b3a5ded2ef064929765cc8a1500c2044400c95630416178430385fd18462e8250ac1110032178430385fd06a6001cb2586690d12191c33693b30c7e157cac58d3f177a297450a835519d6183a50aca1527652ef600c8111173217843038bbd17aa1adc5e94bd58cda13c42a64bd382220064b2593b306a619b450a4bbdac96178433486890c8e0d349a191f903d634fc5de8c952602476a5dec63f1d024c048924b99822219b400c8669000e592c1a995d10bc2157c69f863f2ae2297450a86070d6e183c1aa80df01f603e431e86890c8e152c9a28de9066633f4288813314c21d44a7a88d494bb0d4c3348c7b069a4d0c06f81cd064928561998d2c8c0319a434486011bd10d4e1a985ff26d904ee1d9813a93b31a0c3428c5693a3278c28e88d4938b146446948f393a227144e38c3b13910f16318863f0c6e18f432380110212052406c81cb1a5907462ad866b000e1604a9f869507760eccaa58b988277156c1dd8b98822300642f088f325a200642f081d1112a04ec3238007102e007430782d522aa19b418c83330f060f1c099921f0c0e00cc479894509aa30f495f8c810bce11bc2a5851f09525024abf833d063604443a883c491e700642f081d102760c640038817112a191c33692250cd655b464e8cc3174205141998783078e078a254c2d9095216e4624929b184912a64ff929b14290b6647185b912ed04ee00c85e103a2181c95f860f000e14cc09d82d92b0603ec9c785e1244a19acab683b90762449410594051fa634349c29285082a3e542a7413b803217840e8860718f604ec52e846d07164554479841f076212a2479c0190bc20744303813b14ba11bc236854d0716152c28884d5268a001c44a912517aa4ecc1cc88f2895300640e885e10c0e31ec09d8a5d08de4d1444a85870732251426a854b0a2223ca1c5c5e10c1e00741dc958d1a790c3e28f89d8827731ec2f086070c1e001c2998647244a19acab68c9d07160ec41a5951f001e4e147e0831d027634ca0e8c0190bc219b400381d10a4a53ec4738bad0952081c45083190c1e181c16a808506662dbc3c187c7250a57cc2f0800716e209ec187858096df14946b044a9803207442f086070a4a12a46b08a5d8bc24b424ecc53b0a95239e00e83bb190622aea7d8647000e15fc31e86370c623bea254c5e129f619ac9f7956d0ab65a1a163c685058d0c4e1818d4a858f1f6c99485d914750746336801903361784254820703a22f4caaf8bbd0c9a0b1c307860713b207dc104827b06260e648c494b123a2228c28f88e68f2f345c2504313895200642f0860f05aa276427d82090c0e0af4336819b03a22f4caaf82c7040e34fc455846d06661e5c00c857f0cda07b419e84f10625276600c85e10c0e179c254866d033607445e9955f058e081c69f858723124b4406d87972cde55fa473c7971a2522ae2f080070afe18c45ea92a5066657723cbd55f1aaa276426b91d8862755fc8e495db10024fac5b7430f83da072c19042c7803217849d884e5191a4c020e8c0190bc247e49f7855b2312595464a8797246a00649f7838722fa17e4ab6866b270a18a4323800705aa09ec5b881d1061e24dc94e928683a319ac9c28049250a228c18083130a3e0614163854503a112a600c85e11ab2006491a82bd003219b40cd960d192a17842af8d3f177a2f4c34188e707320efcb2480550952355452e88ab13b216e41228239176204a46d84bbd9066170c2db883911b912a63418c3d228632bc254956508fa04a447685d912c1239e15e80190cda066cb0683e317a61a0cab381f70f26297427888e694bb19b45de8d55115627642dc8a5d174617643d04d558b8616dc26d8a0491cf576c41993ff1aaa559409488e69ab300d4010820b0e0d12a625487f70ce6472430b8a9b235d248667e8920928b2514aea4d558c9a525a254c7a70fb6)) (q (ReplayFast.packedGroup 6 0x11bc16c854d09aa0b1a111c11106ea006491a85e10c0e4b4423785e70cda0cbcb03854d09aa152c352822306ed0dd608883750b3517ce33688f686eb018c0888a91102613545cb8683003219b4106884b065e17cc1ba883114a61a4ca0a87612625204e031884b10251dce3b9895091bf20e44a948138cda23dc34189608b7f204c2d885bf139d0dd65138abc858f2a6c00c8afd2bf20b1c51189d886af234c2eb88de85f323fc2eb890881830304594411180c6212c00c82f906ae044400c83750bc255b40fb86072982135447e949b135520de2f0864723250dd61ab8511106e0dd24d5cad50a322b8a47ec5e72b9250221bac37517063a9c102882a86eb0064088866d065e368c3d0837487af550452743759e0204421b3c32f06e90d5e00c836705f317dc4b5935105f214fc30682ad06ad0d9e088801907ae4fbcab6839903ee530481d84d506cd0f5e088961f07ad20ae00c88fc87af239c4b0436786ce0f5c4154961952226aa4a1c60d255a16a2482c90512b214644a549058a3614745f148f7893216fc418c46322fe14744a844638a3614644a141c388c6070a3d0c7a100324e242df8b088f4327042df8b5a8c4b006446585bf12090896ad38a750bb2307a088c063044a597cb2593ef2ada0e6475281f70ed2044400c85330a2220dca4d45338a662b2c28e89008a67146c28c88fe8933274428d89c4822300640888499147614ccab2913714f114ce29988f70fda23b2299c2dd2cda04a42e184d72956175c5404499946a28ac51684d706cd0446088849905ba5504a4d876123361e8426b85330c4a25823d0d565184e1a4a299c12909ae002c73b80a30bb22faa24cc0190932240448488ff12061a142ec883089331264ab28adf15961a143d044998252002c17780a329561764569411180320444a648761233614cc24c88df0c4b1a142ec86c88a6755944fd86850d251266094800b2956028c2ec89ec8223232c4cf81111339089611284990a6616fc478851d14d114ce464851d130d126628884990b7e18942a784d50a65189600c85cb920a147456844998b9612644e988da8933189432985110d1e0804607849913a118964f6851d11bd172e00c88cb0a3a2672112ca91044a2af42e585bf11e2278416e8123235d172e52d84d5044a2af432988c9131e297c4c986c9100e0b742aa919b05d6172c312811d13124864ad8898c94b7089452d8abd803228c42df897e944f083400c8abd0b7e1c8c5688a2712092af646589a5133a0804513c0a31d6d26ae00c93ff2286194c51389aa94a74d640998f32844b294c55e85bf13c2089255eca5f0d9254cc8cd931311b52a5e16e8129074a39da52dca5b25ae297e34289bc94b7194c2df89e12285294e00c89990b7e2aa2513c0190e46458247ec9ab0b7e2bea473c6830d0a521c563449f8032127c56d48a18d0a2d722fec6510ca62ba2060c5df0bae2a5a031c0c100c62c642dc89ae858f19cc16387f68277147c09d45c38a3604a497d413b8c622e62080d40b0335030603185c30b6e26ea031c8e7020219b400c85fd0656156c77980c1040e001c88b88a10bca53ec32496130f06018c33384ff0c8645b47fe406391ce04042ad8ef30182179410396130cda00642fe832b00c6097c1ac8e2b0f06098c2c487c7027609ec83d88b71d3642aa2fec5fd11cd09f6336827c91cf19b4080964b0336018c06089d72ada07dc2f080190c0e17e4a0288e7144e135447e8ec707b64862513c0630202592c06093ef2ada1784336819b0c0e17e4a0289d70776082c89281e519a23b1c9ff8b1e91cf19b40cd88e693af275c52985d714bd275e2ec85df174923f60698bf891cf034c5628a2711fa2aec2ec87a18f420af491a410180c60064080485f927614745d4444d8a72113224ec2550a95113675086bc80c7170c06080190cda001c226889f0bc6149403193ef2ada081c47381f71142314419793b10c0e1e0c2f387c7093a12d42738359219e4e2442f449d8d4a12ec26a849c8047008c7ed8e4d1c8122beafd8e3307fa437a226c06327de0e64336964b0336170c81d88af09b6102c4c588d7089a2792457d56d03ee0064a4d899891573f4c105483392ce14544a143a98a2e2fc217cc0070cce59042fb896b06a20ade45c860c80c7170c03142858266002a088c0a30252002a060c0c10032592cab681f702220ea445582b716d22edc55e89d705f20b744198284856f170c15b48ab803220ac41291c90b861fdc3ac82f887530304088956d03ee592c2f080190752138426b860716d62afc7f08bc0906708f43ab876323190ea608880c12ada07dc9f783990cda592c0cd85e10c0e179c45585c301a620cc1d495610bae2e743f68ba89157006424ecaef0ce61fd4898849d10bf526c4d5484d95b21454565482ba9362b8a412d49b133d1806300861b8c361282300d5612316262c2ec8a06893b4e24357436786ce188c65743d7953655821b3d3c3239104462fe811085f3532455e42b789b627ca0e8c51f1b3104ee956849d04550446b0680c181824ce434d81311fa216f42e18019027627dc329896b26a2199c2fb90d9056e14ac3448a0303ea27a49558519104a20aa060cd7d00322bbc08885e306ce07445e68ac101822db433988010ef20be20e8c3d702220d9c30085890276170c0e846018182) (ReplayFast.packedGroup 6 0x49ec44480c7043d08161028b7e87534c4c4ae439b8ab217ac1e8859287171a246454177829605dc934435f8bae23a210ec21d10f903d607a8f08869f18b46d9429d81e60a72146c0f30519088e31a8222860f071c66442d9806633620a3c09112f904f61888146809f1a6434b804f00a206b2033c06702790b3614b87c0830701a40c141df80aa077a161c0e91a410aae1558c808517194c14542b7857a130a158c0f11fd503be0db80ee854b03c416142a18a2a1efa14ec4532d290a360db81d684ff146467842758736155c2b742738cea1fdc3ac87cb0d0a155424d93468453139426f8b3082730f6c21c80db0272119a111c641089a5a42103c1531fc507ae36492990f9a184c32886530ade2b9a0f4c5272c5e042c18341af829622242459424830f20cc28e83a8817f3acc05f851d02fb145c5ec411191be20e453840c18182255428c89468183146c28e8bde817f1a3c7598c31127d020e26f8ae680c70b742e1400380c6020c06085e3000655c45d0853f1159000e06080030106178c3038b6f25a102f61da95668007030418c80830bc6018cb2e889f0b12192400c866d0656000c19c8529030e17ec3d083591aae35ec05f400381820c6433680190656020c2f180632cba227c2c483e9000e1e841ac90cd017a000c2fc85fb017e09ec67b8273255a2dc47488ec5214641ec0d7925f011e03a4034829d2196114467a40bfa19a178c1318ccd215607a40be80f520f6076414b81108007433418c83e9000e18344a190d3059a0b5467b8273255a0f7422b80df1d8a428c83d81af011e03a415080690006361c715844b0886105ca5190f4817b00640608319113e0d6404185e300c659743d0866d0656412c05f8ccd04fe3b1402290cd01d209d485180bd0bf22e840d7858904c607ac83d806904720a74158877708a6432ca5190c883d700640608319113e0d6404185e300c659743d0866d0656412c05f8ccd04fe3b1402290cd01d202f42fd85f904c60fa4115803508723e0486540bf8032030418c889f06b2020c2f180632cba1e84336832b1aae1f1a05ec01901820c6444f83590106178c031965d0f4219b4195904b0c1a07ac00c80c10632227c1ac866d0656020c2f180632cba1e8486690d308ae183416a8589000e02f405f921f16e241ec76281af054a08e40ed808f01d21bf20f5c2cd21a6412c2f1965d003e07ac51b90cb294616a20f5c01f076e098451b90c7214641ec2b585cd04722862088c23d1971020e08880c10bc6018c00c80070632020c32388170066336421e81eb01ba036cab8835f00920f1a041c083112d07ae06081eb18ea04441038689078d081e15b80838cda006406083190656044403180070446191c40b8c9d040e00cc21c81eb146e020c1e342238222587c06081eb057a061c2f3889f06321e84abf882b0da608a20f5c2f5018107a6b52822b03ca0a220c3d505018102fe30680c1059a227c2c4831904c60064b52822b006a076421c87a106b2433486590d32146115c05f417d9af23bba088c0c10222031c0658ba0822305f406d80c10bc6001c08884d511661532088c0630182001c0888817003a487c00c817d01ba02f411880db0bc655c418c835f07d222cc2a5801915fa147c254866d00320cac0f4957f102a4044762907b219a03cc0478069054a451a088c0190182178c031817d2ae202f418c88e70be6166c2df818709aa0bd430382bd08da10741cc81110fda127c8079518830f03042f1806302fa55c400c80bd0b360c642df80c10bc6181c2f38e93044502f606e85e30bf239543068d730456327c05e417d8182178c0318007051a1a2499c81eb05b2191c40b8207003a00cc90f8187087205f429f91550a9a107c26a8399069e1a9c28880c11a3a07dc00c82c70ce61fdc3d38797104a16e459b434f8a7e59f216cc28d0182178c99c8896851b030416c80190cda018c1468aef0bc60adcab681f70c0e179c1a78b7d15ae46c426f8b48869f37cca4b42d981820b641c5801915de178c3d086070bce0d3a1c5ce671706202c753434f8cda55fc35784d516fa229c40f42d9803209f406042b78182178c96841e9803207a42dc9388851b001c40b801d040e178c19a82d322ae487c6bc828c8447127cb47862483d7178c0038b71178618220f4caab16c1030616c80c08223133440840c18b62178411180630c0e55c43448111003219b47d6834f056e53049a283310a8e13543598539169e07a4ab38a610732585406041e98bc2191c0f481eb2b160e2a1a7c019044616c42f0860f069e484cab8854724d219b419881e2869f088c2d885e12ae20d3a060c019058e19cc3fb87a70182450c2dc86012ac905f6247854102fa143a060c8a10182450a3dbc7b71bb632ac7f245b1822216c2302d50317b6145460945b18b6218143b9cb350a322c9a302c5b11776181454887728b632a442d88af716522ed4302877380320b1c8a142b7800e0cdc9a288130a7e14f415b446388c61dca302c685250622822a3c0070c1e4afc9098ff8869f0064336832f000e0d3c351837d0c0a22e429f9450869f001c307860705ae1f141a7854690271adc70f45fd86ee59041a88baa858f193c2fe42238222088c16383758bc2181c968846f26890b664258062858f044444b422380c60dd42f088950222088c482860725a2))) (q (q (ReplayFast.packedGroup 6 0x166e2d192e48adf1e5481245578b1a230a1f8cfa327a5008e01183f08a8f395c71285cd1cbd15061fd90208a1f447c88a85cd214d142e3a4872b07d61cba0b7c16f2035133645784cc8937326c24d8fef1c65133671c90eb07ee4382261cced25ca535225bc07d02cd12a64cf814113e5127e1d194b52691126e9d783eb1c59092e39a824a865b1a2c29188a282fb0cb40be893c891f123c28e85151229123e5928517121d083e593817f8a3a245a06bcc230cd2147c29c80d7041e11a421c850b006605fa245d28719663292236c65129d1109eae7884c883f19c43fb87f90f96109a1eec61f094d0ea604d8097051d0cb62eb902c85fb178c98e42b385ba2f2a12fc86916e23df406f40bf8d2202fa12bc5d7164d088e35286a32cc107ae24194e6835f088c32140838a0a072490d4015802a020c0d784df15d506be00a84e509be020c32984d5000619b460681af0ce21fdc3ac832d262205547e2408384be00543368ad7002a097c04184e709be135412b8abe810707ac00a84df04be000c55984df12060754041851d1599020e04185d50d0a4a6463982c726662bba0f5c01504be19b456b801509aa097c26f84e703d614a43428003157e0ed49038acd287e04742eb8ae50a2a4f7a0f5c01504be137c34284d50006020c2ea8acd03d614545729219287e04741cc923683d707ac9ef8399023a3f6212fc25f04520052139ca5d14c9097e00a82b3002a097c26a8257876a095c92c425f8a4a005427384df04be1a141398a57181e2ee2139c003002a137c1ee86530ce21fd489887f704be1a1454888ad0a5633cc1398be7186e1f6c28a8539185109ce32982dd04e50aa61d284b684bf097c00a800305fa137c27286530552253217ec01509ce137c12f865309aa000c33887f70eb20bf41d49313125d0ea62f2889485fb000c29286530ce21fdc3ac83a925ba0e64a9384be85530b74433425f80060054236825f09ca137c329867110021de43fa87630fee1d6416e94c9262205540af82fd06d608d44f9425f802a139c329800308da19c43fb87590672192415485e5110e107c12f896f02be4c4220fd52711050aa600a84e70cda107c154446d802a19b45be866d07ba14a419c841f02010f7616e801509ce137c32980030cda0f74154441f8c920e2c1e388ad06b21a2ca7e804887bb2e1c139c6710fee1a142aa92dd0fe20e6420f40158006005413989a715720f742268a3287bb000c00a8273134e2ae433a88010ef21ffc38187f70eb20f7417c890887bb005413983dd15be3f24569427384e6005400186530cde1fdc3ac9297262109ce13980030ca619bc3fb8759002a26f4aa08a4687af27b47ff8a1084e7000c33683d70006194c33787f70eb2522400a866d066209cc60f845713f5119e3ac845783fa532217cc1d510ba04fe091845705dd005609f801505f1113633a88010ef21ff439b82c1254607e4125815d1fb90be60018a9f133219d440087790ffa1cdc17c8fdd2c36289217cc1f9144904fe00a844d027e1a144cc82f91546000c63688f885f3000c33a88010ef21ffc38182f90246075442e8fdd08af09040b5444d802a2a7a09fc13f000619b41ebc331089904fe00a866d0662000c09f83dd08ae2b6c7e48ad084e7178c19c8272827f19d43fb87cb134a26749a0813f1336267c27483d688af15542ea81fd2385107e23d9318840b1d0c9a681ac802b005410280030ca619bc3fa87630fee1d64a6481f72ada107c3ac82dd0ca64c4c22b81411225115e17e821b1231107e3ac931311990bee117801f23d1005632980030cde1fdc3ac9209040a19b40018331089a194c33787fd0fb21fdc3ac956d002a0bec22b846d09e2119c827841f05824214a1c90ac88db52244d944578cda08140018331089a55b422b42fb8cda08140018331089a0054ab686530cde1ff43ec87f70eb20becaa08467948a156410d859714720f3c51f42fb840a19b40018331089a55b4329866f0fee1d643fa86851376156498894e7178e156429380030ca619bc3fb87590d0a4c4417d811d077647f410f939c88af000c329866f0fea1d8c3fb8759135a0b74aa08a4d0eaa294200ad56d0bc2181c3078fad1a362ab400a80f9214111363238d69078d107e11b82351c6a20fc85640158ace0fa4876956720a642248fe8e39002a43aa139c5250f8e107c2268d64840b000c13982050ca619bc3fb87592626245a102c003040a09cc22b86530d0a530c3b9914288af19b41988d691ace0f1a102c273040a000c329866f0fea1d8c3fb875905ba0f7422b954d14fa56448d6920305fa0cf454a821b12d62a3a22bc27313710f7633683310672178c1ee83d70f8e11368fe878284e7000c13986530cde1fdc3e593d30baa1a148a181fd2c290f7629483390bc6107a102c0030ca619bc3fb8759040a0f7400186530cde1fdc3ac820504e6140498842fb8eb20b74ad0427380060bec288827285f7000c2ea86852525081600186530cde1fdc3e58759040a0bea1ebcd631aca0f1a17dc2fb07ae273217dc98327a5081600186530cde1fd43b1866d066211345c3820502820b741c58b0905f5113629385e30672000c33787f70f9617549e993470732107c0fe88f2883f1f1c31c8783097a4c649a64205840a2e1a1eed31312510f6e1d184a487a3125ca3b421fa4d2) (ReplayFast.packedGroup 6 0x574462c8d3f03d902d6ab680b501161784ae88c7b0aba217205ac08b017a48d4169923501160acc00186471ade04040998185069a0d2c1b7903b0bc255b4ab38c590d66229c1cc841b1a7e02d4664851104b906160458101246a35bc15986470cda1784ab695d12ace181c62c884d0c6e18fc318935f0732106c69f8325063a33f46998d85017e15149a18184820348d46b780030bc257443038927059d022e045883b0cda1ed4045c66d01160cdc080923505a60acc0458429246a19a41a683370bc255b462c82d71a7e559cae88d812c9e18fc73c83248853022c336819a878b14a409681ac82df149c19b8428811755b491a82d3246a022c1e28d6f000605ba1e2c37106e6221a045d23505a6022a167c133215241c47728f8b04d23802045c08b2acd06165a78133000602d412e408b878a4624ab19655246a0acc16b82cf011608b40c2836f03da57420c2c5e1073235bc15980030c8e0ddc359834d030a2d3c05a890504b90f168c495632caa0e6491a837106e6582c6b782b30006191c2f086b32a260b3c0c28b4f009208b405a92310a220974427863f2ba1097600184a1269e1e020f9c66b10fe097455681f301ba16ba111c583078a088a453c647245a1602443c5e10f8e3a447ce80488fab5774967831a86430c842c044a1886a12846124781abfa104445340b58c9a4cfc3fb87a7016914ce28e84e709be24ba270c4e71d450f460938b3285670acc163833700290d7e1979052820314a405e8100858f178432394610c6e5742159c2c7000655b41598add06be14cc5658adf0d0a40021afc4e107a213541af801489c30f44163878087a30b1c1598c59002a0f446588c850faa55b400a84e111a91f56001956d058e0acc56e866f0fee1d6498944e185a608bc33688ae87a3000cab682c705662b7433787f70eb20f443ea851d09c11f5644388d489c3000c33795650ff2239a1e8c9e30be62992159c3d109ae138426a82b3002a0d7c55f43d1858e0acc299956d18b208bc00a80030cda0f441698cb1190a1f0c45788ca8f8704a425043d1858e0acc299956d000655a41e844a1a5fa51ec33743d187a21fdc33786170c9e170c48343d18eb21e9c3e184a1119655e4472435faada178430795d118f64afc30383190c62350c3018e191a9e23ca159d56d18b208bc00a82b30006194c33887f70eb20b749f1812906ae55041af82d3196232143f9435f86be23d2159c2dd0ca655b416380030566030408883d127c50ace00a82b30006194c33787f70eb259b43d395d12ace0c641cc93b523165174466813b12c90ace00a800309ae0accab685e12ba20c6430385510bce235c4af87d511d923ce79d8e028567000c32982b291df04a49ef48e78d92237e3428b38919b23bcaa088d8918703ec14848af865e389a2f9c653238a5502163c0bd0a4a005416383350bca228c31b8580858f0b1c6b78015000619b4197816f82de559a163d56d002a000c336832f058e3a940b7c16f1d9d0b1e29280150cda0cbc45787832462000c2f982230b0608bc163811d0c7a389c25c84d50cde1fdc9ee8998915f582c9a6822306f904e61688138914f4eac4ac447581d211d2450c6a50521225e590918b1645221e4759541120120ae0fc90788c37186c3ed40b5816a20acab293b514ce175c545487d88fa235a209c96512ee0f3c20948738bb6177451448698bb617744c3420f8c9a1a0c1078a912531219e326868325224a643fb85df2a12176c4c345df931e177c4f4485d89aa2512427c6691d02529a368c84b26990d561aa86d0909b18f42c0483991c227bc051899484bf178c12f4833a96e3002418cc79260120aeab285df0bb24ed45fa48258436050442747e9977e2e5215dc2bb0fd1207e334831f259e1af23f5c9310fd6002a40ad393273120460058d9d02a63a0a0bec1511ba502d68ad866f01823acc3fb87f902f900fe01f80b490131c6479747f198462f0a3f6c51d105d1efe53787be8fd3523cb1685088f8b09440ba47c18bb61a4a3dfcbfd0bbe2a52232c519294901c6206807102a61192119c0dd0465187e7b98fcf02a240721b6c36d0c3e371a3d0d2e50c0d1e4e3c9860e86b70d6c1f244eda5b613b23cbcaa3067e2c02246ce8f091a14222b8c5530b2649842b846d38d164e32365c6d30d9643cc20090fe8da7440436991048eef3b54882844b21f90fe6341868718350fb63bb83f907da44441f9910c8eef3a74439910f07ea442a1f6c3ff07da446a3aacb3d16060cfc5524737923e2cbc0518a4a8e6b150c2a646fd82b23ef2369c3eb21f91b2e1fa83ef21ed1ace34589908d1f01f44f345eb992e1fa22d1c68b2c490d8606383608a8306c40d986cb23ee1baa103cf8b040e3972208c5eb1bc1102e0c680c4846f401411b93a286db390c0ae836c880f1fa466a8405880e168c2088405081639121fdd5db07f64f842a0440d9b3636d47ba44078b46103420383ff1cb51036724840d2221168e2d1868f0802100c72e468f9cb210248914625a4be53f46a0461f9bfe3772300d26d0de917ce2f0855f0b0917ae40482370f6d16a62d48e148b9b2fb4602852f17ed16fe8eb8a9c8b1b16fc2c6858f21c516fe83f858b211516e687590dd08963b3a2abc5571c2e162c71045b1a13242541f5909e8b5341fc1fb90828b47444c887840f1c8d)) (q (ReplayFast.packedGroup 6 0x19a4218841f0862176c20980191dea0ebc1f8811d073203545a792990ca226d2218c1f1082610c428e85150a32035c4a74431882600642ed91391dea07c41f883a50ad2237c94c88070fc227ec214c6150cd2035c179842d299e44fa0f8c413003210a40f8851d123e123c09c891a885307c428e8519122104e609c8292835f19240d7441f8c92123c0d7c487027606ba0f8c5db1dea0064a2e83f1075e0e6408e841f01aa31340f8441f8bb600641f883a528ba27fa209c0b500290fc620f86130c223bfa1ebc51d0bb62a5a1ddc6830d910ece16e8683235d0ebe9ef86110c3a4f8a0e9c4bb1bc6074c25c439b824e21aa1c9c52309190d9e42984ec86bf196c1cd42cb81860b2a0c9d27d0325070e15381c285271484149432d81e6451a186c18905910ace1718cdc83bf0ebc0ef427d861a0c9205ac0b5000609f443d82b3069a207461185ee856702d4001827d0cda0acc43d833710264d12159c87b06ce0d4419b93450a7a0cbc5d5427d856602d441a827d056702d41af834d1cda4d0c295943d0bce0cb4159820103fa44244c3898b13d6264a159c34d1cda50f42f383930db21fdc1598d010c2e19bc114c4d5101a08a2159cb45056651121c9ca4708620fc21bac2dd13310d7e008832d06be08044c0435f8cda0d7a1b3c6bf05cb14f429f88b905ca0d9a196c011016a0cb4a1e934301ae318c2f3852b16ae2c9c5aa8b4116960dbe2ac836189060a82196c0111372290c5548c030be50b1648b8b351682135c3e140b5800602d2080c4d51e0902d608089c1058a02d20f8d5d92531069628c888c820302d408080b5065a07c41b081a513610d863268b2109ca049ca4b81fd136107c619680b51962321416985e325221fe43fb83350bb60d843e381f1034a51ac1eb873b265210b446c43618bb60d2e77a849928b90cb605a8011065a06944dc432d88c6245c44c8b34858b19b41698cb127624c04126832f060a1fca0d2c3350bc60b4c0d28cb10f8e4a9c64286010e11088e06482228567137c5a2422386c20de2107c32f004d04061698119067a57248f340b58022040410780b50f7e00648038ef5132d02d61078101002202d400c8e9525221fdc3e58a910446261c0fe93d314d5088e00c8e9525221fdc3e58223109626149a0899284473a5494887f70f9607f41c98577023a0e641d08f19147102d610781010032004405a91771dea0044111420f80222d6c08080111486083c00882b300324a443fb8759109600444dc8529066e07e4177811d034e58bc67e8deb162e01f46f681511b990ace00c82b2841f006410742b385661dcca2e42b38d22088ea7a82248203000c0808011056619b419782c504450be698a93be816b02d434192910fee0be474a8987131214643ed42f993d227dc28c8866820319b408081fd06bd0406080801115f620ac54a41018cda040419782c5a9820b1426a82f8820304040088e95041d0be619e8f0082034a443fb87590022040494887f50ec619b45188a6905ba2a4417c8337065e29f4643837685f3599c47842c7874a15da159c997200e2872111c0b525221fdc3ac82230db22324989897e8203040477a4223a5221fdc3ac945d0b964c4ca774185ab5a203a080c45710e502f69ac82011c0102d643485de81170ce41964011aada004405a852705f21a2424882b30116000c3368321017a2d3c0808857030a216c94c41018bc2181c3348c23064259041a9934501be1cfc1998100802302d417c82b30cda022c1a582c704460d4c29386890922582c1998011005a58441168e27108d00461d983bb0cd20d4c29386890922191ca608bad096a12ac0088cfd03464aec91a434b816a19b427894c0864314e49a240e981d23e0217cc37501690b3e0a98f98830b194432788ba816b0acc04580b5030a02f42f086470cda308c431822307760cec199960b059e00ac097859c859f19a4b208c2316e248d20c2c185016a02f491c8185016a02f42708003016a02f40c282cf0a665172167c5d70642136c58d4185830a02d405e85e101160acc001866d059e161411186370f8d0b3e59782cf073240ec61e866f0ffa1e3c636893b0826238a167c5d716c9088e1998222830b02d40018c3d017a0614a2e8c3d0cde1ff43ec82f90a3a0b3c59542f9987a246c489891928d224320c2c0b5000602f4045866f0ffa1f640c285d7059f2c8c5949469161d061633788010ef21ffc38187f70eb22c2c4de82f91235030606087f70cde1844aac40c18f4e186a05ac2b30cda02d412e80c111be000c1678184818302d4159866d0182097606b80be8183000c06084d704ba06143428b4484bb135c19040c18006030412e86510cde1fdc3d3882325261a1495040c18006030205ac22901690c8659185d7168902d605a9566859f2ce42eb8b208183097436a92a10bae37f205acc3d000619bc3fb82cf016a03045909329122102d61cc8c3d000619bc3fb87a7016a2ce42eb8896859f30f416785190a36243a167c3990cde1fdc3d3918b04bb1f0c48941ed86761aca0c2d2990ca2193c4af88ef181502d68ad945b0d0a309c3e1897a811755b404580bd063202d419b808b0566061491a83711a8e0cdc2f08c7b2ace31641908d81174e042473c4185816a0acc19b85e12ba231ecab38c591a7e18fc3188d81064a20f473c41018bc2) (q (ReplayFast.packedGroup 6 0xa4c16182cb107e4d348f4801d0072039c82c8eb920824154113808f08020c2c967903320ba01a414b832c81cf15ac8588f691da20b14135824303220c2c073829721190b2eadd808085870204add808102020ad48fe953f0cc620fc8f4801d0112031c9a68bff02924f2c11386cb13b62ebc12181271ea90a4e0408101056a47f4a9f86170586089c162856b2b7602248f493cb0192007c365822b13b608e414942c59f8e05447b442c3886e020215ac8210101077e848815f1e8d04060408589049a3b5482f82b5217209ac0ef909302020b0c880841927950406883810102b20c2c7e742c3849a3b548fe91051b2e43f215ac08101f656ec04441df83b60b3411a8fec810302040ef883f199a4d342e2860083bf13bc0ef42939e8e05447d841dfa752077a132c1ad0352042cb4f4253930622940fc8a4e83bf020412681df229a046419441df825649ec0d1408181021cf4b0984ef0a9e1a941bc81de81030934129867723fa13bc9a6808923d217bc06480c7003e0074365822d0292187c04083250c7e22742c18e97126623442da89348103022406391e9003a0524065934d06520b2c0404253a6a6467c33286170256319c681854f0196147c39a41f3a0b6057c79a408180a60154010801f049a032406380cb01f602041bc83e10d460ad4628825b1d2e50540f942279e6a05447d341f3a0b240f482b8eb91f4e415464c8fa1058504b606480cb0259077e9d4832883bb441c0af8f72825b467c33095f6825704ac0a881591ee104ae778815f1f990406883816302be056471f8f732d463f3a076d4f314e902c600180378cfa19ac2b380ed0672040401b80b505a601842d08c8b049a14b201bc0ed006e19b419983390c920f1c31c8783016221948f4410181da0ce42f180370a521924a8684bc81db159c548803701da04b40958685020214548848293064253b2080c3f102024a4a096d0071dea261a095cef509b503b62b38a91227100de0c480370d320ce419b81a10cfa19b41998567041a1924767901b01ca1b4442595e903e61b940e58584806f04ac096867d0c92159c3368037095e089c19980ed23be285c10894b10cfa162482981dd069e123a0eed0f121ce1174852942703ba401c12940ed8cda159c33e8037095e089c1998649025a0e6408e85290bf635a450b8d7b2cb208440ef9053214a42bc71c826503ba03b4120923718d1077e096915523d2030c0ef4227825604b432482c50bf617e420f40378cfa14a42b3866d006e12e431c8227016a322c10642278a5212e42448639025a192419984a7044e351c5d940379a8e04b433e8037095a477c095864909160b6c26a811d238e19d2162c2c5016900de324867d025a04ac25685670cda17ec2fc841f066617dc2fc85fb0a5219242b38037006a104c1308397018e49c412f86e50ace0c7c31d8d7b214a414c857826513010e5e01785f90bf604b432491550f06037ca30839703924d1201bc4ad1a8e04ac096864919222eb401b8ca5044e547caf794e0883f02d478e820d083e104c2b0951f015e2142340cc911bc919f610780148ca707f4735464d84023462173c2e722d918b63b884c90dd518ae225914900f111ce1f584728c37024c9974617829649a400e80c722a915963a68e230aca1cb40af8dca8acb388c2b28dac8c2b33b42a642078bc6180a0b0c20702aa05846ee4613ad4a50e414344df89be2732301c24d11860222156c2ad2351180612681ac80e301c455d89d512562e6c5d18825173917ce10d81411dd917c67928dfb02a63e6a2f7c3e507c6032c42045df8cca19f225dc4bb07c5172e5b9862b127116be168812f175a226a2cecced25ca1ae22c2d0531d9e429406290d0881703ac20544a78c66129a2bbd07f08be421a2b6c7eb0f760fac7588ff11d623a7c7864533970257cc8d44523a426560c2a145178bc20aaa150c559054113b6335968889cb57d4ac443c58cd60f12270c8e10b6a25d226fc9c70746270a26dc2011325135e005871904d63d3a25dc2d10d5512ae01882e3103d0ede09683b71bc9127e093849e894f18f43208f028637538418d85f1057639d2248c5dd092112861de802289230804a4e43c5a9c204246bb40b181620f12247cc5d254e0c72246c63b0c5a5182235c0d901b6180a04dc09b1cc510c65108bc8885345b42359344883f116c209c03528d90a0e1419628875f4b2ca0b81a6841f19b41d782d3041e07c21d7c56706c3083405a434b8ef646fa162d15704190976329880501a907c600181f101aa07dc89c85d520f22b4a0f8c00301aa06be0fb909a81ab004406a8b2702ff0354008817f082606bc00c81f11b1209720d7c0d500221a0456381af2b31097600c81f128ba03540088c37186a1a1440392990fc2184c21441af8cd2006406a8011035e0b120f8c01101aa175c5ab41398a5e0d8206bc3a5094d035609c80d70a4a0354209801903e22cbc3448669035e2d3c20f929307e23b241d7413981ae0354209801903e251744878517165604e459241f18baa2caa06bc4130cda07c406b825d1209035e0f880d508260064336834b1296251c06b86850baa24fa1a5c34b1dea0ebc09489e2869717545ef880b17d507c606a8413003207c4348834a83e34a443fb87a70eb251742ea8bdf128e04a4177856d23e1035620981f10d12) (ReplayFast.packedGroup 6 0x420c22a83f30912385407d9075052a41cc20f879d0f3649146939257087242041c284432cf210bc21984c91fee13cc6988fae8873420c16693d52062079c6bc42cd88960b3220fc3f30872420a166d07d07123ab211dc9df20f903d684580f520ea03ec0e0ce152016031c21b40f5811e01ac841845507e6038414d80f50f321e4463881c1083d00fe074907f210e08ec8439081012a402c07c907500d6420c1f9803f059a41ca01fc0f901ee420c0648449007e09e48a5403f9c2a389c01f903088931b843d184488477420c22a83f301c208ec23b444987e6420c22a843981c211da11dc0f700d6420c22a80e10f3212b407c907501960a6c14a908b20e610e401a8d7881d3421c074823b21020e3c2478e1501f6112483a448fa0161226183815d1e89112614d8488860f01d406383068477420c22a80c7091e1e743cd86dd1a4e495c11d907501f203ec75d900b0886341c22443078dca1cca11dc3f321060a6483d84af1d760c1c83e823b0e623852183d2e919be13cc27c8189060e3fda11dc23b1ae112be07b8e15201605743998ce71e89123e1f9908301c211c42218ebb01f23c2c83a40e9a106421c22a80e91d7603dc07c9075091e3854032908308aa03843cc84ad98e20ffc399448f87e63c2c84140e981d2402a20bcc7107ff33f47fb40e9811e420c843845507e603241ff80ef00ca000470a80fb20ea105c84080e904c609ac1339031229641ca20bc0651c2a1e5420c854c87ff0fcc84180e101961e64238844b088641f48408f230f2a421420b81631c290fce84180cb07d2123c84283ff07e641f466b907e894f3d140859080891f420c065848f21121004791907c891f420c83f83f52111042e0c4818d1fee042ca0344899d5a422a230c6e51f5d1176399815d25a63d1221bc73302ba10da224c733086f1b947a2441f9fee33f47d744059a0e3d121f8d00b1c2a1ccc0ae84491e890f767e9956e872f331c66286a6841f083c1c1c019200d0d3e33184f08683048c46a4321973e344479342ed85da52e43af8575063f1eb41ee42cd852a0cb2141c527066e32c402c8560842350c402c828309ca0842165c1271fbe48ea141c28304190b1676790eb1c7243bc2dc803b08aa11d2161c3331ec50ae6093812312590ad62f58404852727bc0fc8a6c84fb43ac97090e701d23b3a0c7c4dd2375040e0c78103012201ac230829b0eda1c341a08170847b0e0c222842f27da029a113c4d71011088600f8d34842f33bc29a41f3aa5e286c0fc8a92810b008401a808503e6089c10b90252451085e3458021006600d48c194b10a1507ce1108021010a00d411386f5135e085c0f942278d2a28dc95b822a842f18dc3178217047a16ac2b7870884430084042852c83e72a844d7821b163102163448085019647b42d141df8d26449c94c41dd828240ac3b341dba3b6156c331954910b2037415c916d28e906b6001945c8257006c7c7411f865219941994101899a172a073c6310c7e09f4b1940819c5641ec11f90d080d31784303935f08d2555c9d9404d888238741c191b48073013415e806900725a4c199404d809a039c02a915501f60202073c04d01ce453407d873d01124554080910302be3dba080c1ad00d20404095830b03be07cc01c824d03ba047ca5041ada1f2057c7b4411f8032047ca518ed2823f08e44f740e7809a020604090b702be31947aa404d849a47f407383e90832013439e8629216a3b0c85890b9216641dc07984530b1e18aa026c0e7083247f40348101049a013482f90591d72410482b9055229a112c1138f351a0e0c2c3739033248a163c03c40e7907e4d3404491e91eaa031c00e815102923eea026d1fd00d2040401c8419009a441487b90ff216a00642b5914d1ede05447e5830b211e08e42c78a1b2a7e287a026c41907d247f40348101049a03cc026801901ce01a401c8332809b43f488090b91daa1ddc0268381229a023c7b9861f0322341c18586f90dc6424c08f86c281cf03cc20c83e923fa093407390fd220242e476a8777070245347b9812702461be2073d1fd007209340ed86a10d460de48a681ad01ce002c15a895727ea160a073c0390442559c0734221820201a401c8f69058a064418588e1047242320edc363083247f408082f100d200e4126858705261a941bc914d01f6455400e82b501ce43cc7b482c503224b3c18590fb211a0a340ed82390b1e1c6c9378220856b04040348039049a3b44005856b02a2286c744823906163af2149c29301ce3b0c6518ca11a650a4e8588d6d1ad634ca080c06900720cba073c56b08962fea040d0b702b23eea034c24d1d8a039403491fd219a431c22580811be23d6468386ed0f46039c04491e9018e3512073c41908e64322040d0cd049a3b148fe90c708964d3402883e90832455486890c90192114c1c084730f3a49143bf83d5283216246ec92ef209500e601c808100d301a4867815f18ca3d62040c03901ce4334126808101f65824762904b23fa431c6c5844b0dce1dfc080934d0832434486483812831040601c8df124aa185a073c039049a3b14040904b0112455402a8051218e3d640af90cf0832433486890c907025aa2040c0390cfe584a034c6fd219d00e6040803900d247f441040699042584c3148663083216ac2b18e8a8073093408082b523fa))))) (q (q (q (ReplayFast.packedGroup 6 0xce4004838d210100162498189039641ec06c907f036e03ac03280750342004c2638009000a0e0402081cb20f6036c04881b701d6019403a81e700960f5403786db00fe389c13b8e7a80df079c81881d9006a0e0483d80911a721df436383ad020e15a42b5843f25ce360c840907506f61c9a025d24524920a6497390748027124c83f8381008241ec0db80eb00ca01d468780130f0a1e34002877d0dc2079c1d6807f03fa40c2023c075086d011603a8cfd0e6500fe03a8163210a027c843815d1e8a1ccc08480eb1a6e34ec32086350c7e00fc75d803b008e0bc418882e320f6277c83e804b00de41fc2bb8a1507fe421c0db80eb031a05b483d803b210e01940228079001341cc151800880f3023c12d8d7904c6422c05282a7249d01be0848d371a76052467e80cd1fee063411e9081071e5a7422d85a7206235e40629072809704244ef907d0806420a023c07502ba3d144448732808b08ec021cff720f600ec047908700ca08f46879081248a3f9c9249073054e513c845403f80ea058c842809f02ba3d1439980eb00ca01bc01f8888802741fc8398d511fce004c92285a907a500fe0e28ff70122072c83d80d900ae025c84381b702120bc41718bad025e04d41bf8189072612d400290730546002459f84f921020e3c83f85771d0e4bd2004c091042a02440b981bb0e1a59fa002d07b04b6098c13b827920ea389c15240018186031c00286352016000475d80f71c2a00fc0c4815d07e23d1402b85ae80030024843900b210611541f980e1011e01e4238879b0f321e7c92b871d00860a340538001008a00ec07790311c2a1cf483a82bf0155010e0218f452016011c0638189031a012a03cd083089601e483e4043a1060024843900b08aa0fcc0708043032201cc83e80792b56029a03cc0472106032c22193712101011e01f80471fee01e475d818d201501e60048005008e507c7fb803f0312402c0c58f45021a04da023c03f03120014063889c807f402c01f8ebb210600248438455000a0fcc070804720f604f47d7807320fa05447a2873302b203d48424073889656ac66f40478012421c8418005018e011c146836520ea03ec037c73302260522023c009210e420c1f98184807f420c004908708aa001407080f701f2385483a900b00ca00fc09e907b06ca0a6414684170e2d00fe07b87328013070401f900b000a031c07b8ebb00de002483e908301ee3aec22580fb20ea00fc002900b008e0fcc66f86e30dda09443d18d95211601cc09e8ea10e7e3ebc4248ff680e703ec83a803f000a402c31f8635018e34dc69d907b06f60d9449280730faa3ebc0a088fa807f002483e80052016011c1f9908301c206240e080fb01ee41d475d844b19be1ba4376871d0f463654845821720f60d940eb4009800a402c02383f3210603842478e1501f603dc02a90751d76023c01f90852892106c83f806b08a601e404380f51e8a068c0218009014a1b8c074879120f60a6c29a908a81eb106c9a64087a016123c70a805501ee3aec01f908500f2106ca2480fb000a18fc31a83f3010e42242d5893526e61632043d075201641ec1bd8ca880f306240c681911fee3d1425a944a80df063444e8ff6808f06d40d9907b027a3eba01fd00b000a18fc31a80c71a6e34ec0ac80731f5d002600286350c82032469b826304ce064c8394005a016002470a800502c64212004c03f07e6420c07080c701ee3aec805800920fa112c0238189032206347a28ff70216060484084f308a20d2c974404781ee3aec841800920fa112c1f980e119be1bb43d1847880130024398907e801303dc75d900b000a421401f9083008e41f4004844321020e24267811b09e63fdc0c681b100de05c407f8105259e3eba037c7110f4635fa004d08308a6402c07b8ebb000a421401f83f3018e0a743ce879b248a349c92b8d071e8a01bc00483d3098a1182037c0f71d76402c6838f4501c2031c05380fd03120634279804b83023fda023d00b01ee3aec1f9908301c2112c023829d0f3a1e6c922877f24ae4dec037804b014e3ebc2498f450312454a002c03f21060384043907f00d6114c07a8ebb0382402c002907d0896011c081907b211211cc3ce879b248a349c92b807901fa1634279873e8207402c07d9075011e0fcc84180e1053206d46c340058382402c07d907501ea3aec841808720fe00fc07080cb00aa106c002844321020e2408d83bf1fee12d40d88f4502060b348454005838203ec83a80f51d76420c043907f08a60fcc0708005206256ac9ea40058382106c07d80f51d76021c83f803f07e60014098857d0c1d0016805908308a60fcc07080c704aa13cc238879b243a349c92b80fd08b2341c00290811e8a141408592d31fee3ad40b840fd81c2031c68380a708b2129a07ac03f01ee027a074c33d06ca0ac41bd8892813f402c22e8e14810f00fc1f99083289241f4844809f1d7603dc07c8e15116e41d46c986df010e1f74840969d0b12000c2e3409f807e512483e83f321060384225809f20ea03ec70a80e918de422c07a969d1c3a420207ad07d2106112c01f83f301c234dc69d85991dd25a2c84040e9a0161e6c92b83070809027e01f809f1a7634dc06582bd01d2106407e40e999da13042cf860c807f421c074907f007e3aec805808f00d6420c1f9832d01ea) (ReplayFast.packedGroup 6 0x2366ef95f31b9d0196026918f0ab600fc9a28434807b013401d86310cf601fc8c786470c6e18fc6a5805b23121574b24855b07b215ec2af953d0cda010c01f85e10ace019401e836c80cb016c6c7814919fa48040a5963b028e5154185846b150a10d47c18dbf1eda3e1403281c2807b363c05d803d047e091469f9034807b033c1fe803d011a1722067d02302ae3f5a05dcdf91b7e05446eb40b991ae238c46c813911a5029e28c80a1a60a4eac1cf8b1280ff013401d85e10afe463c1ca93ef0f42161c0fb8043007e152c30793450046144468a813305722c4c206886b173501b60ae901a809b00fc01d806c808f49dc2c04043807600fc2f087930b02559c2ae80550e420efa01dc03f246a153401d873d23fa559a01dc03f07d248d42f08607055e010c9a2884b0a9a13bc01d8d6f008e152c35286970c8e013403f8e371d9a20e4122823f1f8641440008e7b0292044c08a92e325e101fe01f884b268a17842a684ef008648d41f48607055e011c026807f0266255c6db407f807e0fa491a85e10c0e0abc021934510961534277803b1ade011c053803f07d248d42f08607055e010c9a2884b0a9a13bc01d8047107201fc11f964b05560002026ce39203605740998f66808f004400192b90e7a43ac71c90a5203643bc079880f00ca024c22a81b70f321e4430d829f00024344af4831510b100ee1f4826305aa04cc01d80110006345439e827d2a7a0b1201dc13304c6255c7b28f611ece11540038817003a00cc90f9155087a029c6db8f5f0076110c23a4043807e1534277804306320cca021c03f0a9614442a684ef09aa4d1491a884b07d235bc2b38133065e0ccca89934306e2010c005808f008e01fc7948f871f0603942218a6d052625245f080a1009a516203fc9630b7e028c2e640478022000c95c873d1e56371c7c68f891ea63dcc032829f0659010e70092a112ae39842ec81ac807f00fc02185e1008e042429e807e808f011c01f804329fa178432380c701b607240e781cd0a7e4c0402483c7246a181c968956d27de39cc1048d1501761a9c3e3866b0a8a02e466182b3022e108205dc015065638ec754891c817313ecb2a840701ed011e01f80430bc2011c29e853f00ff2dc43074047807e010ca7e85e10212036c0e78049008e11aca8b40478bc2191cab693ef1042198cadd932b00fe08241c384eb0602352a01fc5e1007e011c99c80d0808f00fc2f08043008e02e4a8b85ff0a7e4d4c30792bb09de13ac8fc85170c8e151489086b70cc21a24ae28bd30676068c3a786e501ce15fa05cc523021211ac30440478176042c295804716a22cb4b258b5f0172120c1508b62817355549628bed185e282461f8a830542156431185cf26b65532023c0fd007f545c06785e10dee11acab6860f0e7a02ec23780cf0dee072423594fd0086095449b804902de02e402385e10c1e55b49f781cd0c8e03ec2a288b5224a476c7ca8599007d03eeab685e10c8e34cc3b4939c808f1784307956d27de01843238525112a20fca7d8d3322da011c892812f099a1d4449c40cf8086041205dc0cf0a8a144400185e1202e183c23780bb1a36148c07d964b172a2d3c15a89d71b122c4a05dc0cf0022149c05d85450a4a000c021810b0a5604148ca87890e6e3b92067c043021653f42f080cf020a042406d81cf039a01242f086470022000c29592d10c1e153c2ad93ef1a661354a24806123c2082c0f28b751f562ac2084c255116504162f081090c1d033e2f080110cda005407e964b0a7e0d4c30392ef0d6e033a07ec5e101a3148c30740cfa24a5572021d51701a203342a18105019e00b4b25822d018600ac00d852b01fa1adc10593012aba010a082c0d1019a150c061801b0bc2191c9a9932d0a8a13ac27791212a2e183c38383730209042e2f39516821314f429f88b8820f22e419d410584f6346a081c42d1e9103fe32a865b188103f6ab685e7178600445af88c7116223041b788bc80db1534036854a81ef0ae43da82c281eb1c8c4bf8201134903be4bc89711216499447040eb83e634a2074c51b0f8502ae4448176814f255c14240a59df2163c776409f880236ea04ec0db0196034445940878e86099203fc55b0afe3c8c6164079ac26180a039d2251c5230b40308cd480df198cae24047a37a198cab6804703b5015e0018d888097056c6f74047a33e1784ab693ef0ab60ee420a88ab0b5501161ba82ea8087001c04e832b002a439c46093a1118d010664283c71bd500fe0308421077d004e5c485b5170d0006000900a801304cc097810f0971001637f816a800300040028e1500123ebc0a88c671e89002667e80051c2a00040048f4502be421469291fd20fa3fdc7a2818b259e004c1f48419210615dc0798073049a3aea009c001011100260028e1500021f9a002c07502ba1ccc7a28109013e421c01f80050296052467e83c501b63fdc653969d20fa420427c83232105001601f807502c6421404f815d1e8a1ccc08480eb20fe01147fb8047000a04cc24984b520fa3a1c1c0812f00ae3aec0c686f90896420a002c1cb0312036c7fb9087021203ac03a89df20fa3a1c020814b0f160bc46ea831d02f2192c002948d2b0e3aec11e843f2101001683f80410312072c83d80db01b23fdc2bb9087036e03ac03284b3000a3aec0d48043047a)) (q (ReplayFast.packedGroup 6 0x3ee1d182ca81ef1a4c63f80f38ec24062073c1271fe503962a9849081c7154c22b81fd0b6a4c5a06bc56703fa083483540cf83fa0bbc17b831f0ebd031609383408177048c49e40b989d6149431c9259118a378cb05918119c902ce00581d30c662ffa052d4e30bba193204ed42f0c25026628c80d6812f58fc7a0408d8c9e03fa045c075046d021619c825e810302ac7de407f86b201ce3458085281901b60058b1680d3002c09840658d923fcc8cd83992ad60bba030d613040d01766478def1c36057c0ac8db12596373a026cf8908063dea023c1f701a9010e0fe82c10db2092a01fc3a10bb617040fe902708ad00f61fa8f20805b515c252401192ae07c49ac400f968e0504557400da9a2047c33f4009876a149444184e900ba0022005c6470bc2002c359851f002248d42a7963f007e55b42ad93ef1ce610540068633001e16aa006c00b0a3e0044ae086472c7e00fc9f783b1001a212cab68133246a1cf4030855b0a9614dc18780690d1658e46c28ca5117249ec198939c802301a4005851f0bc200f428385390016178401e80690a3e003400880331b310046005851f0bc200f403485070a6e45b4016853b2c720034008868b0a9e4afc30792d111723fe4ab693ef00c201cc1df84b5065e0402016c00b005a147c323868b10c213b401f402d805a00fc323800b0bc239cc359403f8016147c2f0854b0a6e4b42016c5e1001a002c32381ec801b191c2f0800b0d66022c19b802d007e0034276961c801b0034021803f005a002c32385e10d660cdc045868b0c0e48d415992852c0d0036021803f005a1784005868b05b2191c3598337011618cc31e8641007a5344ae893b3246a003494f92132ab9010e0058099012e20a40d1403f805a002c28f85e10a96153c29b860f25a200fcab693ef2c724ab4a248633270900fe00585e10a3e152c29b830f0a9e191c01686b3066e0d640088607257e183c9688ff927de0f74a2493850cc60cac71d8081137d00f624391f8805b58fc0054011801658fc32385e100161acc0168337002a1a2c16c80110cda147c0cd884b246a4b1c68a854b013a068c96880990a060acc942402d8016147c32385e10d660044016857f2d0604ec01e912506ce152a01ec5e10afe157c318863f0c7a4fbc19a827b1a7e00546c6860905760c92016c03d0006004433685e1026600b418c81ef06663d9c0368e38805b0044030866d0016147c2f0820b224a00b40f28607246a152cb1f830f11664b3c29b88b9271e0054199831a807b0044005803d0a6e14ec97b86470bc21acc307827b020d00f6258800a807704a47f9400b807600fc2f0804d00fe54f400595d1008e00f41e480651926010a032d32b0cc601cc9c292270091010e2f0804d001601fc01d95631a7e0234323953d008e02cc05c803d008600fc03280bb014a03141fe89dd179e2f145d1823f020503166e284c91b5102962c780a51e2a055c6d840bb96260ff46df8db10b1e0342046c6470076013403f953d0bc2002c02380b32ac64624021803f018a033c0398d3f0076013403f85e10016011c01f80432a7a462432380b3018a033c03980b9007a2c4c1fe95630176163c2c5808d02a237ba067c11d0d2e1a64024920f0ff6069c186895a816746240a480b303960122062c03d008600fc316803d018a0f3c05dc03b009a01fc2f0800b008e01ccab195d1017610d2062c03b009a01fc2f0800b008e558cae882b90177149c917820a81731784005804700fe0134021803b0c8e14b4032882d06da02ce8c4814b24aa1994189403d8bc2002c023807f009a010c01d803d0a5a01cc3d08065205239440ae8f7e80e71784323932b1042198c27583871a960c04039403d8bc2002c023804d2ba201fca9e803b0c8e001c01e932b1042198c275838723f201cc8c4922706020124245403d807e1534026803b0bc21e84021872f00ca00f403f882d0166558c8fc80070016574402386470cee190c05d9551091a183c80b82b9086a4a8467c85e70ab216ec10595c506820b543f88125017102ee01f967c8167010c809815d1c5d019603f803b007e1d3cb26403d808601342f0803b0f421cbc005807f105a36f47908f5d23f2462401e814b0af100f679086470cca190c1818578801701fca9e804d0cda010c01d803f0c8e154431b863f0c6215742af855b0af6463c1ec8d4b0cf659248c4805b007a052467e920102960364b1d826128aa0c2c23580650f7602cc05d800b1b7a3ce47b58f5101c6031205dc2b9086a4a8473085bb0bd202e2059c50f254202ca032c065016610d49508f0702ba151a059c00b1b8e3cac7a18f111ee6102c7a940658bc201942c78435001602cc6d78de1019e2372032c7b700ca10d449a83fd1b6101962c585571e9a0ff415c403d807a01fc026918f0c8e18dc31f803b0c62352c02d855d2c92156c1ec857b0abe19b4021803f0bc20db4032800b27d202cc6e28da9099203442c780ba81a330e4615842d17d1033e11c80bb9a7e36c2059c5e10ace0ff40598245047e34fc79640658086156c01d83d900ca37dc0ae82ce80cb159c01d8043009a19b403f857b231e1574b2486470c6e18fc3188d4b00b60db4032815d02a60ff44088f91048a02ca032c5e10076010c026855f0ab601fc8c7855d2c920db4032858f0b1602340a88d3f1bdd) (q (ReplayFast.packedGroup 6 0x1aa409d96410212016c16b9693021e4cb202dce191a9e016a0adc6a912d6043c995414b8b8216cc507413b8d5204ec996814b02210556611832882970fa42b38329029625ac18281468297178c1f4866109860fa43078bff107e128209dc13b2761051e33093510bee436209ed6592aea098209dc6a92602043e1b882f516a60c9c0889109021e04ec2fb91a282770d14aca813b07422fca087c7d30ec2043a09dccff2b2a311a09cc01f25a90426193834d021104c627180fa825b13ac00f412585de1a443ae87cf0ed504465a98111001604c409294d30bc6312c6228a8d0402212c0968bf6825f0b74a5d412d84fe3062092cb530222002c09894d3188a212c99c8c4b183256e45af8c2f0baa284c3b594dd0fa10446088811580162d2a088c003164a401c84d8a4103ee227c06a8b4d071652a41d28b32821f532455341098cc21af425585330fa9040e5ff811f0e51037610d85bb08ce07f412440d9824e506a068cebf056e09a481f40b3ab1204ca049c00b1065023e44580d1011e000c90a87e30ff2024a04ac019012708a433a408f9116023c04a8093001622042e8851d10e1023e0478826812313a4218408f911e149c047922f087657d4345809118ba098402480dd24bd024621d8095012635246ad8cc11a99023e04a8093011e10ec93e8d4919824d12047c08f0a4e5702047c0b301222154aef852710da023c3a387cd2aa21d1441088811cde2212047c08f012632d4068c00b11010246048887909ba21b2048c82110da21e4048808f110a0d6c1e78edf033e3fea059c4eb10ea2154005808f0126049c137888080f3083c1c1801480e30d244284065902a17c2022c11d024656d40814031a56a0df2012ccbd197e1a9a00fd4c1003e149409280b2803f5304092804522a246e4099801f24d649ec0a592690c2e0454018801d0066462406c80c701b61a94115921f22da0de4005883119f210441fd94150572034200fc821024a011401291b9003e4f2c3ca83e5021247741f180cb0042487c099807100ca469405c401f8266049402280252372007c21a811100f21374032824d0a9e584c41f86a10d4a4d5c148810e80f32ec48068ac280cb01f426e8dc2803f04cc0328133024a007cb058564803f049403c801f0a9d01e609996130ac9007e09985650a3e1a943508133024a011401291b9011247a441f80790a9a032400f802106f208c48af8259025a17cc113840d145104969a98124825b02e421a821b02823ee47da8fb31d0a465c7db41258a9e049428f95bb0a9a09540de9155004233ec20e41258a9a56ec3f4411784725a5a08ad6b10a91043e0fc8e011eae090411a8dc305f63d2a051c133049a0992045c68703d5011640680252372530404580a30932511c3d78761018a0112051c0c5026623542548ef7029649a4490801d19b5022e01284d913650196126856480bf052c418801d043d016e5e191a8804b009402d89f313ca017c5018a070a32049c34285d7233e18c4032405f804a279402d89f32372268450382dd074a049ca5d83191315017617c94ca80b7016c29480252372268416e8821140a281c42589af021e48bc41b898b140616cc665405b804a46e44d088d70246002c501919f0cc22794505851d0bb60eca029d31527a1012e27182ca804b20848dc94c10016009402594310296200c2b2404b80a60832012c00b004a53048dc805b00ba0474025895f15d22fa461993110a3a07f43af871526a632c408a8a7f18ce028c21581988097017408e800b2372012c5668ae70bb607f42da874a809701740258c67229a04b2025c21b2372530402e8221045e009402d804b00be386c0ac8dce80bf4e9c045405da3725304012800b00b601744af8c33024607f402f409d8b6a50d202ed1b929820094005805b0aca01d404e805d0246086c4ae9437196223b204ec05f020e07f404e8ae704363c547a581591dd9016e93d88890296185c018822f0822244a012d4c1004a016c757909d0259009612684230049042e0fe81f914d103466d78f3f02c63c4a05cc123024e240202fcf131e7e056477540259626017c2dd94c1237201f4012805d043602e4b0580890bde185c06482310b62057c0aa8f92817304748dc80b9045e00c40a581608173386c0af8dee80bb048c48140259626045c589807d298200940998dc309c62cc2012cb1300be16ec8dc805d004a28b40fc82ef00161d74a858ae6804b1494a6091b915d602e4177875d0f9e4f4c01240b98a4a53048dc81fd004b2b9c05c802480bb46e48a88525162601f402f821b00ba0344039810a81a30b7458985bb00fa086c9bb800b020d017ea6091b915d204942928137162653048dc8ae9024a12ec9fb94c123722ba45f4803f186601f416883fb00be04bc09c83350bca228c74880d1087a1cea09ccbe912be31dc53f912503f2028c6cf4137ac164d3425f412592be4c4c3af87ad02462c4c60584e3014e2fa208dc51903fa176c1d282ec820f07f40834117ac1617bc1f641158192032c16b95f68227002c1de410f866e46e434b810f040a02ac68f410f8d2e08143b7410da8624b1a085c33526dd04261f183e5006a08ca029c24d00a61582083c1f914f904161cc811d1d19040e90c896c82030abc156404b80963e4a07fc815081e10040be8dba81fb3e5c6fa81531e3d) (ReplayFast.packedGroup 6 0x1c3c38686fb002e053409d814307960d1c29893cc821f00fc07d40a989ce2454091803f03e216f404a87f70ffe1f2c38987590db216b438181211d5607dc101817f0152075458240a982d205ac0b2807b021e005c13a86910332065c05481b90f8a1b8a087c6e70e161b140ca81b902e903ae0058ecb182500f607580a3007a03ac4ad84dd07d2043c30a8969079e16cc46c807d03fa05b4728410f807a2082075c0eb007e040a075c133024600f41f4800b021e01f4075882109c6304c60a805b07f21fb45ec410f801604cc091803d07d227d450684e307460ef47bc40eb9b861d0c8f480890a9e0f9c00e80c71c7900f601f84d509d600f407581d51606272c086c0d301f7002c5c840eb89d6135446c894f01a6028a01ec03d00fa26da01ec4eb02660b246d683e927963cac01e8f24807f00fc059c17716a100fe8de800b016600fc0bb896d15ea311460c83d717ed00fe005803f01c707c4578800304b900fe00580b3188a02cc57a8a13007e03364258068807f00fc5fb40b3803e13ac036806909aa02cc572895b180e0b7400585c3074630a2059c0b3003e01b403484d5019a002c57889a301a707f407d40cd80160332059c01f09d601b403484d5129e2b64186814126261d7c05989f4819b049c23e9489201a1d7c71887ad07b502fe0058c1281671c0c25b40a38016259a036c4ef003d00ae1788014802300440ce4025882645b2008c011019a00ac00d86490356461c0a48135196e317c0ab8cac8023009400880031acd004600880250c8a0cbc00c8d2300da1a7434f869b02921b9400e8397230e05746444011804a191434e903900220cbc00c8d2300da07342a5406d80da33a2008c6490d3a191c34f8d6706ee00640e3801102f25622012c0d30c8a1a74323869f0c9231d4106802503e602cc63583df014609944ab8cba81673424322832f0d3a1a7c324815d017e32ec0e281450165034e322864701a631d40f940d398ea1a74323820d1c2622e46b08f9e81834c4407a40bf8c8e19240ae8157195a0434667406d8d3a1a7c34d815702a232248a68396804b191c322820d01d5004634e86470d3e1914324869b02660044012406980d202fc33180d30016208458b8bff09aa2c4c588847d08ca2c3a034cb1900162c5c4d785b500d2034c422872480d3043c036806901824e7c08840c180d2144406080bf0d16334c19c885e80db01a4036810f14c60bc4071406d821e01b40348ac8821f043c348800b162e28e44d7876b03fa1f243e991310fc21d841778e65017e1444348922f0d162c6c58a84f52445043e03680e3817e002c58b89af28761f4c3b081fb04c6144406082ef041a2a840718aff064e34ac66983371cc9038e2da804302ba248a036c9af00da1a4407140c18d461a8434a80bf01822c3c0be81730ca6159c106810f0d42174c06987ef0d924f9c223919b023a0ba43108c7f074a062c0c09583030a09c4225844520da514c588418582e6061405f418b874a05cc08789af017e20b452a82c1160506060c09046830b20b452a41818d42174c220844b0c1a4114138846928a629520bec519021e2c4408180be821f2c6c05f89af021e007c0058b17017e2a8458782dd068613ac58841738d4602fc34a86a126dd043e8de80be8183554458b40bf963a002c58b810f0cf900ee28d803a810b002c6044059817e060c04a87f701820d4c61180ef2c82002c2938689067202141e382fd18ea037c02c80af0b4103060b980190f96002cb1f8229152205f43ed80c12b320e94abd417dab9a540c0be93d282e70064005963f0f961aa411281730fb61a1c30c8c13022231845ec41738c0a1b6413940bf830602543fb963f0cda02fc1148b4f0fb603a606a81f7012a1fdc3ac801905de05cc074417d8c0a1464289820114cd03be0c586610cd2060c00580ef15f206140fe89a881df1a2431383c70cc219a40c1963f0cce2d7c00581812ab6541c0be94e70eae59b44b884e101dd062e33086690306199c5af800b030258fcaad950703e6132c0c2c6610cd2060cb1f95b902fa0e6c576417d801658fc33086690cce06145af950715c230840be89fc830b19a40c1c177002906062a9855918a505f63f2868d01c5034675f80d11eee3b020bbc00b02ed05e6a1880b482ef0c641b040738f064a5403941738bae4a8208dc297023505c6adf832882df1fdc04a867c82db584c8344061867201820b1c65109a503a659080e9121d058604a87f700321f6ca2e868716a5056e10680d4809728e41d185671302012a047c1df0c22187492e4067811e019a0a5c08f0305051e04786c68277023c3b64017811e005a08dc08f0ea5043e08781fd135d043e00c810f0fee0252087c7cb27a62c6a084c53d0641035e1d281fd0bb6046c31086230aea51fc04c405b8ace1aa408883e90276016c10681092212035a084c96b2656051c18295a481af26dc08786a9027604440a5815b07d2042406b415b8d5204441f484c2821f016c582813b22121aa4088815b0b66043c2b3820d20920fa4261906b079e28041608a7a82b7043c0ad805b0276159c5c98a890402083450782c12091056e35481110296043e2fb860c80b704ec354811107d219842b3820d2212056c0a5805b019a031c06d835117a233b4b4983e920d60426837883f07ee383202dc15b0cc2)))) (q (q (ReplayFast.packedGroup 6 0x84a46801b03460134105953e804b019c29e853f26a613bc095802502023fe2012d35309de1d0c04b80670a7a01a427580112c7e584c04d802523d24d3400e8021003610fc0d1856d1c021034474409ba6a613bc9e540258136009420083eb1dc241ac13590c2804b027c01283f51db609ac832409b813603241f790bd20c609ac76c40c9a18a41bc1358ee281373b74860826b20cd01361068133009a4d6406280bd0b8241bc706840320c9019e03386610d7a4cb4ae283710135019ea6a86610d7a4d4c277806900ce025c011883f013717142a54097a6a613bc275811280cf19843449547265a0bfc0334025a0c209ac76b401b8cc2025a008d353002213bcb0984ef0036130c27f8cd72ce20044277801b098613fc012401b89d613bc034800b0941004604d82d526a6026cb1f866109de13ac00d85270a8a1af4b2086a10d4a0ea408086610d120d5407080c900220a3a064c0690e863abc011401b803614f42a5401b89de01a427580c9003600bc095916d077e008a064c1012c8e037a04dc09b01d6198414380c90212152427596512c7e0442084d63f0a7e0422064d35309d6032404d8115050d027e85f83f52175026e086914f003e043c35086a50512026c0aa8121013e14f42a64121821e1a8435285250512032408ad63f0cc204463448010813f037c5cf9596809b01343ef809f1b8101360268dc6821f153c086c4ef00d21d0c27586610016178c1de93390b3a008a07dc1470f0903ae35088a0802704340058b87002603ac33188212b762e2c5ff84d500d203ec24f8b02821b002c5c380eb0a222ddc28e85190a2a24945818009090e490c34584eb097204740598821073229345a180a584020292075cb8d00162e1c00a8003171602543fb87cb01d64f4a009c013139103ee2fa806880272e1c0fe8b4300262e3427b82dd156602543fb87cb021e1daa009c01316862e1c07d8009021a044458184eb287e0e646274111821a035c5bb410d823a490c0938b0281f72e1c07d8b03021a0474416410d970e004c0fe810c821f176c5bb410d96862ddc2ed874a81f72d0c0fe80fb08fe1f9455986650262534403440fb8d061a1c5c780f3ac7e0022075c1fd13910046008813c8083004402040e380220842070c01105cd0376008886081a7004435940cd80221b4a05fc011091502ce00883c68153004477e40918022562a043c011142d01fe008917080cf00446a9405b80224a1a01ec0110c8500e6a7280ec80570044a8d8212801b00e48084009801600240068b91001a00244e5800d001200f4034807d00b62ad4015832901ba4cac5c94009807a00ac0048527066e016c00f80ab09d6021c034806715b227d4603807d028237742e080be80cf26dc033803d00d20e7c01581270a32007c26a93ab0f5e1c1402d807d02ce2cfc0a08aa680cf00ac00f84d500b613ac5678bd917ca0b740938141272a1bfc033816680ef126c034405b805646f402d4067807a1a3c034405b801a272c01e806900fa016c5c9802b0012149c03384eb026e2e1426e83cf1c9e33b46494067801a272c01e80691606138c086405b801a03ec01e800d00d200ac41089cb09aa034c0818b02807b00ac2779151005613bc00f8170801b0454033800d040200ac01e95bb00d204c4599403d80ce00ac00682010bba01dc01e84ef00d204c4aca8c14807b016c00685dd04020024293802b00ce01dc341803d00fe1d843498091026201a4adf842681233054a1d89f480ff00ac177812727522b6203bc7d30ec20f44177406780560024293800d0402177402d84eb007a1d0401584eb1042002409c8af30c66154c4629375023a0e64ac982ee807b00f4a65400d801a29ec02d800d00ce28bc19f82dd0056002429381dd235a13ac3b2939514e5019e005800d00b61aa40158665150e53441068069131a01f4884802b0012149c52c806701a6382c2758a72801b00ac004852700160d8c19c8115001a01a4102936f020614b41de85c10e560e8c4fa400d805656fc03b8363001a00aa03bc02b00120ce4293805b0d520d8c03f936e80b700ac5a9805b0229019e24e8088805700245a8807716a6044402c800b071600ac048864f0b6e02a445f8af1150e02541a987f70ffa1fd43ac87d90f62310c2ac8c2304524d1429e8c290a56037c1e7846d031e0d7c24280e10b2e4f340b185ed03c20ba40ff80668153024403b811116a2193c2db86710fee1f2c737800916a601641c5900714cd0246004807716a62d4402c838b022204542de80b1200e2a22015cb51016600aa03bc0b316a2005408a807716a202543fb87cb0d0602445929341019901de0058c4300ee2d4400480b1012a1fdc3e58bf5188e028e73780cc80ef002c5a880950fee1a0c621807717e9024659281a5166501ee1db809080ef069460b40478bb61a0c63f80f30f8100fe1d080cc807b1d5c898902b19e5005e1d180688013005c034803d007e011c06a81f70012038c4b394f10129011e01f80a3007e03ac01e403f807a07c400c803f01aa06bc4a0403f807a07c404a87f70eb2048c02382ee807b005c0348b51007e003200bc03d16a2245409182f309ce02a408781d5292e0da495e8673051659140fb82990fee1fd43ff82df05c205fc38987590f621c0c09f816902d6059438f807700f606fc0ca81750e16) (ReplayFast.packedGroup 6 0x6c03280310632006c03280c500164d6408780bd041a4d641de9065002e013c05d4041818a4d64087852c806301b4064401b866e0474b17934501de0df408c887b003602b449b91a0803703a4013800b041a0cdc08e962f004e149c0d3934501de0df408c80f3016e032c0058a910082001c43d936b23da0c9c018830905fe000c06a8067017e0eac06f8091271e057400d40e9a68a04742938337034e58bc01381c9000e007407480b7019603e2079c695245233bc30540ef8a4e0cdc0d381c910f622e407782d7004e58bc05b801d01e50196292854b023a050cb17884b0e86149419b81a719fa01949b584bd19c60db408a812b1bed050e091812d00e504fe7df8151202904f6397812b0e91011600a8044827707f40014139824243aa09bc4f1069e19ea09ac3e907a501a61e6806882630fac034412b87ea01a2090c3f700d1046e2018068822b103c034411387fa01a203ec07d00d104462dd8068821f1704034410d880201a2084c3ef00d1041620480688203138c03440ff89ba01a207ec3cf00d103e6279854281e713cc8e940098a120022078c50d001103be29b800881d7148400440d38a3e0022061c68b0011028e32e91aa81334e9400c408b8d22473a02bc0950a3a01ca027c3a100d100966d7823f1e59001e00880952c7e00240088019085a015c069851501de009435c852b09fa1ef43e686252c82002c001800718fa022c9e940078a7e004400580071742183445c80c2804b0044b1f80090032015c077842d01a6009400580030bce17dc35b95d301be1f8c3d480a30b6a4d140648099009d028e216800b0006574c3f187cd27a60aa4045c1fd009d015eb1f80090022002c00180570bce17dc06f8019085a574c3f187cd0145015e29280110016000cb1f80090a2a1a1c30385e30032155404588ad0a5644fc23d8623090634bc02b408b8022181c045800b000658fc00485150d0e01a40758667105e037a075c011001658fc3128009003210b42f180c3841a0354199904c8117004430385e30d46022cb2086bb1c32030cb3a85fc811750f430385e30022002c33c808b00d222b435a82e48117004433380df2c7e002400c80030aaa39bc3e4809f0116023a05ac0b510dd03a60bd800881c308041778105008d008e01180088007000c5ac402580060092022c0030089003e001800e81bf000c5af40d5800607ca069c0032a0d03360018a988193000c4ab40b5800639c2058c0031c7502be00195ec8153000c62d409f80062d1a04ec0031619026e0018a6c812f000c5b3409580062cb2049c0031491023e0018aae80ff000c59d407980062242039c0031239019e00189be80b3000c4f7405780062a0a027c00313f900de0018092806b16cc034401980062d8a00ac4870011000e0058035006e005402780030452006461b86510cde1fdc4b98c5526522ff2027c04f00322d5a027c1830bc6005401b8019158e019c06a804f03ee09eca18841300b252cc24381d0809f08a400192910fee0064027846301d2015a033c5e301a6005406a81f7002a01660018019030e0164047404f8032257400c932917cd005600c8015012a1fe40338009009e3ffc59340678d1602cc01ac003006a08a41b08019148611345834015806e19b436b801480b30064027c25716ad00de0bb800b00b200dc1c58183012a1fe400180352c7e08a40048a911ffe00645bc844d14d100de00581830cd2308cb2080d5041a3c741274035801626e400cc67d009e02543fb87cb0ff2006401b85db006a07f44de8071268d013e0278036809b1a0401e4037806e000c01a806716460e2c32880d5045207dc78b8b2a806f2cbc595800325221fdc3e5803500ce17549e981f701aa0ce42f180d3109600dc004806911522ca201ac67d009a006404a87f70f9600d40fb93d317be013e00c909a809b006404a87f70f9600d40fb93d3009a2caa01ac06701aa0ce401a85e30cda02cc1998783049a013c8c3829080470ce40114035816a019c19a85e3012a1fdc3e580190ace07dc9e9807317be176c069803480e707dc04a87f7024e16b2033c06700e601e403f903b02de28f40d28a3a80ff05bc3e5867d003202c42b38a9100f201fc04a87f900e228ea03fd347261501ce33e80950ff200640b780730ace2a447ff80f280e71b6451d407187320e847ff806928820022033c56702b501461788797165d01362ed82c6806b016400480950ff23ffc0b086050a2645dc4f1402f873e01a2013c00b0a4e009c017824d03d258bc2a780510d9d00be29382d324520372013c527066e08141418027005e0c9c01a828100e6334a01ac3370a4e00bc09680e3077a081401a87090a5a1cac378824303e900d629380dc805f149c19b82050506009c057887b04c60d8c19782d3023200c41d78071089e037437785410e121bd437980f10235009e29380270f060a0403f402592d61af435d8b5f0a56179c15040238bc6033200dce0f1c12164404e4011a6a613bc0348097004a008c00d8025012e4d4c033853d0a7e13bc275801119da3384685803500420e44a46932d0cc21a24105953f005e166c05491a8805f01a41b687f303ea03fc07e401b804a025c033935309de01a4011801b005e338200dc10100ce14fc29e80df01f2009404b935309de01a42758011004633b467080350066)) (q (ReplayFast.packedGroup 6 0x6cac14003a9a2000a038d5bb000501be277800280db1994001406780362c02031c01b1605017e00d8b7a80bb006c467405b803624a202cc01b156d015e00d8b0680ab56fc001404d803605c4001404980222542023c01111a900f626a919f0005004e00d8012807313ac001401d80060074719925500790076001803909de4d348f480891ec200740638149027d011692a8002807b405403a815d06ba22247b04039800643a42ef80391ec222247df8159202900e60af9014806f45440014031804a27fc014c00b143a27c41d285190bb6039a012c01b0206000a00fc01b065100460018011004a27fc001801b003e004401287550006006c0088ae30052028c0378c2480531d943ac8457004f002c59a4025804a006c3ad8b02804b2a9400fc9b300362c0c0ea80032b7e002c00f8b351be607f407f807d234e0bba00fc01f0a3a2f5a00fc08500060044608868313e607f4091909727cd006e001806d0632002c014801f003600e4017810a8037007c1068037004e04cc014801b0056043479e401b841a00dc013813300363d0a00fc0030062083401b802702660c9c00f803d008e47f41e180251e8602e49ac805d1c0100960018045006200dc013813300520c9c0158025048e28dc7984047806e009c09980291e6e00ac8324045806e009c09980291b5e00ac706403d8006009c0188327003e135407a803900c65052013c003005200c41938037066e01b401385270156081403e800b077a083401e8dd3012203d40a08106807b000c018802700160834036802900fa00f419b8527040a0c9c055802f002e042c5688be70282373201ec003004e002c01c8031041a00dc03683bd066e149c10283270156006c014807d007a36bca4684288053000c018800b005201144f48337064e00dc03683190a4e017c10283bd03ea08344c3820101210116001802900620c9c01b89e3133a126480689e48053000c0188029024e002c193801f09aa00dc03683bd03ea029c3d787610632083402283370a4e017c10280c1012101160018031006e04cc0058327041a030479b4029806e27ec00180370062002c4fb800713fe0c9c4cf801f0052135400d806d13e607d432f812f01a603744c44039806e00e2018c003003201b40184021ac1602248f48f5b1ec2032c010813107c23d72020c017019d00c60208037003604cc01840418006002c01b8041077a4cac19b837d107e4d146768076808301b40014025822e0092015c10f00164d62014c003003e13bc00186990d1246f40228041005600a2020c0370266002c0204045907e088c0444041806e0104366402b800646f434b862f0cf6011434c8205005501161e4960b108610940249295245100fe8ee8014807b3a6404881050212382201bc12d000500ae296872b021a1d22014c13d0a59005605d8e2f017600548704005824e03640024019a656000a00ac11521bd003e4108002801317544f640038016003c00c8009000600dc033813b021e4f4c3e68095009a00a402b80c319150026003803d000600fc0498201019a02c404f833d001200dc00c80450cae02540278047274a33fca9280570a2a188c16d87c9023a00543d895b509aa00ac268866b1b2100ae057802a808b001c04b403d806e01142928009000e000c04b809f012a195c07f85db007a1ac404980150402568c40d95c92365011600380a9008a000c03980950bb60c5a026c0070152000c7298094808b00fc04e403d8cae02cc06187b3003100ae00480070006037c10e808d0ae10026004802b013e037c07e800f909600da004c007013600fc004833901620d6401b8529007e0cc400780808057000c0648095000e026c01b809f012e000c2ed802b007a02942978483014100f603c80370052030c00a808700f500ae00185db000e026c00480a9031200dc03f8515018602d2004c03f0136001c05480370a520f2400180930bba080404b809f00f2011407e80df011e19ac02c95a3012a00a403880c30056026416d803d00b6013464883c10012015467e8333017d0266100809880b300dc31e801501aa206402c86d8811f00fc04e808f001e196206ac03f013a027c100852f288651cc2f3808f0cd6169203fc6c1021203da022c037012a01e401f809d040213a406a8515002a01fc022807b01be030c17780870eae023c0078763240503563e0876101c1026e00380a900ae000c01b8097013e02542ed86c9100e1ee4033813b014a525400c40478402011a02cc10f00cd00fe18c803f0016000c01b801b0136006406a80e4807f002c00d801901aa002c00185550bba00dca9291cf007e212c02c40e5807e5492052c0eb002a568a03fc03701d6005402284b907320ed4052800280770b840a5403780fe001c01b803b0ec2025c3418d05012900ee0728007006e025c01d80f101de024a078c00b0d06000c05980190186155428980c918fd03be0058003024e531201dc0e5006e00ec03940e581ca01fa074c515004503960058003074a0252064c1fd00cd02fe7028fa502a63cca05dc0bb022604ac71940bb827238e205bc0b71c5a048486a40b78262046c717400981e255cc00440ad800e585a050d13f003102468018e0702ae3ea202cc10f00b1022e28c8101014101962a9808b01c900c67b380311eb647747ae812b1ec100c60868f608037) (q (ReplayFast.packedGroup 5 0x162001c05700ce009403185190bb6005c01280e700c5000600a80010016015a000c00b0002006c00e8003002a245c059805502220184296401b803a006c01e80250312004400f8004803b005400e4003802a000c00ec00b1371000e0058001003a049c00a801d00da0084177875f0f5a000c0458b26804307e44c0401d802a00940134015802a007434180350042009400a802b004a005401c85d50bb62f7a01cc025002a007401a85b50d061c940748b20806b0054014c0251365008601285b500c600a451e401d802a007200fc00300f900760128007167900560938015003e006c003803d0039007e0fe8124803b00742da81fd0b5a035c2a9801f1cd20e741d392fd05de1d7c3d69447094612045f788190fae008435685930b2a117c035821901f604d200fc7d10fa61eb43b09478803b16d42a9801705ed005600d8001024e00f400e869100aa00d400b93d10fa21eb400a86230949007600d8007006200740018127004219542a98035002e04049d587ab0f4a1f3c3ec91310ae6164c2ca820300d24bec01d86ae802b005c252801f25f5001628d81d500090036012800d002900de087804080670414795402b80222442014c0431246057403240218bd226f4000805500fa179c2f480010b12015401481110042394407e8b448053022441f80ac80430f943d0860d0bc601ca00fc691092e125402982ea803b0bc4000401b80da000200ac01111d5000600f8000801b00040038015001a098c099807f0016000c106801b008e00a408086830042146c0ea801d1e2609b413591e48043236ca0a801710fa00b200ec51b03aa0dac06c877480370004131800b041a01fc0018015001a04cc160807d003650540fd80ed03aa040438092a280373cc441f8dae803301340004015800200340318263003e005402e851b00aa0404005807500f6516200ac001001a007c0fc805505de1d7c3d680630202004c23e9335005a005c005805a801b01dc00692a1018a0b04131800b00e24d6405e807d005650cc787400d886a002c06282c104c64d6405e85b528761f4c3bc87392c310006022803700de000400c800d0002185c00a400d87c60f9401980db029d000600c801b006e00e4006801d017210d403780210002086c06240218e861e1c3148d7501a20a1c700401d806e00e4006813300de008400dc0370072078c006c03700de001c00e8743011247f49a69345034647b40418da70036003200ec01d006e00e40378137007d007600e8037007201bc05b813719da4d1200dc01b00f22b5200dc01b00a101fe00d811e80f7006c26f407980361e5a03bc01b0a0101d600d825280e7) (ReplayFast.packedGroup 4 0x190016000c0008005164e00bc28c8a9101cd00160008003000a009c05980610e5600bc59340018006005c000800f09aa00140088023276a1eac3e787af0ec2004c3d4847f0a2600340038031077611940044013821e07f481b40118006000400784d50022049c1008017272e5494016810f08fa281a008c04b00050036003903a8007003400180050052043c03e804300220054030852d01650046001810f008607f4002949f0a22004419c8061004a3832000c003000200ac00380130d060074002801b03fa043c03e8043003e00cc36085db004100ce01180010a2a0082015c02b002e00140938033004600044dd8a45021e4e5a019c127005600042898037137500ae0008b54804b00940714027804a0ef2010c02517b9007e0128a76803b009460e401b804a27e200ac02514f1004e0128c248023009451e400d804a2cd2002c025000a0ef40018133001a004400b8025002204a4009400d804a00141de8025002a24f40068047009e178c087807d10ee392200ac0250266009400b81271ef6043c1ab849901cd001648b802502664d640248005004a04cc9ac83bd0006004e0ea8f1e800b000c08081d500660012001c003004a018c000807100be015428c8013201a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33334 : (runProg 6 (evenMask 217) (s33334,get4 s33334 0) p33334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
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
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h64 h76 h80 h84 h90 h93 h102 h104 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s33334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R (R Z7401 u28 28) u80 80),(R u1 Z3 1)⟩,⟨(R u26 Z882 26),(R (R Z5157 u84 84) u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1830,(R (R Z5748 u102 102) u117 117),Z1830,Z1830⟩,⟨Z2868,Z6793,Z2868,Z2868⟩⟩,⟨⟨Z180,(R (R Z4399 u29 29) u93 93),(R Z7591 u28 28),Z180⟩,⟨Z1118,(R (R Z5281 u107 107) u117 117),Z1118,Z1118⟩,⟨(R u57 Z2093 57),Z6008,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3124,Z6900,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z389 1),Z4956,(R Z7780 u116 116),(R u1 Z389 1)⟩,⟨Z1369,(R (R (R Z5510 u29 29) u93 93) u102 102),Z1369,Z1369⟩,⟨Z2332,(R Z6276 u104 104),Z2332,Z2332⟩,⟨Z3434,Z7057,Z3434,Z3434⟩⟩,⟨⟨Z647,(R (R (R Z5059 u29 29) u84 84) u93 93),Z647,Z647⟩,⟨(R u1 Z1663 1),Z5615,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u116 116),Z6632,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3641,(R Z7158 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3918 u29 29) u93 93),(R (R Z7463 u80 80) u104 104),(R u65 Z23 65)⟩,⟨Z941,(R Z5186 u84 84),Z941,Z941⟩,⟨(R (R Z1869 u104 104) u116 116),Z5777,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2946 57),Z6817,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z264,Z4506,(R Z7633 u28 28),Z264⟩,⟨(R u7 Z1145 7),(R (R Z5419 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u58 58),Z6066,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3207 126),Z6928,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u26 Z446 26),Z4979,(R Z7842 u116 116),(R u26 Z446 26)⟩,⟨Z1391,(R (R (R Z5532 u29 29) u93 93) u102 102),Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z6340 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,(R Z7075 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z695,(R (R Z5093 u84 84) u107 107),Z695,Z695⟩,⟨Z1724,(R Z5657 u102 102),Z1724,Z1724⟩,⟨Z2657,Z6720,Z2657,Z2657⟩,⟨Z3694,Z7202,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4113,Z7513,(R u1 Z39 1)⟩,⟨Z982,(R (R Z5227 u29 29) u93 93),Z982,Z982⟩,⟨Z1925,(R Z5816 u107 107),Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z6856,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4644,(R Z7713 u104 104),(R u7 Z317 7)⟩,⟨Z1193,Z5448,Z1193,Z1193⟩,⟨Z2194,Z6144,Z2194,Z2194⟩,⟨Z3263,(R Z6982 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u12 Z503 12),(R Z5004 u102 102),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1574 u29 29),(R (R (R Z5553 u29 29) u93 93) u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2443,(R Z6432 u104 104),Z2443,Z2443⟩,⟨Z3524,Z7092,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u102 102),(R Z5679 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2682,(R Z6743 u104 104),Z2682,Z2682⟩,⟨Z3754,(R Z7253 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4316 u29 29) u93 93),Z7539,(R u65 Z71 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5256,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5959,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z6884,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,(R Z4919 u84 84),(R (R Z7752 u28 28) u116 116),Z334⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5471,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2256,Z6212,Z2256,Z2256⟩,⟨Z3359,(R Z7020 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5025 u107 107) u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1605 u93 93),(R (R Z5580 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2547 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R (R Z7132 u28 28) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z825 1),(R Z5137 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,(R Z5715 u102 102),Z1814,Z1814⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6764 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3801,(R (R Z7285 u104 104) u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R Z7412 u80 80),(R u1 Z7 1)⟩,⟨Z909,(R (R Z5163 u84 84) u107 107),Z909,Z909⟩,⟨Z1834,(R Z5755 u107 107),Z1834,Z1834⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6799,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4406 u29 29) u93 93) u117 117),(R (R Z7595 u28 28) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1124,Z5287,Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R Z6022 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6908,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4962 u117 117),(R Z7798 u104 104),(R u65 Z415 65)⟩,⟨Z1374,(R (R Z5516 u29 29) u93 93),Z1374,Z1374⟩,⟨Z2344,(R Z6294 u80 80),Z2344,Z2344⟩,⟨Z3443,Z7061,Z3443,Z3443⟩⟩,⟨⟨Z652,(R Z5063 u84 84),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5620 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6652,Z2613,Z2613⟩,⟨Z3647,(R (R Z7165 u104 104) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4068 u29 29) u93 93),(R (R Z7472 u80 80) u116 116),(R u65 Z27 65)⟩,⟨Z961,(R Z5211 u102 102),Z961,Z961⟩,⟨Z1874,(R Z5790 u107 107),Z1874,Z1874⟩,⟨(R u121 Z2950 121),(R Z6837 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z270,(R Z4531 u102 102),(R Z7683 u116 116),Z270⟩,⟨(R u71 Z1158 71),(R (R Z5425 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u58 58),Z6092,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3211,(R Z6937 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u26 Z459 26),Z4985,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5537 u29 29) u93 93) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),(R Z6362 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,(R Z7079 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z702 u80 80),(R Z5100 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1734,(R Z5662 u102 102),Z1734,Z1734⟩,⟨(R Z2662 u116 116),Z6731,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3710,Z7207,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4142 u84 84),(R Z7520 u116 116),(R u1 Z43 1)⟩,⟨(R Z994 u28 28),(R (R Z5233 u29 29) u93 93),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1934,Z5831,Z1934,Z1934⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4904 u84 84),(R Z7734 u28 28),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),Z5453,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,Z6168,Z2207,Z2207⟩,⟨Z3321,(R Z6995 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5010 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1584,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1584,Z1584⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z6472,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3531,Z7101,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5118 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5694 u117 117),Z1765,Z1765⟩,⟨(R Z2692 u56 56),Z6748,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3775,Z7258,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4372 u29 29) u93 93),Z7548,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5262 u102 102),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5972 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z6888,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4926 u102 102),(R (R Z7759 u28 28) u104 104),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5476 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2279 112),(R Z6226 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3376,(R Z7038 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5031,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5588,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R (R Z6564 u28 28) u116 116),Z2570,Z2570⟩,⟨Z3606,Z7137,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5142 u84 84) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R (R Z5720 u102 102) u107 107),Z1818,Z1818⟩,⟨Z2836,Z6772,Z2836,Z2836⟩,⟨Z3824,(R (R Z7297 u28 28) u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R (R Z7444 u28 28) u80 80),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5168 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,(R Z5760 u107 107),Z1838,Z1838⟩,⟨(R u57 Z2938 57),Z6806,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4416 u29 29) u93 93),Z7601,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5299 u117 117),Z1128,Z1128⟩,⟨(R Z2131 u107 107),Z6031,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3191 62),Z6919,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4969 u29 29) u93 93),(R (R Z7810 u104 104) u116 116),(R u65 Z424 65)⟩,⟨Z1379,(R (R Z5522 u29 29) u93 93),Z1379,Z1379⟩,⟨Z2348,(R Z6308 u80 80),Z2348,Z2348⟩,⟨Z3449,(R Z7066 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z663,(R Z5068 u84 84),Z663,Z663⟩,⟨(R u65 Z1700 65),Z5626,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z6672,Z2632,Z2632⟩,⟨Z3661,(R Z7188 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4080 u102 102),(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z5216,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,(R Z5795 u107 107),Z1888,Z1888⟩,⟨(R u121 Z2955 121),(R Z6842 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,(R Z4548 u102 102),Z7697,Z290⟩,⟨(R u71 Z1167 71),(R (R Z5430 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z6104,Z2173,Z2173⟩,⟨(R Z3234 u64 64),(R (R Z6941 u80 80) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),Z4994,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5542 u29 29) u93 93) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2418,Z6380,Z2418,Z2418⟩,⟨Z3506,Z7084,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5104 u29 29) u84 84) u93 93) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,Z5667,Z1741,Z1741⟩,⟨Z2668,Z6735,Z2668,Z2668⟩,⟨Z3716,Z7218,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4186 u84 84),(R Z7528 u28 28),(R u65 Z63 65)⟩,⟨(R Z1044 u29 29),Z5242,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1981 7),Z5856,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z6867 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4909 u84 84),(R (R Z7739 u28 28) u116 116),(R u71 Z326 71)⟩,⟨Z1222,(R Z5458 u102 102),Z1222,Z1222⟩,⟨Z2213,Z6180,Z2213,Z2213⟩,⟨Z3328,Z7001,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z547 12),Z5015,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1589,(R (R Z5564 u29 29) u93 93),Z1589,Z1589⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,⟨Z3548,Z7111,Z3548,Z3548⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5123 u84 84) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1782,Z5700,Z1782,Z1782⟩,⟨Z2744,(R Z6754 u28 28),Z2744,Z2744⟩,⟨Z3782,Z7265,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4379 u29 29) u93 93) u102 102),(R Z7562 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5268 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2052 u48 48),Z5984,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6892,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4931,(R (R Z7768 u28 28) u116 116),(R u7 Z342 7)⟩,⟨Z1341,Z5482,Z1341,Z1341⟩,⟨(R (R Z2292 u76 76) u107 107),Z6240,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3384,Z7044,Z3384,Z3384⟩⟩,⟨⟨Z621,Z5045,Z621,Z621⟩,⟨Z1637,(R Z5594 u117 117),Z1637,Z1637⟩,⟨(R Z2582 u58 58),Z6580,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3611,Z7141,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5147 u84 84) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5726 u102 102),Z1822,Z1822⟩,⟨Z2842,(R Z6782 u80 80),Z2842,Z2842⟩,⟨Z3835,(R (R Z7302 u80 80) u104 104),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R (R Z7450 u28 28) u80 80),(R u65 Z19 65)⟩,⟨Z921,(R (R Z5179 u84 84) u117 117),Z921,Z921⟩,⟨Z1853,Z5766,Z1853,Z1853⟩,⟨(R u57 Z2942 57),Z6812,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4478 u107 107),Z7614,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5308 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2147,(R Z6044 u80 80),Z2147,Z2147⟩,⟨(R u126 Z3199 126),Z6924,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4974 u29 29) u93 93),(R Z7823 u104 104),(R u65 Z431 65)⟩,⟨Z1387,(R (R Z5527 u29 29) u93 93),Z1387,Z1387⟩,⟨(R u62 Z2365 62),(R Z6324 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3470,(R Z7071 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1712,Z5642,Z1712,Z1712⟩,⟨Z2651,Z6713,Z2651,Z2651⟩,⟨Z3689,(R Z7195 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4092,Z7501,Z35⟩,⟨Z974,(R (R Z5223 u29 29) u93 93),Z974,Z974⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5807 u107 107) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2959 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4590 u107 107),(R Z7703 u116 116),(R Z297 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5439 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R Z6112 u80 80),Z2183,Z2183⟩,⟨(R Z3258 u128 128),Z6950,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5000,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u112 Z2430 112),(R Z6411 u28 28),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3515,Z7088,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1754,(R Z5674 u107 107),Z1754,Z1754⟩,⟨Z2675,Z6739,Z2675,Z2675⟩,⟨Z3733,Z7223,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4211 u102 102),(R Z7534 u104 104),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),Z5250,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),Z5868,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z6874 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4913 u84 84),(R (R Z7743 u28 28) u104 104),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),Z5465,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2246 12),(R Z6194 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3351,(R Z7011 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z553 12),Z5020,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1601 u93 93),(R (R Z5575 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u57 Z2518 57),(R Z6542 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,(R Z7128 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z811,(R (R Z5129 u84 84) u107 107),Z811,Z811⟩,⟨Z1791,(R Z5709 u102 102),Z1791,Z1791⟩,⟨(R u62 Z2781 62),(R Z6759 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,(R Z7273 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z4387 u29 29) u93 93) u107 107),(R Z7586 u116 116),(R u12 Z158 12)⟩,⟨Z1108,(R Z5273 u117 117),Z1108,Z1108⟩,⟨(R (R Z2056 u48 48) u56 56),Z5996,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6896 u104 104),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4952 u29 29) u93 93),Z7772,(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),Z5497,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z6256 u28 28),Z2310,Z2310⟩,⟨Z3390,(R Z7051 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z629,(R Z5052 u117 117),Z629,Z629⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5602 u102 102),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2592,Z6600,Z2592,Z2592⟩,⟨Z3619,Z7148,Z3619,Z3619⟩⟩,⟨⟨(R u26 Z875 26),(R Z5152 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1826,(R (R Z5739 u102 102) u117 117),Z1826,Z1826⟩,⟨(R u120 Z2857 120),(R Z6787 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3860,(R Z7353 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z7403 u80 80),(R u1 Z4 1)⟩,⟨(R u26 Z884 26),(R (R Z5159 u84 84) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1831,(R (R Z5749 u102 102) u117 117),Z1831,Z1831⟩,⟨(R Z2877 u117 117),Z6795,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4400 u29 29) u93 93),(R (R Z7592 u28 28) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1119,(R Z5283 u107 107),Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R Z6012 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6902 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4957 u107 107),(R Z7787 u104 104),(R u1 Z392 1)⟩,⟨Z1370,(R (R Z5511 u29 29) u93 93),Z1370,Z1370⟩,⟨Z2334,Z6284,Z2334,Z2334⟩,⟨Z3437,(R Z7058 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z649 u93 93),(R Z5060 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1666 1),Z5616,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u116 116),(R Z6636 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3642,Z7160,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4052 u84 84),(R Z7468 u80 80),(R u65 Z24 65)⟩,⟨Z942,(R (R Z5189 u84 84) u117 117),Z942,Z942⟩,⟨(R (R Z1870 u104 104) u116 116),Z5778,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),Z6822,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,Z4510,(R Z7643 u28 28),Z267⟩,⟨(R u7 Z1146 7),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u58 58),Z6068,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3208 126),(R Z6933 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4981,(R (R Z7844 u104 104) u116 116),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1392,(R (R (R (R Z5533 u29 29) u93 93) u102 102) u107 107),Z1392,Z1392⟩,⟨(R u126 Z2384 126),(R (R Z6342 u80 80) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,(R Z7076 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z699 u80 80),(R Z5094 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1726,(R Z5658 u102 102),Z1726,Z1726⟩,⟨Z2658,Z6723,Z2658,Z2658⟩,⟨Z3696,Z7204,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4133 u29 29) u84 84) u93 93),Z7515,(R u1 Z40 1)⟩,⟨Z983,(R (R Z5229 u29 29) u93 93),Z983,Z983⟩,⟨Z1928,(R Z5824 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2964 121),Z6857,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4696 u117 117),(R Z7716 u116 116),(R u71 Z318 71)⟩,⟨Z1203,Z5449,Z1203,Z1203⟩,⟨Z2196,Z6160,Z2196,Z2196⟩,⟨Z3317,Z6983,Z3317,Z3317⟩⟩,⟨⟨Z519,(R Z5006 u102 102),Z519,Z519⟩,⟨(R Z1577 u29 29),(R (R (R Z5554 u29 29) u93 93) u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2453 u107 107),(R Z6454 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3525,(R Z7093 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R Z5115 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,Z5681,Z1762,Z1762⟩,⟨Z2686,Z6744,Z2686,Z2686⟩,⟨Z3756,(R Z7254 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,Z4322,(R Z7541 u104 104),Z87⟩,⟨Z1076,Z5257,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6885,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4920 u84 84),(R Z7753 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5472,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2257 12),(R Z6216 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3372,(R (R Z7029 u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z564 12),(R Z5027 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1606,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6554 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z7133 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5138 u84 84) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u107 107),(R Z5716 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6766,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3805,(R Z7288 u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R (R Z7413 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5164 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R Z5756 u107 107),Z1835,Z1835⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6802,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4407 u29 29) u93 93) u117 117),(R Z7596 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1125,(R Z5288 u117 117),Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R Z6024 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6909,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4964,Z7799,(R u65 Z418 65)⟩,⟨Z1375,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1375,Z1375⟩,⟨Z2345,(R Z6296 u80 80),Z2345,Z2345⟩,⟨Z3445,Z7062,Z3445,Z3445⟩⟩,⟨⟨Z653,(R (R Z5064 u84 84) u107 107),Z653,Z653⟩,⟨(R u65 Z1694 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z6656 u104 104),Z2619,Z2619⟩,⟨Z3649,(R Z7168 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4073,(R (R Z7484 u80 80) u116 116),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z5212,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R Z5791 u107 107),Z1876,Z1876⟩,⟨(R u121 Z2951 121),(R Z6839 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z271,(R Z4532 u102 102),(R Z7688 u28 28),Z271⟩,⟨(R u71 Z1161 71),(R (R Z5426 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6100,Z2164,Z2164⟩,⟨Z3231,(R Z6938 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z473,(R Z4991 u102 102),Z473,Z473⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5538 u29 29) u93 93) u102 102) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,(R Z6364 u28 28),Z2401,Z2401⟩,⟨Z3501,(R (R Z7080 u80 80) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z703,(R Z5101 u84 84),Z703,Z703⟩,⟨Z1735,(R Z5663 u107 107),Z1735,Z1735⟩,⟨(R Z2663 u116 116),Z6732,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3712,Z7211,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4148 u84 84) u102 102),(R Z7522 u28 28),(R u1 Z44 1)⟩,⟨(R Z996 u28 28),(R (R Z5234 u29 29) u93 93),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1937,(R Z5833 u117 117),Z1937,Z1937⟩,⟨Z3018,Z6863,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R Z4906 u84 84),(R Z7735 u28 28),(R u71 Z322 71)⟩,⟨Z1210,(R Z5454 u102 102),Z1210,Z1210⟩,⟨Z2209,Z6172,Z2209,Z2209⟩,⟨Z3322,(R (R Z6996 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5011 u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1585,(R (R Z5560 u29 29) u93 93),Z1585,Z1585⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R Z6476 u104 104),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3545,Z7103,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R Z5119 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,Z5696,Z1767,Z1767⟩,⟨Z2729,(R Z6749 u80 80),Z2729,Z2729⟩,⟨Z3776,(R Z7260 u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4374 u29 29) u93 93),(R Z7550 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5264 u102 102) u117 117),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5974,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4927,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5477 u107 107) u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2280 112),(R Z6228 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3378,Z7039,Z3378,Z3378⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5032 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6570,Z2576,Z2576⟩,⟨Z3608,Z7138,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5143 u84 84) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1819,Z1819⟩,⟨Z2837,(R Z6774 u104 104),Z2837,Z2837⟩,⟨Z3825,(R Z7298 u80 80),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R (R Z7446 u28 28) u80 80),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R Z5170 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1842,Z5762,Z1842,Z1842⟩,⟨(R u57 Z2939 57),Z6807,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4423,(R Z7603 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5301,Z1129,Z1129⟩,⟨Z2136,Z6032,Z2136,Z2136⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6920,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4970 u29 29) u93 93) u107 107),(R Z7813 u116 116),(R u65 Z427 65)⟩,⟨Z1381,(R (R (R Z5523 u29 29) u93 93) u107 107),Z1381,Z1381⟩,⟨(R u62 Z2354 62),(R (R Z6310 u28 28) u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,(R Z7068 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z667,(R (R Z5069 u84 84) u117 117),Z667,Z667⟩,⟨(R u65 Z1701 65),Z5627,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z6680 u104 104),Z2634,Z2634⟩,⟨Z3663,(R Z7189 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,Z7492,(R u65 Z32 65)⟩,⟨Z969,(R Z5218 u117 117),Z969,Z969⟩,⟨Z1893,(R Z5802 u107 107),Z1893,Z1893⟩,⟨(R u121 Z2956 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,Z4560,Z7698,Z294⟩,⟨(R u71 Z1169 71),(R Z5434 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,Z6107,Z2175,Z2175⟩,⟨Z3254,(R Z6942 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4996,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5543 u29 29) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u48 48),(R Z6384 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3508,(R Z7085 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R Z5668 u117 117),Z1746,Z1746⟩,⟨Z2669,Z6736,Z2669,Z2669⟩,⟨Z3718,Z7219,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4197 u29 29) u93 93),(R (R Z7529 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z1046,(R Z5247 u102 102),Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R Z5858 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),Z6868,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4910 u84 84) u102 102),(R Z7740 u28 28),(R u71 Z327 71)⟩,⟨(R u120 Z1223 120),(R (R Z5460 u102 102) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2214,Z6184,Z2214,Z2214⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z548 12),Z5016,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1597,(R (R Z5565 u29 29) u93 93),Z1597,Z1597⟩,⟨(R u57 Z2509 57),Z6500,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7116 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z759 12),(R Z5126 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1787,Z5701,Z1787,Z1787⟩,⟨Z2772,Z6756,Z2772,Z2772⟩,⟨Z3783,Z7266,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4380 u29 29) u93 93) u102 102),(R Z7568 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5269,Z1103,Z1103⟩,⟨(R Z2053 u56 56),Z5988,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6893,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4932,Z7769,(R u7 Z343 7)⟩,⟨Z1352,Z5483,Z1352,Z1352⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨Z3385,Z7046,Z3385,Z3385⟩⟩,⟨⟨(R Z623 u29 29),Z5046,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1643,Z5596,Z1643,Z1643⟩,⟨(R Z2584 u58 58),(R Z6584 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3613,(R Z7143 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5148 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,(R Z5727 u102 102),Z1823,Z1823⟩,⟨(R Z2848 u56 56),(R (R Z6783 u28 28) u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3854,(R Z7303 u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z20 65)⟩,⟨Z926,(R Z5181 u84 84),Z926,Z926⟩,⟨Z1859,Z5767,Z1859,Z1859⟩,⟨(R u57 Z2943 57),Z6814,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4480 u107 107),(R Z7621 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5309 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2149,Z6052,Z2149,Z2149⟩,⟨(R u126 Z3204 126),Z6925,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R (R (R Z4975 u29 29) u93 93) u117 117),(R (R Z7825 u104 104) u116 116),Z436⟩,⟨Z1388,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1388,Z1388⟩,⟨(R u62 Z2367 62),(R Z6328 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3471,(R (R Z7072 u28 28) u80 80),Z3471,Z3471⟩⟩,⟨⟨Z683,(R Z5090 u84 84),Z683,Z683⟩,⟨Z1715,(R Z5653 u102 102),Z1715,Z1715⟩,⟨Z2652,Z6715,Z2652,Z2652⟩,⟨Z3690,(R (R Z7197 u80 80) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R Z7502 u28 28),(R u1 Z36 1)⟩,⟨Z976,(R (R (R Z5224 u29 29) u93 93) u102 102),Z976,Z976⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5809 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2960 121),Z6850,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4604 u107 107),Z7705,(R Z298 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5443 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨(R Z3259 u128 128),(R Z6961 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z493,Z5001,Z493,Z493⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5549 u29 29) u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u112 Z2431 112),(R Z6412 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3519,Z7089,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5675 u107 107),Z1758,Z1758⟩,⟨Z2676,Z6740,Z2676,Z2676⟩,⟨Z3735,Z7239,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4212 u102 102),Z7535,(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),Z5252,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5871 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R (R Z6876 u104 104) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4915 u84 84),(R Z7744 u28 28),(R u71 Z331 71)⟩,⟨Z1235,Z5467,Z1235,Z1235⟩,⟨Z2250,(R Z6196 u28 28),Z2250,Z2250⟩,⟨Z3352,(R Z7014 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z555 12),(R Z5021 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1602 u93 93),(R (R Z5576 u29 29) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 Z2535 121),(R Z6544 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,(R Z7129 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z5132 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5711 u102 102),Z1794,Z1794⟩,⟨(R u62 Z2789 62),Z6760,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3795,Z7274,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R Z4388 u29 29) u93 93) u107 107),(R Z7588 u28 28),(R u12 Z159 12)⟩,⟨Z1113,(R Z5277 u107 107),Z1113,Z1113⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u128 128),Z6897,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4953,Z7773,(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),Z5498,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z6260,Z2313,Z2313⟩,⟨Z3425,Z7054,Z3425,Z3425⟩⟩,⟨⟨Z632,(R Z5053 u117 117),Z632,Z632⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5603 u102 102),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2596,Z6608,Z2596,Z2596⟩,⟨Z3620,(R Z7150 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z877,(R (R Z5153 u84 84) u117 117),Z877,Z877⟩,⟨Z1827,(R Z5741 u102 102),Z1827,Z1827⟩,⟨(R u120 Z2858 120),(R (R Z6788 u80 80) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3861,Z7379,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7407 u80 80),(R u1 Z5 1)⟩,⟨Z887,(R (R Z5160 u84 84) u107 107),Z887,Z887⟩,⟨Z1832,(R Z5752 u102 102),Z1832,Z1832⟩,⟨(R u120 Z2908 120),(R Z6796 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4403 u29 29) u93 93),(R Z7593 u28 28),(R Z190 u84 84)⟩,⟨Z1121,(R Z5284 u107 107),Z1121,Z1121⟩,⟨(R u57 Z2097 57),Z6016,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6904,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4960,(R (R Z7789 u104 104) u116 116),(R u1 Z398 1)⟩,⟨Z1372,(R (R Z5513 u29 29) u93 93),Z1372,Z1372⟩,⟨Z2336,(R Z6288 u116 116),Z2336,Z2336⟩,⟨Z3439,Z7059,Z3439,Z3439⟩⟩,⟨⟨(R Z650 u93 93),(R Z5061 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1672 1),(R Z5617 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,Z6644,Z2611,Z2611⟩,⟨Z3644,Z7162,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4064,(R (R Z7469 u80 80) u104 104),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5208 u29 29) u93 93),Z943,Z943⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6827 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z268,(R Z4516 u102 102),(R (R Z7650 u28 28) u116 116),Z268⟩,⟨(R u7 Z1148 7),(R (R Z5421 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u58 58),Z6076,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3209 126),(R Z6934 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4982 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1393,(R (R (R Z5534 u29 29) u93 93) u102 102),Z1393,Z1393⟩,⟨(R u126 (R u112 Z2386 112) 126),(R (R Z6344 u80 80) u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3495,(R (R Z7077 u80 80) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z700 u80 80),(R Z5096 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1729,(R (R Z5659 u102 102) u117 117),Z1729,Z1729⟩,⟨(R Z2660 u116 116),Z6725,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3707,(R Z7205 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4134 u29 29) u84 84) u93 93),Z7516,(R u1 Z41 1)⟩,⟨Z986,(R (R Z5230 u29 29) u93 93),Z986,Z986⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4704,(R (R Z7725 u104 104) u116 116),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),(R Z5450 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,(R Z6162 u116 116),Z2198,Z2198⟩,⟨Z3318,(R Z6992 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z531,(R Z5007 u102 102),Z531,Z531⟩,⟨Z1578,(R (R (R (R Z5555 u29 29) u93 93) u107 107) u117 117),Z1578,Z1578⟩,⟨(R u112 Z2481 112),Z6460,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3527,(R Z7097 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5116 u84 84) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u102 102),Z5682,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2689 u56 56),Z6745,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3757,(R (R Z7255 u28 28) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4352,(R Z7544 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5258 u102 102),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z5964,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3048 121),(R Z6886 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4922,(R (R Z7754 u28 28) u104 104),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5473 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2258 12),Z6220,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3373,(R Z7032 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5028 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1614,(R (R (R Z5583 u29 29) u93 93) u117 117),Z1614,Z1614⟩,⟨(R Z2556 u117 117),(R Z6556 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3574,(R Z7134 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R (R Z5717 u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),(R Z6769 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R Z7294 u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R Z7419 u80 80),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5166 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R (R Z5757 u107 107) u117 117),Z1836,Z1836⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6804 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z194,(R (R (R Z4408 u29 29) u93 93) u117 117),Z7597,Z194⟩,⟨Z1126,Z5290,Z1126,Z1126⟩,⟨(R u121 Z2126 121),Z6028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z6911,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4967 u29 29) u93 93),(R Z7801 u116 116),(R u65 Z421 65)⟩,⟨Z1376,(R (R Z5519 u29 29) u93 93),Z1376,Z1376⟩,⟨Z2346,(R Z6300 u80 80),Z2346,Z2346⟩,⟨Z3446,(R Z7063 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z654,(R Z5065 u84 84),Z654,Z654⟩,⟨(R u65 Z1695 65),(R Z5623 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z6664,Z2620,Z2620⟩,⟨Z3651,(R Z7170 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4074,(R (R Z7488 u80 80) u116 116),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5213 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R (R Z5792 u107 107) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R Z6840 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z284,(R (R Z4539 u102 102) u117 117),(R Z7693 u28 28),Z284⟩,⟨(R u71 Z1163 71),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z6102,Z2166,Z2166⟩,⟨(R Z3232 u64 64),(R Z6939 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z484,Z4992,Z484,Z484⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5540 u29 29) u93 93) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2412,Z6368,Z2412,Z2412⟩,⟨Z3503,Z7082,Z3503,Z3503⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1736,Z5664,Z1736,Z1736⟩,⟨(R Z2664 u116 116),(R Z6733 u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3713,(R Z7213 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4167 u84 84),(R Z7525 u28 28),(R u1 Z45 1)⟩,⟨Z1023,(R Z5238 u107 107),Z1023,Z1023⟩,⟨Z1950,(R Z5834 u117 117),Z1950,Z1950⟩,⟨(R u57 Z3019 57),(R Z6864 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4907 u29 29) u84 84) u93 93),(R (R Z7736 u28 28) u104 104),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),(R (R Z5455 u102 102) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2210,(R Z6176 u80 80),Z2210,Z2210⟩,⟨Z3325,(R Z6998 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5012 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1586,(R (R Z5561 u29 29) u93 93),Z1586,Z1586⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),Z6484,(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3546,Z7106,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R Z5121 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,Z5697,Z1768,Z1768⟩,⟨Z2735,Z6750,Z2735,Z2735⟩,⟨Z3778,Z7261,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4375 u29 29) u93 93),(R Z7552 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,(R Z5266 u102 102),Z1089,Z1089⟩,⟨(R u71 Z2022 71),Z5976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R Z4928 u107 107),(R (R Z7764 u28 28) u116 116),(R u7 Z340 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5479 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2282,Z6232,Z2282,Z2282⟩,⟨Z3380,Z7040,Z3380,Z3380⟩⟩,⟨⟨Z599,Z5034,Z599,Z599⟩,⟨Z1633,Z5592,Z1633,Z1633⟩,⟨Z2579,Z6572,Z2579,Z2579⟩,⟨Z3609,Z7139,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R (R Z5723 u102 102) u107 107),Z1820,Z1820⟩,⟨Z2838,(R Z6779 u80 80),Z2838,Z2838⟩,⟨Z3830,(R Z7299 u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R (R (R Z7448 u28 28) u80 80) u104 104),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5171 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1846,Z5763,Z1846,Z1846⟩,⟨(R u57 Z2940 57),(R Z6808 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4452,Z7608,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5302,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2141,Z6036,Z2141,Z2141⟩,⟨(R u126 Z3197 126),(R Z6922 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4971 u29 29) u93 93),(R Z7821 u116 116),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5524 u29 29) u93 93),Z1384,Z1384⟩,⟨(R u62 Z2356 62),(R (R Z6312 u28 28) u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R Z7069 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z673 u30 30),(R Z5071 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1703 65),Z5631,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R (R Z6684 u104 104) u116 116),Z2635,Z2635⟩,⟨Z3670,(R (R Z7192 u28 28) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4084,Z7495,(R u65 Z33 65)⟩,⟨Z971,Z5221,Z971,Z971⟩,⟨Z1894,(R (R Z5803 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2957 121),(R Z6844 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4568,(R Z7700 u104 104),(R Z295 u102 102)⟩,⟨(R u71 Z1171 71),Z5435,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,Z6108,Z2177,Z2177⟩,⟨Z3256,Z6948,Z3256,Z3256⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4997,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5545 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2427,Z6404,Z2427,Z2427⟩,⟨Z3509,Z7086,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z5670,Z1752,Z1752⟩,⟨Z2670,Z6737,Z2670,Z2670⟩,⟨Z3719,Z7220,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4199 u29 29) u93 93),Z7531,(R u65 Z65 65)⟩,⟨(R Z1047 u29 29),Z5248,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1986 7),(R Z5859 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R Z6869 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4911 u84 84),(R Z7741 u28 28),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),(R Z5463 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨Z3337,(R Z7007 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z550 12),(R Z5017 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1598,(R (R Z5572 u29 29) u93 93),Z1598,Z1598⟩,⟨(R u57 Z2512 57),(R Z6534 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,Z7119,Z3551,Z3551⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5127 u84 84) u102 102),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,(R Z5703 u117 117),Z1788,Z1788⟩,⟨(R u62 Z2777 62),Z6757,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3784,(R Z7267 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4383 u29 29) u93 93),(R Z7578 u28 28),Z141⟩,⟨Z1104,Z5271,Z1104,Z1104⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5990 u28 28),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6894,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4933 u117 117),Z7770,(R u7 Z344 7)⟩,⟨Z1358,Z5486,Z1358,Z1358⟩,⟨Z2297,Z6248,Z2297,Z2297⟩,⟨Z3386,(R Z7048 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z625 u29 29),Z5049,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1654 u128 128),Z5597,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2585 u58 58),Z6592,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R Z5149 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R (R Z5728 u102 102) u117 117),Z1824,Z1824⟩,⟨(R Z2850 u56 56),(R Z6785 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3858,Z7309,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R (R Z7459 u80 80) u116 116),(R u65 Z21 65)⟩,⟨Z938,(R Z5182 u84 84),Z938,Z938⟩,⟨(R (R Z1865 u104 104) u116 116),Z5774,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2944 57),Z6815,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4484,Z7622,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5312,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6056,Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z6926,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R (R Z4977 u29 29) u93 93),(R Z7828 u116 116),Z440⟩,⟨Z1389,(R (R Z5530 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u62 Z2368 62),(R (R Z6332 u80 80) u104 104),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3472,(R Z7073 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z684,(R (R Z5091 u84 84) u102 102),Z684,Z684⟩,⟨Z1720,(R (R Z5654 u102 102) u107 107),Z1720,Z1720⟩,⟨Z2655,(R Z6716 u80 80),Z2655,Z2655⟩,⟨Z3691,(R Z7198 u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4104,Z7503,(R u1 Z37 1)⟩,⟨Z977,(R (R Z5225 u29 29) u93 93),Z977,Z977⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5810 u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2961 121),(R Z6851 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4616 u107 107),(R Z7707 u104 104),(R u7 Z309 7)⟩,⟨Z1182,Z5444,Z1182,Z1182⟩,⟨Z2187,(R Z6130 u28 28),Z2187,Z2187⟩,⟨(R Z3260 u128 128),Z6962,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z497 12),(R Z5002 u102 102),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1553,(R (R Z5550 u29 29) u93 93),Z1553,Z1553⟩,⟨(R u112 Z2435 112),Z6416,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3521,(R Z7090 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u102 102),(R (R Z5676 u107 107) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2680,Z6741,Z2680,Z2680⟩,⟨Z3737,(R Z7248 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4230,Z7536,(R u65 Z69 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5253,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z5956,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z6879 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4916 u84 84),(R (R Z7746 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5468,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u12 Z2251 12),Z6200,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3353,(R Z7017 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z557 12),(R Z5023 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1603 u93 93),(R (R (R Z5577 u29 29) u93 93) u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6548 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R Z7130 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),(R Z5133 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R Z5712 u102 102),Z1797,Z1797⟩,⟨(R u62 Z2790 62),(R Z6762 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3799,(R Z7276 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4392 u29 29) u93 93),(R Z7589 u28 28),(R u12 Z161 12)⟩,⟨Z1114,(R Z5279 u107 107),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6000,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3120 u128 128),Z6898,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4954,(R Z7774 u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1365 u28 28),Z5502,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2316,Z6268,Z2316,Z2316⟩,⟨Z3427,Z7055,Z3427,Z3427⟩⟩,⟨⟨Z638,Z5056,Z638,Z638⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5608 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2605,(R Z6610 u104 104),Z2605,Z2605⟩,⟨Z3633,(R Z7153 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u26 Z879 26),(R Z5155 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1828,(R Z5742 u102 102),Z1828,Z1828⟩,⟨(R u120 Z2859 120),(R Z6789 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3862,(R Z7398 u80 80),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R (R Z7409 u80 80) u116 116),(R u1 Z6 1)⟩,⟨Z897,(R (R (R Z5161 u84 84) u107 107) u117 117),Z897,Z897⟩,⟨Z1833,(R Z5753 u107 107),Z1833,Z1833⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6798,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4404 u29 29) u93 93),(R Z7594 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1123,Z5286,Z1123,Z1123⟩,⟨(R u121 Z2115 121),Z6020,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6907 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4961,(R Z7792 u116 116),(R u1 Z404 1)⟩,⟨Z1373,(R (R Z5515 u29 29) u93 93),Z1373,Z1373⟩,⟨Z2342,Z6292,Z2342,Z2342⟩,⟨Z3441,Z7060,Z3441,Z3441⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5062 u84 84) u102 102),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1689 65),(R Z5619 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),(R Z6648 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3645,(R Z7164 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4067 u29 29) u93 93),(R Z7470 u80 80),(R u65 Z26 65)⟩,⟨Z958,Z5210,Z958,Z958⟩,⟨Z1873,(R Z5785 u117 117),Z1873,Z1873⟩,⟨(R u121 Z2949 121),(R Z6829 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z269,(R Z4524 u102 102),(R Z7671 u116 116),Z269⟩,⟨(R u7 Z1149 7),(R (R Z5423 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u58 58),(R Z6084 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z6936 u28 28) u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4983,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1427,(R (R (R Z5536 u29 29) u93 93) u102 102),Z1427,Z1427⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6348 u80 80),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3498,(R Z7078 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5098 u84 84) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1732,(R Z5661 u102 102),Z1732,Z1732⟩,⟨(R Z2661 u116 116),(R Z6726 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3708,Z7206,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z7517 u104 104),(R u1 Z42 1)⟩,⟨Z989,(R (R (R Z5231 u29 29) u93 93) u117 117),Z989,Z989⟩,⟨Z1933,(R Z5828 u117 117),Z1933,Z1933⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6859,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4716 u117 117),(R Z7733 u28 28),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),Z5452,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2200,(R Z6164 u116 116),Z2200,Z2200⟩,⟨Z3319,(R Z6993 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5008 u102 102) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1579 u29 29),(R (R (R Z5557 u29 29) u93 93) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6468,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3530,Z7098,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R Z5117 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u102 102),Z5693,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2691 u56 56),(R Z6746 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3763,Z7257,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4370 u29 29) u93 93),(R Z7547 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5260 u102 102),Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5968,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3055 121),Z6887,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4925,(R (R Z7757 u28 28) u116 116),(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5475 u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2262 12),Z6224,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3375,Z7037,Z3375,Z3375⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5030,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5586 u29 29) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R (R Z6562 u28 28) u116 116),Z2560,Z2560⟩,⟨Z3575,(R (R Z7135 u28 28) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5140 u84 84) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R (R Z5719 u102 102) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,Z6770,Z2825,Z2825⟩,⟨Z3823,(R Z7295 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R (R Z7421 u80 80) u116 116),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z5167 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R Z5759 u107 107),Z1837,Z1837⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6805,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4415 u29 29) u93 93),(R Z7600 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,Z5298,Z1127,Z1127⟩,⟨(R u121 Z2128 121),Z6030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3182 62),(R Z6912 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4968 u29 29) u93 93) u102 102),(R Z7808 u104 104),(R u65 Z422 65)⟩,⟨Z1378,(R (R (R Z5521 u29 29) u93 93) u102 102),Z1378,Z1378⟩,⟨Z2347,(R Z6304 u80 80),Z2347,Z2347⟩,⟨Z3447,Z7064,Z3447,Z3447⟩⟩,⟨⟨Z657,(R Z5067 u84 84),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5624 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6668 u116 116),Z2623,Z2623⟩,⟨Z3656,Z7175,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4076,Z7490,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5214,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z5794 u107 107),Z1885,Z1885⟩,⟨(R u121 Z2954 121),(R Z6841 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z287,(R (R Z4540 u102 102) u117 117),(R (R Z7695 u28 28) u116 116),Z287⟩,⟨(R u71 Z1165 71),(R (R Z5429 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6103,Z2171,Z2171⟩,⟨(R Z3233 u64 64),(R Z6940 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4993 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5541 u29 29) u93 93) u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2413,Z6376,Z2413,Z2413⟩,⟨Z3505,Z7083,Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R (R Z5103 u29 29) u84 84) u93 93),Z705,Z705⟩,⟨Z1740,Z5666,Z1740,Z1740⟩,⟨Z2665,Z6734,Z2665,Z2665⟩,⟨Z3715,(R Z7217 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R Z7527 u28 28),(R u65 Z62 65)⟩,⟨Z1030,Z5241,Z1030,Z1030⟩,⟨Z1977,Z5855,Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z6865,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4908 u84 84),(R Z7737 u28 28),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),(R Z5456 u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,⟨Z3326,(R (R Z6999 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z545 u107 107),Z5013,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1588,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1588,Z1588⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R Z6488 u116 116),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3547,Z7107,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),(R Z5122 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5698 u117 117),Z1773,Z1773⟩,⟨Z2740,Z6751,Z2740,Z2740⟩,⟨Z3780,(R Z7263 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4376 u29 29) u93 93),(R (R Z7559 u104 104) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5267 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2023 71),Z5980,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6891 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4929,(R (R Z7766 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5480 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u112 Z2285 112),(R Z6236 u80 80),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3382,(R Z7043 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z620 u29 29),(R Z5043 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1634,Z5593,Z1634,Z1634⟩,⟨(R Z2581 u58 58),Z6576,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3610,(R Z7140 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5146 u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R (R Z5724 u102 102) u107 107),Z1821,Z1821⟩,⟨Z2839,(R Z6780 u80 80),Z2839,Z2839⟩,⟨Z3833,(R Z7300 u80 80),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R (R Z7449 u28 28) u80 80),(R u1 Z18 1)⟩,⟨Z917,(R Z5178 u84 84),Z917,Z917⟩,⟨Z1848,(R Z5764 u117 117),Z1848,Z1848⟩,⟨(R u57 Z2941 57),Z6811,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4472 u102 102),Z7612,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5303 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2143,Z6040,Z2143,Z2143⟩,⟨(R u126 Z3198 126),Z6923,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4973 u29 29) u93 93),Z7822,(R u65 Z430 65)⟩,⟨Z1386,(R (R Z5526 u29 29) u93 93),Z1386,Z1386⟩,⟨(R u62 Z2358 62),(R Z6316 u80 80),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3469,(R Z7070 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R Z675 u30 30),(R Z5072 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),Z5638,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z6708,Z2637,Z2637⟩,⟨Z3675,(R Z7194 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4088 u107 107),(R Z7499 u116 116),(R u65 Z34 65)⟩,⟨Z973,(R (R Z5222 u29 29) u93 93),Z973,Z973⟩,⟨Z1897,(R Z5806 u107 107),Z1897,Z1897⟩,⟨(R u121 Z2958 121),(R Z6845 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4576 u117 117),Z7701,(R Z296 u102 102)⟩,⟨(R u71 Z1172 71),Z5438,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z6110 u80 80),Z2180,Z2180⟩,⟨Z3257,(R Z6949 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z491 u90 90),(R Z4998 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1542 126),(R (R Z5546 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u112 Z2429 112),(R Z6410 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3512,Z7087,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,Z5671,Z1753,Z1753⟩,⟨Z2674,(R Z6738 u28 28),Z2674,Z2674⟩,⟨Z3722,(R Z7222 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4200 u29 29) u93 93),Z7532,(R u65 Z66 65)⟩,⟨(R Z1049 u29 29),(R Z5249 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1987 7),(R Z5865 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R Z6872 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4912 u84 84) u107 107),(R Z7742 u28 28),(R u71 Z329 71)⟩,⟨(R u120 Z1228 120),(R Z5464 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2245,Z6192,Z2245,Z2245⟩,⟨Z3341,Z7009,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z551 12),Z5019,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1600 u93 93),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2515 57),(R Z6536 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3563,Z7124,Z3563,Z3563⟩⟩,⟨⟨(R Z782 u48 48),(R Z5128 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1790,(R (R Z5708 u102 102) u107 107),Z1790,Z1790⟩,⟨(R u62 Z2780 62),Z6758,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3786,Z7272,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4384 u29 29) u93 93),Z7579,(R u12 Z156 12)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5992 u28 28),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3107,Z6895,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z361 71),Z4936,(R Z7771 u104 104),(R u71 Z361 71)⟩,⟨Z1359,Z5487,Z1359,Z1359⟩,⟨Z2304,Z6252,Z2304,Z2304⟩,⟨Z3388,Z7049,Z3388,Z3388⟩⟩,⟨⟨Z626,Z5050,Z626,Z626⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5599 u102 102) u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2586 u58 58),(R Z6596 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3616,(R Z7147 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z864,(R Z5151 u84 84),Z864,Z864⟩,⟨Z1825,(R Z5730 u102 102),Z1825,Z1825⟩,⟨(R u120 Z2856 120),(R Z6786 u80 80),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3859,(R Z7322 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R Z7461 u80 80),(R u65 Z22 65)⟩,⟨Z940,(R Z5185 u84 84),Z940,Z940⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5775 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),(R Z6816 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,Z4494,(R Z7623 u104 104),Z247⟩,⟨(R u7 Z1143 7),(R (R Z5418 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2154,(R Z6062 u28 28),Z2154,Z2154⟩,⟨(R u126 Z3206 126),(R Z6927 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z444 12),(R (R Z4978 u29 29) u93 93),(R Z7832 u116 116),(R u12 Z444 12)⟩,⟨Z1390,(R (R Z5531 u29 29) u93 93),Z1390,Z1390⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6336 u80 80),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3473,(R Z7074 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z686,(R Z5092 u84 84),Z686,Z686⟩,⟨Z1723,(R Z5655 u102 102),Z1723,Z1723⟩,⟨Z2656,Z6717,Z2656,Z2656⟩,⟨Z3692,(R (R Z7200 u80 80) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4108 u117 117),(R Z7512 u28 28),(R u1 Z38 1)⟩,⟨Z980,(R (R (R Z5226 u29 29) u93 93) u107 107),Z980,Z980⟩,⟨(R Z1923 u117 117),(R (R Z5812 u107 107) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),(R Z6854 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4628,(R Z7710 u116 116),(R u7 Z315 7)⟩,⟨Z1184,(R Z5445 u107 107),Z1184,Z1184⟩,⟨Z2188,(R Z6132 u28 28),Z2188,Z2188⟩,⟨(R Z3261 u128 128),(R Z6972 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5003 u102 102) u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1560,(R (R (R Z5551 u29 29) u93 93) u107 107),Z1560,Z1560⟩,⟨(R u112 Z2437 112),Z6428,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3522,Z7091,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u102 102),(R Z5678 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2681,Z6742,Z2681,Z2681⟩,⟨Z3738,(R (R Z7252 u28 28) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4240 u117 117),(R Z7537 u116 116),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5254 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z5958,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z6883 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4917 u84 84) u117 117),(R (R Z7749 u28 28) u104 104),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5469 u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u12 Z2252 12),Z6208,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3357,Z7018,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z559 12),(R Z5024 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1604,(R (R Z5579 u29 29) u93 93),Z1604,Z1604⟩,⟨(R u121 Z2542 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3569,(R Z7131 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),(R Z5136 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R (R Z5713 u102 102) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2792 62),Z6763,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3800,(R Z7278 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4397 u29 29) u93 93),(R Z7590 u28 28),Z164⟩,⟨Z1116,(R Z5280 u107 107),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6004,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6899 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R Z4955 u102 102),(R Z7777 u104 104),Z387⟩,⟨Z1368,(R (R Z5509 u29 29) u93 93),Z1368,Z1368⟩,⟨Z2325,Z6272,Z2325,Z2325⟩,⟨Z3433,Z7056,Z3433,Z3433⟩⟩,⟨⟨(R Z646 u93 93),(R Z5058 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,Z5611,Z1659,Z1659⟩,⟨(R Z2607 u116 116),(R Z6622 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3635,(R Z7156 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u26 Z881 26),(R Z5156 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1829,(R Z5746 u102 102),Z1829,Z1829⟩,⟨(R u120 Z2860 120),(R (R Z6791 u80 80) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3863,(R Z7400 u80 80),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33334 ok33334)
