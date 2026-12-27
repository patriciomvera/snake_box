import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30816 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105944) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 9372062984415078187066) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 101164197216264) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949872) (lf 882793493264105504) (lf 1949872) (lf 1949872))) (node (node (lf 109960357789828) (lf 14228185172) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468971) (lf 1144039658134208598) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 6272631652368769122316) (lf 7449731147) (lf 7449731147)) (node (lf 1810621) (lf 1071957877524906022) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 109958008471576) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 1103500666699710496) (lf 12886417590) (lf 12886417590)) (node (lf 66526426865737) (lf 7969786154746709934100) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 999906875724660804) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 8043618185729653817398) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 6493929528659879837704) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134550210374361710628) (lf 8560289131788860375062) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3359063))) (node (node (node (lf 1138823) (lf 11543085067) (lf 1138823) (lf 1138823)) (node (lf 1333122667527847972) (lf 12885737536) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 57729796874249) (lf 7969885227341442498568) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007251) (lf 747687703466000420) (lf 2007251) (lf 2007251))) (node (node (lf 774698310208405636) (lf 14630871130) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477615) (lf 1144039658134224996) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 6272568606372032331796) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 891813893100847152) (lf 3195139) (lf 3195139))) (node (node (lf 14228299908) (lf 16643981336) (lf 14228299908) (lf 14228299908)) (node (lf 105015911211163) (lf 1103512761596231716) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 8781541973183208931348) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359031)) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 7453178234893030866952) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 6494019610548032061466) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 100064887095350) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 6124985642184786214924) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147447) (lf 972878685588357156) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 1144039659006836836) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 666609718919331852) (lf 12550856883) (lf 12550856883)) (node (lf 12544200349672429731860) (lf 7969687075554907602964) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3293453) (lf 891820490707484740) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 8412580083304722071596) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705583) (lf 134705745166440) (lf 69823216705583) (lf 69823216705583)) (node (lf 761947) (lf 6125057705276382412822) (lf 761947) (lf 761947)) (lf 3408193)) (node (node (lf 2886000675) (lf 9372062982216054931510) (lf 2886000675) (lf 2886000675)) (node (lf 11953940565910847266820) (lf 828752500516749320) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16712016101) (lf 8781650062872800903194) (lf 16712016101) (lf 16712016101)) (lf 3408249))) (node (node (node (lf 188423) (lf 900825487650652224) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 9371927890719907987540) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624713357) (lf 6272586616372495335436) (lf 13624713357) (lf 13624713357)) (node (lf 136905775456441) (lf 8781650068370359042084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5436219409) (lf 1026920777309929496) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 1103500665894404116) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775720983) (lf 7969732111551181389844) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522841) (lf 127555697705040) (lf 3522841) (lf 3522841))) (node (node (lf 120409073868947) (lf 1026915279752052780) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866527) (lf 6124985639985762959368) (lf 140200551866527) (lf 140200551866527)) (node (lf 139652943691934) (lf 882806692101259286) (lf 139652943691934) (lf 139652943691934)) (lf 3490121)) (node (node (lf 6778363941) (lf 9371900854828492554298) (lf 6778363941) (lf 6778363941)) (node (lf 8412670170696942895236) (lf 747672310303211528) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291535) (lf 8560036935707285307424) (lf 69826438291535) (lf 69826438291535)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 9060532248) (lf 155659) (lf 155659)) (node (lf 100067236438150) (lf 116561118134336) (lf 100067236438150) (lf 100067236438150)) (node (lf 44535120453641) (lf 1071957875511640072) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7969885240535582031904) (lf 974947) (lf 974947))) (node (node (lf 106507) (lf 116557293076564) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 14630568026) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 8560027917512914272268) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529118) (lf 7969876236634862157862) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 1026937269984591896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 1103475378200330276) (lf 16644571321) (lf 16644571321)) (node (lf 12691760790363645214744) (lf 891813891221798932) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3391789) (lf 972886377069412422) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 9150422830154240180278) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 675614716265152520) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474425509) (lf 7231844337501482516506) (lf 128108474425509) (lf 128108474425509)) (lf 3359067))) (node (node (node (lf 1204363) (lf 837769595577647158) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9371972915721065496640) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 909801896888844296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023603) (lf 6494019616045590200356) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 15301959780) (lf 385035) (lf 385035)) (node (lf 12953460911) (lf 1103464381204840456) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 7231799298206673846292) (lf 6107619411) (lf 6107619411)) (node (lf 3449251) (lf 1044936280431722544) (lf 3449251) (lf 3449251))) (node (node (lf 47832447000599) (lf 6863008545114027376684) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844155546) (lf 891803993939427366) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350171) (lf 1071938082557263892) (lf 122610379350171) (lf 122610379350171)) (lf 3522871)) (node (node (lf 1318945) (lf 1116992771199778870) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 6051252706886319079432) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 7305703371390492999706) (lf 1908841) (lf 1908841)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 954865381221548043) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 1117002666804559944) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 7010429357724455305228) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 7305793448880598712356) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 900814488306286616) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 1103489670241091596) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 828750302298767380) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 999906881764573252) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 109962706092076) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405487) (lf 1103509465343000646) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810645) (lf 7969732112650693017622) (lf 1810645) (lf 1810645)) (lf 3547567)) (node (node (lf 11476967587) (lf 8043645209526441345082) (lf 11476967587) (lf 11476967587)) (node (lf 14295802051) (lf 7453223270889304653832) (lf 14295802051) (lf 14295802051)) (node (lf 136355080077512) (lf 7305649331493499338784) (lf 136355080077512) (lf 136355080077512)) (lf 3506553))) (node (node (node (lf 1237127) (lf 1026926277485690944) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 139652204838996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120959836651660) (lf 7453178237092054122508) (lf 120959836651660) (lf 120959836651660)) (node (lf 1121531563521933496) (lf 7305703377987562766374) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805715081) (lf 981886979388424216) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 1103472078725873686) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 6494001592850987663380) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375389) (lf 1044957171689521246) (lf 3375389) (lf 3375389))) (node (node (lf 8043618172539877081226) (lf 9150566939844758159404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371810785588751548590) (lf 7231790284410349322248) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6913024067) (lf 999900282413105174) (lf 6913024067) (lf 6913024067)) (lf 3293515)) (node (node (lf 125905692565667) (lf 1144016568389910586) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 8781397851398063046664) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538181550126) (lf 7305703374689027883040) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 94567328481304)))) (node (node (node (node (lf 548883) (lf 819749699509993516) (lf 548883) (lf 548883)) (node (lf 7046750245) (lf 12885606464) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852101) (lf 8560145008904202862600) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007699) (lf 1044923081460154400) (lf 1007699) (lf 1007699))) (node (node (lf 1155211) (lf 1138774) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 9150612001129799385178) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 828759097855049740) (lf 16040714439) (lf 16040714439)) (node (lf 140204310388927) (lf 972868784883367974) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5704458261) (lf 119852807929880) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957909018) (lf 1103486373316771876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16644776148) (lf 1044936278552674324) (lf 16644776148) (lf 16644776148)) (node (lf 3522861) (lf 8191327255104513048646) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 864791189785149494) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305118368) (lf 5903651732698609958920) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099005867797004452) (lf 6125057707475405668378) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3211615))) (node (node (node (lf 1597587) (lf 954863185889493046) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 116561655005256) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107668906183) (lf 1044909887320621064) (lf 128107668906183) (lf 128107668906183)) (node (lf 1108019663920054450) (lf 7305703376888051138596) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187979) (lf 16644104312) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 1103473177297993736) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 8559964871516177481748) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 7969885249331675054128) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 8412535047308448284716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107373) (lf 909820591472197674) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 828747003898052630) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 10805821584) (lf 9150566945342316298294) (lf 10805821584) (lf 10805821584)) (node (lf 1613893) (lf 7305631303900850290696) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 882806692369694746) (lf 66527500755017) (lf 66527500755017)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 12482723847) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 14227783764) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698537163) (lf 666609716033650700) (lf 14698537163) (lf 14698537163)) (node (lf 16712130743) (lf 7969885242734605287460) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1026915279751708696) (lf 1140957193) (lf 1140957193)) (node (lf 20669939732) (lf 1103464382010146836) (lf 20669939732) (lf 20669939732)) (node (lf 119311307415701) (lf 7969714097152671875092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162391) (lf 108863999836230) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233353) (lf 8043735273822407524396) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691372703) (lf 5534653800828964536328) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913148743045081579550) (lf 7305658333195195957270) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342661)) (node (node (lf 12013854883) (lf 8043681238323460374586) (lf 12013854883) (lf 12013854883)) (node (lf 15369576645) (lf 8560027915313891016712) (lf 15369576645) (lf 15369576645)) (node (lf 15235375275) (lf 8560027928508030550048) (lf 15235375275) (lf 15235375275)) (lf 3375485))) (node (node (node (lf 1677795333) (lf 981894679258415176) (lf 1677795333) (lf 1677795333)) (node (lf 846773498580074636) (lf 1026940568519524438) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14765555852) (lf 6051252709085342334988) (lf 14765555852) (lf 14765555852)) (node (lf 1007707) (lf 855785095410728998) (lf 1007707) (lf 1007707))) (node (node (lf 1204243) (lf 954868679756480536) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 1103509462121775126) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511405016791359471638) (lf 747678907372978196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178785) (lf 972881979022901310) (lf 3178785) (lf 3178785))) (node (node (lf 1812111373) (lf 139649520484396) (lf 1812111373) (lf 1812111373)) (node (lf 9371806279240076607646) (lf 7969660047360073564168) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789603) (lf 8560172038198548529174) (lf 15369789603) (lf 15369789603)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 9150566947541339553850) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 7453277314084833198088) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958063) (lf 891813892027105312) (lf 1958063) (lf 1958063)) (lf 102263909990424)))) (node (node (node (node (lf 1138821) (lf 94567328825388) (lf 1138821) (lf 1138821)) (node (lf 3288637449) (lf 8412697187890150195264) (lf 3288637449) (lf 3288637449)) (node (lf 48933166948361) (lf 7969876220142187741192) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 6494001601647080685604) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 9328967766) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 16643981414) (lf 16040452263) (lf 16040452263)) (node (lf 1513254010252492816) (lf 8560181039900245147660) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140204243140798) (lf 972878685991010346) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10000416900) (lf 139646433148952) (lf 10000416900) (lf 10000416900)) (node (lf 103916399648939) (lf 134701180911652) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 7453376399873705295892) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 1044946171204337738) (lf 3424565) (lf 3424565))) (node (node (lf 12819112095) (lf 8043681236124437119030) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 828747002958528520) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 828753601236353050) (lf 61029942616135) (lf 61029942616135)) (lf 3391845))) (node (node (node (lf 1409359877) (lf 12214255627) (lf 1409359877) (lf 1409359877)) (node (lf 12550774955) (lf 119860189937736) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 5534689831825006821388) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023543) (lf 8560081973902582349860) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 17046683659) (lf 1695889) (lf 1695889)) (node (lf 483379) (lf 1103500665089097736) (lf 483379) (lf 483379)) (node (lf 981901281160872082) (lf 7231817312605183361044) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326217) (lf 909831590682116158) (lf 3326217) (lf 3326217))) (node (node (lf 100065692762246) (lf 102266124582956) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356244535) (lf 1103503966308384816) (lf 35738356244535) (lf 35738356244535)) (node (lf 990912328639266970) (lf 7305631311597431685142) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309887)) (node (node (lf 12886220944) (lf 139650191573046) (lf 12886220944) (lf 12886220944)) (node (lf 46734143692805) (lf 8560009900915381501960) (lf 46734143692805) (lf 46734143692805)) (node (lf 8121032805) (lf 882790194729222170) (lf 8121032805) (lf 8121032805)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 1026922976333217803) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 119860995244116) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794251) (lf 8781316788803793485836) (lf 1794251) (lf 1794251)) (node (lf 206716307161192) (lf 999889283538616356) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473609) (lf 864791188308672536) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 1103473178103300116) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 828752501322055700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293463) (lf 1071965575314260038) (lf 3293463) (lf 3293463))) (node (node (lf 6107389979) (lf 9150539918246993887276) (lf 6107389979) (lf 6107389979)) (node (lf 105015911309487) (lf 5534689829625983565832) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699612319) (lf 8560036930209727168534) (lf 140202699612319) (lf 140202699612319)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 8043735281518988918842) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369674949) (lf 7010510420318724866056) (lf 15369674949) (lf 15369674949)) (node (lf 15168258218) (lf 7305658338692754096160) (lf 15168258218) (lf 15168258218)) (lf 3473789))) (node (node (node (lf 79791760533807327459983364) (lf 1144024264971190283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 835670) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 7305631306099873546252) (lf 6376005711) (lf 6376005711)) (node (lf 893021) (lf 101166210482214) (lf 893021) (lf 893021))) (node (node (lf 10403094675) (lf 1144019866924613656) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 134702523744288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 7453250299084138692628) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375401) (lf 8560181070686570725444) (lf 3375401) (lf 3375401))) (node (node (lf 1279072873855795220) (lf 9372062976718496792620) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 175926223028256) (lf 5682272789415183171592) (lf 175926223028256) (lf 175926223028256)) (node (lf 57731139018789) (lf 999881586957221910) (lf 57731139018789) (lf 57731139018789)) (lf 3391829)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (node (lf 113263053914246) (lf 855785093397463048) (lf 113263053914246) (lf 113263053914246)) (node (lf 17114718383) (lf 999900283084193824) (lf 17114718383) (lf 17114718383)) (lf 116553869885451))))) (node (node (node (node (node (lf 155653) (lf 196619) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 8043681241621995257920) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 972878683709308936) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973810352) (lf 8191237162221244547104) (lf 15973810352) (lf 15973810352))) (node (node (lf 109960827576454) (lf 14227767307) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243495) (lf 136347495743574) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 7010501415318493364236) (lf 6375989319) (lf 6375989319)) (node (lf 16376365244) (lf 8560145025396877279270) (lf 16376365244) (lf 16376365244))) (node (node (lf 14161207443) (lf 116554004594712) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1103509462792863776) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 8560081965106489327636) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244331) (lf 1044942872669454404) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 828744803935240200) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134568224772871192612) (lf 6051252716781923729434) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408215))) (node (node (node (lf 1204359) (lf 1026915282369413164) (lf 1204359) (lf 1204359)) (node (lf 1333122666856742920) (lf 136352327729216) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 57730333745161) (lf 8191246156226359771144) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007219) (lf 7969741127546529169444) (lf 2007219) (lf 2007219))) (node (node (lf 139275) (lf 1026940568519524363) (lf 139275) (lf 139275)) (node (lf 4362477613) (lf 1144050653250650214) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 6493929535256949604372) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 909828291610361904) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 17046683672) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 1103478676869480486) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584816600607743361050) (lf 972858889278717972) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408183)) (node (node (lf 12819095703) (lf 954863183406465078) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 693629114774667272) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 828755800259641370) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079))) (node (node (node (lf 2483200005) (lf 864793392365174842) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 139651399532616) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044945627757707400) (lf 6272559594774731063308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523800679) (lf 999900283352629284) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 136348770959462) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 1103466580496564236) (lf 12282388643) (lf 12282388643)) (node (lf 12544200348022960848916) (lf 6051252713483388846100) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3326221) (lf 909834889216999492) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 7822320301741961707564) (lf 48929945346069) (lf 48929945346069)) (node (lf 96111964126363120197550110) (lf 1103509465208782916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 761941) (lf 6493992586751244533782) (lf 761941) (lf 761941)) (lf 3440961)) (node (node (lf 3422871587) (lf 7379562422871689527354) (lf 3422871587) (lf 3422871587)) (node (lf 13490495683) (lf 7010501413119470108680) (lf 13490495683) (lf 13490495683)) (node (lf 15638241481) (lf 6125057710773940551712) (lf 15638241481) (lf 15638241481)) (lf 3424633))) (node (node (node (lf 319495) (lf 12885426183) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 125358553464916) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832722061) (lf 828747003226963980) (lf 14832722061) (lf 14832722061)) (node (lf 136905775325369) (lf 8781695104366632828964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731940489) (lf 1144014369366392856) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 972858891627593748) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 8191093040436098662420) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 999917876880851032) (lf 3195163) (lf 3195163))) (node (node (lf 837756402512576650) (lf 1116987273641639980) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551833775) (lf 6493920521460625080328) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144036915530023070) (lf 891813891356016662) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162443)) (node (node (lf 303109) (lf 12482953274) (lf 303109) (lf 303109)) (node (lf 1630279) (lf 7969741112153366380552) (lf 1630279) (lf 1630279)) (node (lf 69826438291503) (lf 7305676353091263610912) (lf 69826438291503) (lf 69826438291503)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 9328967704) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 9150539929242110165056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 7305766411889671651336) (lf 57730333745223) (lf 57730333745223)) (node (lf 974931) (lf 8560181050895361425440) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 119856096297046) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 8781388846397831544844) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902529086) (lf 891803991053746214) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 116555078336536) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1103478676735262756) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 101165002522644) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440941) (lf 999907975236288582) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 9371783759039157452854) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 7969669054559328321544) (lf 106115557105825) (lf 106115557105825)) (node (lf 125909316706469) (lf 7305631313796454940698) (lf 125909316706469) (lf 125909316706469)) (lf 3391835))) (node (node (node (lf 1335435) (lf 900819990092513334) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1144019866924924992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502125765) (lf 8560199052099731406856) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859795) (lf 7453250307880231714852) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 1106022) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 1103466580228128776) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586627) (lf 7305586274501646270484) (lf 6107586627) (lf 6107586627)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 7822239236948668891180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846779546229620890) (lf 1103500667102363686) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733373595) (lf 8191327227616722354196) (lf 121510733373595) (lf 121510733373595)) (lf 3359035)) (node (node (lf 4362346521) (lf 1144014369366655030) (lf 4362346521) (lf 4362346521)) (node (lf 14161600707) (lf 6125039683181291503624) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 7453277323980437848090) (lf 66527500755045) (lf 66527500755045)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 954865384912748602) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 1144024264971436104) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486230763019452426) (lf 7231790286609372577804) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7986798647) (lf 882795692287361060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 954857684640038936) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 134699570298892) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 117112149942421) (lf 7231844334202947633172) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 1044942878038360132) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 900814490319781932) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405471) (lf 134704670638160) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 8191093041535610290198) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 12013838499) (lf 105565599039546) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 738665111048454152) (lf 15369543875) (lf 15369543875)) (node (lf 16040878283) (lf 738678305187987488) (lf 16040878283) (lf 16040878283)) (lf 3539321))) (node (node (node (lf 1368199) (lf 105562445234240) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 1117009263874326612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13557596300) (lf 693631313797922828) (lf 13557596300) (lf 13557596300)) (node (lf 1121531563521802424) (lf 792724799251415078) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456905) (lf 12482723864) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669463) (lf 134702523662358) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 828753600833699860) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391773) (lf 1071984267011932264) (lf 3391773) (lf 3391773))) (node (node (lf 2214813717) (lf 125355869110316) (lf 2214813717) (lf 2214813717)) (node (lf 9371810785588751548574) (lf 7305577260705321746440) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6913024035) (lf 8560145016600784257046) (lf 6913024035) (lf 6913024035)) (lf 3342667)) (node (node (lf 125905692565637) (lf 119859250413626) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 7453250292487068925960) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503584176538181550126) (lf 8560081971703559094304) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 100064618266648)))) (node (node (node (node (lf 548899) (lf 837764092583575563) (lf 548899) (lf 548899)) (node (lf 3288653833) (lf 1026926274868330560) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874309) (lf 7305793433487435923464) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007667) (lf 8191327234213792120864) (lf 1007667) (lf 1007667))) (node (node (lf 1269899) (lf 125353386082390) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 15301656676) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 101164465651724) (lf 16040845519) (lf 16040845519)) (node (lf 140203773386943) (lf 1044926379995037734) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5704458261) (lf 704536) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957843482) (lf 855774097408770084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354006204616) (lf 8560145015501272629268) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309873) (lf 8560262136579375169606) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 105565330604086) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305052832) (lf 6051225685288554807304) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9003056068993060733092) (lf 6493992588950267789338) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3318163))) (node (node (node (lf 1597603) (lf 100064618528822) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 9150539933640156676168) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 8191327221019652587528) (lf 119310502125705) (lf 119310502125705)) (node (lf 2040053) (lf 7453277329477995986980) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 16643981323) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 1103478674856214536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 6051225691885624573972) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 8560181059691454447664) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 9150404810258172526636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 1103490772168654896) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 6051252714582900473878) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522875)) (node (node (lf 12886220958) (lf 125356540198966) (lf 12886220958) (lf 12886220958)) (node (lf 46734143692867) (lf 720650712538939400) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121032807) (lf 891813891624452122) (lf 8121032807) (lf 8121032807)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 1026937269984608340) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695947) (lf 7969660049559096819724) (lf 1695947) (lf 1695947)) (node (lf 17114783927) (lf 8191246171619522560036) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 94564845453336) (lf 3288473613) (lf 3288473613)) (node (lf 169328146415636) (lf 1103469879568367636) (lf 169328146415636) (lf 169328146415636)) (node (lf 121510330671253) (lf 8560009907512451268628) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211543) (lf 972886383511928902) (lf 3211543) (lf 3211543))) (node (node (lf 10330573011789929414664) (lf 116559775957036) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117047) (lf 5682227753418909384712) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357382309134366) (lf 747680006884605974) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3162439)) (node (node (lf 15235080355) (lf 109963645616186) (lf 15235080355) (lf 15235080355)) (node (lf 13490495621) (lf 6272640657369000624136) (lf 13490495621) (lf 13490495621)) (node (lf 15973761226) (lf 8781388857392947822624) (lf 15973761226) (lf 15973761226)) (lf 3391869))) (node (node (node (lf 1677860873) (lf 13422878792) (lf 1677860873) (lf 1677860873)) (node (lf 1433647) (lf 119853613269078) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 6125039685380314759180) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 882806693175001126) (lf 1007675) (lf 1007675))) (node (node (lf 1543675923) (lf 981890277923356696) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 134702523695130) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 7969741118750436147220) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 891820483728162884) (lf 3227943) (lf 3227943))) (node (node (lf 2214764557) (lf 1026915279886385196) (lf 2214764557) (lf 2214764557)) (node (lf 1581121) (lf 8191020976244990836744) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 7969885235038023893014) (lf 1859779) (lf 1859779)) (lf 3293521)) (node (node (lf 125355399856260) (lf 125356808634426) (lf 125355399856260) (lf 125355399856260)) (node (lf 927851487757353094) (lf 792708306576998408) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 17114718415) (lf 909828290536620064) (lf 17114718415) (lf 17114718415)) (lf 105562444922904)))) (node (node (node (node (lf 1204357) (lf 981879282806915083) (lf 1204357) (lf 1204357)) (node (lf 7046832165) (lf 981890278728876096) (lf 7046832165) (lf 7046832165)) (node (lf 57729259970569) (lf 8191237149027105013768) (lf 57729259970569) (lf 57729259970569)) (node (lf 13651140118577370775602) (lf 828753601907441700) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9731940485) (lf 136348502523990) (lf 9731940485) (lf 9731940485)) (node (lf 16040583343) (lf 17046683750) (lf 16040583343) (lf 16040583343)) (node (lf 184723389923344) (lf 5682272796012252938260) (lf 184723389923344) (lf 184723389923344)) (node (lf 140203706269886) (lf 7453376411968333201450) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14228299922) (lf 14630469656) (lf 14228299922) (lf 14228299922)) (node (lf 103916399583387) (lf 1103500666968145956) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 891794095449096212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 999917870841004112) (lf 3473717) (lf 3473717))) (node (node (lf 14966595743) (lf 109963377180726) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 7010456377123196321800) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 7231871359099246788634) (lf 61029942616103) (lf 61029942616103)) (lf 3424613))) (node (node (node (lf 2483101701) (lf 12214951990) (lf 2483101701) (lf 2483101701)) (node (lf 12550791339) (lf 9371927884122838220872) (lf 12550791339) (lf 12550791339)) (node (lf 128106595131529) (lf 5682263784414951669772) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523817079) (lf 855785095276511268) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 125353654534244) (lf 1302667) (lf 1302667)) (node (lf 417827) (lf 1103503963624030216) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 7305604288900155785236) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 104465953325118) (lf 3178765) (lf 3178765))) (node (node (lf 100066162565254) (lf 8412553061706957799468) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956091) (lf 134702926594110) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 720658409120333846) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326271)) (node (node (lf 1335331) (lf 1026920777444524086) (lf 1335331) (lf 1335331)) (node (lf 55531042021381) (lf 6125057697579801018376) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047258185) (lf 8560172040397571784730) (lf 7047258185) (lf 7047258185)) (lf 3539315))) (node (node (node (lf 13221798021) (lf 1026922978950807610) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 8412697198885266473044) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698537163) (lf 675616915288408076) (lf 14698537163) (lf 14698537163)) (node (lf 206716307161176) (lf 1044925280483409956) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 954863182198259736) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 1103478675661520916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002017000365523092) (lf 7010501419716539875348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326231) (lf 111063023091786) (lf 3326231) (lf 3326231))) (node (node (lf 50029859659795) (lf 9371900847131911159852) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015911309471) (lf 5682263782215928414216) (lf 105015911309471) (lf 105015911309471)) (node (lf 139652943790286) (lf 7453250300183650320406) (lf 139652943790286) (lf 139652943790286)) (lf 3293511)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 7231871349203642138632) (lf 14295801989) (lf 14295801989)) (node (lf 130857051963562) (lf 747685504442744864) (lf 130857051963562) (lf 130857051963562)) (lf 3539325))) (node (node (node (lf 79174032212100) (lf 1144024265844047944) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 16643981398) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 720652911562194956) (lf 7449747535) (lf 7449747535)) (node (lf 208915397443676) (lf 972878685722574886) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013707411) (lf 954873077803057176) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1103489671583268896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882121) (lf 828759098391920660) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408169) (lf 909834882237677636) (lf 3408169) (lf 3408169))) (node (node (lf 1279072873855795212) (lf 7379535399074901999670) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 175926222913568) (lf 5903633718300100444168) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930162274341) (lf 1044917583902015510) (lf 59930162274341) (lf 59930162274341)) (lf 3424597)) (node (node (lf 6912532515) (lf 1026922976467779642) (lf 6912532515) (lf 6912532515)) (node (lf 1646665) (lf 882806691161735176) (lf 1646665) (lf 1646665)) (node (lf 16040927409) (lf 7305766425083811184672) (lf 16040927409) (lf 16040927409)) (lf 116557561364504))))) (node (node (node (node (node (lf 548869) (lf 1138712) (lf 548869) (lf 548869)) (node (lf 95668720124038) (lf 109964048269376) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933703852103) (lf 999900281473581064) (lf 48933703852103) (lf 48933703852103)) (node (lf 1900720) (lf 8560172043696106668064) (lf 1900720) (lf 1900720))) (node (node (lf 109960827576452) (lf 14228217940) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 1144050653250650198) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 7305649320498383061004) (lf 7449731143) (lf 7449731143)) (node (lf 2089087) (lf 7305793449980110340134) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 981901273039798296) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 1103473179177041956) (lf 16644513974) (lf 16644513974)) (node (lf 66526426865689) (lf 855785094202769428) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 8560262135479863541828) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 8412553067204515938358) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 7231799291609604079624) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134568226422339960868) (lf 6125039693076896153626) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3178841))) (node (node (node (lf 1335431) (lf 94567328956460) (lf 1335431) (lf 1335431)) (node (lf 1333122667527847944) (lf 139650862661696) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 99135754527523827993837576) (lf 8560181037701221892104) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023651) (lf 8191102056431446442020) (lf 2023651) (lf 2023651))) (node (node (lf 139271) (lf 15301927012) (lf 139271) (lf 139271)) (node (lf 11215908654132681342992) (lf 134704670924888) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 828744804740546580) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 101166881570864) (lf 3318163) (lf 3318163))) (node (node (lf 47830433718291) (lf 125351171489816) (lf 47830433718291) (lf 47830433718291)) (node (lf 855787295844221098) (lf 134702523793446) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825607806998102042) (lf 999880487445594132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424567)) (node (node (lf 14966579351) (lf 9371900852629469298742) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8559982879317617229832) (lf 14161584323) (lf 14161584323)) (node (lf 108203214755541699262988326) (lf 7453250302382673575962) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408231))) (node (node (node (lf 4630683653) (lf 900822184887795719) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 9150611991234194735176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258696) (lf 6493920523659648335884) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8523800663) (lf 1044936279626416164) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 139647305891942) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 1103469879031496716) (lf 12282388627) (lf 12282388627)) (node (lf 12544200349672429617172) (lf 6125039689778361270292) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3162383) (lf 107764488208452) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 900814489246040108) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251522628260181950494) (lf 134703462613062) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853205) (lf 828752501456273430) (lf 14832853205) (lf 14832853205)) (lf 3473729)) (node (node (lf 6644097059) (lf 7822284280641524072506) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853827) (lf 7231862342004387381256) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835899593) (lf 6493992592248802672672) (lf 136904835899593) (lf 136904835899593)) (lf 3449251))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 14227914836) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832672909) (lf 7231817308207136849932) (lf 14832672909) (lf 14832672909)) (node (lf 136904835801273) (lf 828755801064947750) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715085) (lf 864793387331960856) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 1103509461987557396) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 8560027921910960783380) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293467) (lf 1044953873154637912) (lf 3293467) (lf 3293467))) (node (node (lf 981871590588432522) (lf 119858310889516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833759) (lf 828743704423596040) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 101165136740374) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 827429) (lf 1026922976333447226) (lf 827429) (lf 827429)) (node (lf 47833655337027) (lf 8191102041038283653128) (lf 47833655337027) (lf 47833655337027)) (node (lf 1648378493358686254) (lf 7453250305681208459296) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 136348502523928) (lf 548875) (lf 548875)) (node (lf 3288653861) (lf 9371900858127027437632) (lf 3288653861) (lf 3288653861)) (node (lf 48933166964745) (lf 855758701360300040) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 972865486348484640) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 1106006) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 828753600296828940) (lf 16040714443) (lf 16040714443)) (node (lf 14093884496544902398014) (lf 7969885243834116915238) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 172051) (lf 1117009263874179096) (lf 172051) (lf 172051)) (node (lf 34638576050203) (lf 134702523777060) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006204616) (lf 972878684514615316) (lf 136354006204616) (lf 136354006204616)) (node (lf 3457325) (lf 1044943972181082182) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 7379562420672666271798) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 8191029983444245594120) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474179749) (lf 720660608143589402) (lf 128108474179749) (lf 128108474179749)) (lf 3440987))) (node (node (node (lf 1597579) (lf 954863185621057590) (lf 1597579) (lf 1597579)) (node (lf 10994466657705893576714) (lf 9372062987713613070400) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128106595147973) (lf 972852292208951304) (lf 128106595147973) (lf 128106595147973)) (node (lf 1859763) (lf 828759099465662500) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 835595) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 1103469878763061256) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 675621313334919188) (lf 6107586579) (lf 6107586579)) (node (lf 3547567) (lf 882802289357127728) (lf 3547567) (lf 3547567))) (node (node (lf 84023517438318590189256710) (lf 819749695953223724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855786745484361882) (lf 1103503965637296166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066955) (lf 8560262109091584475156) (lf 122610245066955) (lf 122610245066955)) (lf 3391803)) (node (node (lf 10625612834976808763408) (lf 119858981978166) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15235342531) (lf 6493974564656153624584) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 8781442897289941483546) (lf 57731273498697) (lf 57731273498697)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 102263910219834) (lf 11074084997) (lf 11074084997)) (node (lf 11068262641749675245580) (lf 9372062992111659581512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1486237360290619402) (lf 7305577262904345001996) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7986667575) (lf 7969876235535350530084) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842271574581133446) (lf 94563771711512) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3422855189) (lf 1103503963892465676) (lf 3422855189) (lf 3422855189)) (node (lf 121510599237829) (lf 7305631310497920057364) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293455) (lf 1071964475802632260) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233365) (lf 9371846803936382615596) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117051) (lf 134705744511056) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451415) (lf 6494001593950499291158) (lf 69825364451415) (lf 69825364451415)) (lf 3195205)) (node (node (lf 15235063971) (lf 864793389882146874) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 7969732104954111623176) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040878251) (lf 7969732118148251156512) (lf 16040878251) (lf 16040878251)) (lf 3187075))) (node (node (node (lf 1630343) (lf 954873077803057163) (lf 1630343) (lf 1630343)) (node (lf 846773498580123788) (lf 9372062998708729348180) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14765605004) (lf 7969687071156861091852) (lf 14765605004) (lf 14765605004)) (node (lf 1121530463204868280) (lf 7969786164642314584102) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 11879587985) (lf 102261426962456) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1103489670912180246) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 7231871355800711905300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440925) (lf 891817185193279550) (lf 3440925) (lf 3440925))) (node (node (lf 2214813709) (lf 11543560236) (lf 2214813709) (lf 2214813709)) (node (lf 9371810785588751483038) (lf 7453151213295266594824) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1876195) (lf 882787995705966614) (lf 1876195) (lf 1876195)) (lf 3178833)) (node (node (lf 94569074278532) (lf 8412697184591615311930) (lf 94569074278532) (lf 94569074278532)) (node (lf 98530627489893313900199942) (lf 828759097586614280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2089199) (lf 855785095008075808) (lf 2089199) (lf 2089199)) (lf 100059182202891)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832167) (lf 1144019866924793920) (lf 7046832167) (lf 7046832167)) (node (lf 44535120437257) (lf 7453367386077380771848) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 8560262115688654241824) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 125351037157387) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 972878683977744396) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140204243271902) (lf 8191327237512327004198) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 172037) (lf 125351037157400) (lf 172037) (lf 172037)) (node (lf 11585104749883086422042) (lf 1103489671851704356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16644776136) (lf 7305793440084505690132) (lf 16644776136) (lf 16644776136)) (node (lf 3375413) (lf 8560289158177139441734) (lf 3375413) (lf 3375413))) (node (node (lf 10805829787) (lf 864791190858891318) (lf 10805829787) (lf 10805829787)) (node (lf 869299194036617376) (lf 6125012661583527231496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099004218327990436) (lf 7453223280784909303834) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342687))) (node (node (node (lf 7158066364012550996100) (lf 100064886964278) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 9371900862525073948744) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147913) (lf 8560262102494514708488) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007269) (lf 792723699739787300) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 16644137080) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 134702523547656) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 6125012668180596998164) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 882809992917844030) (lf 3227913) (lf 3227913))) (node (node (lf 819742003734659206) (lf 9371765739143089799212) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565801365676) (lf 134701986218032) (lf 105565801365676) (lf 105565801365676)) (node (lf 999920078253867162) (lf 6125039690877872898070) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211583)) (node (node (lf 105563922088080) (lf 12214648886) (lf 105563922088080) (lf 105563922088080)) (node (lf 55531042021443) (lf 7969714090555602108424) (lf 55531042021443) (lf 55531042021443)) (node (lf 7047274569) (lf 909828290133966874) (lf 7047274569) (lf 7047274569)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 12482723851) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 1117009263874195540) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 8191020978444014092300) (lf 14698504387) (lf 14698504387)) (node (lf 2039929) (lf 8560181053094384680996) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 1144008871808172056) (lf 5435957261) (lf 5435957261)) (node (lf 20669825044) (lf 1103472078591655956) (lf 20669825044) (lf 20669825044)) (node (lf 9003002018649834406084) (lf 6125057704176870785044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227927) (lf 999907981276201030) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421438472) (lf 8412670155297269645356) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 140200686117039) (lf 5903588682303826657288) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658223678075989245982) (lf 7969741119849947774998) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211591)) (node (node (lf 12013887651) (lf 9371846811632964010042) (lf 12013887651) (lf 12013887651)) (node (lf 125908377215173) (lf 6494001586253917896712) (lf 125908377215173) (lf 125908377215173)) (node (lf 15973761194) (lf 6494001599448057430048) (lf 15973761194) (lf 15973761194)) (lf 3416479))) (node (node (node (lf 4899086345) (lf 1026930675263766600) (lf 4899086345) (lf 4899086345)) (node (lf 3288719403) (lf 1117012562409111638) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 828750301761896460) (lf 5436465227) (lf 5436465227)) (node (lf 1007725) (lf 891813892429758502) (lf 1007725) (lf 1007725))) (node (node (lf 1812127763) (lf 12885426200) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1103509462390210586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 8191102047635353419796) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260711) (lf 7969885260326791331908) (lf 3260711) (lf 3260711))) (node (node (lf 6241394709) (lf 9150611975841031946284) (lf 6241394709) (lf 6241394709)) (node (lf 35738356162593) (lf 8559955857719852957704) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859747) (lf 8560181045397803286550) (lf 1859747) (lf 1859747)) (lf 3342673)) (node (node (lf 1026915284114751620) (lf 12483084346) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 109964519030918) (lf 7969786148149640167432) (lf 109964519030918) (lf 109964519030918)) (node (lf 17114718383) (lf 101165807829024) (lf 17114718383) (lf 17114718383)) (lf 109960223064088)))) (node (node (node (node (lf 1335429) (lf 981879286095626284) (lf 1335429) (lf 1335429)) (node (lf 7046733833) (lf 9150566950839874437184) (lf 7046733833) (lf 7046733833)) (node (lf 57730333810761) (lf 8560172030501967134728) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023669) (lf 7305658340891777351716) (lf 2023669) (lf 2023669))) (node (node (lf 11611021453) (lf 139646433148939) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (node (lf 1513254010252492816) (lf 5903633724897170210836) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162371) (lf 909820588586516522) (lf 3162371) (lf 3162371))) (node (node (lf 116558232961156) (lf 15301640216) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276715) (lf 1103503965503078436) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961290) (lf 7969885233938512265236) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3506485) (lf 1044953867785797712) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 9371846809433940754486) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 7231817306008113594376) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 747682205907861530) (lf 57731273252903) (lf 57731273252903)) (lf 3457381))) (node (node (node (lf 4630585349) (lf 1026920777309929483) (lf 4630585349) (lf 4630585349)) (node (lf 12550758563) (lf 125357748158536) (lf 12550758563) (lf 12550758563)) (node (lf 128107668906121) (lf 5903624713299868942348) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121147495) (lf 891813892295540772) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 1117018061242564708) (lf 1433739) (lf 1433739)) (node (lf 417811) (lf 1103509461182251016) (lf 417811) (lf 417811)) (node (lf 48933972254741) (lf 7453178241490100633620) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 972881985465417790) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 9150422824656682041388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 16443179088) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 7969714098252183502870) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 2617548835) (lf 9371972910223507357750) (lf 2617548835) (lf 2617548835)) (node (lf 11953868501719538221060) (lf 6272631650169745866760) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121032777) (lf 8191246166121964421146) (lf 8121032777) (lf 8121032777)) (lf 3252619))) (node (node (node (lf 1105927) (lf 102263910350906) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 981901273845153876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 6051225687487578062860) (lf 14698504387) (lf 14698504387)) (node (lf 206716307046488) (lf 8191327236412815376420) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 3288604689) (lf 100061329932312) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 134702523645972) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834291348) (lf 7305649324896429572116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3408153) (lf 118759604551760) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 981879282807259180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866551) (lf 5903624711100845686792) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610177917086) (lf 7969786155846221561878) (lf 122610177917086) (lf 122610177917086)) (lf 3342663)) (node (node (lf 303139) (lf 8412670162993851039802) (lf 303139) (lf 303139)) (node (lf 15369543813) (lf 7305658325498614562824) (lf 15369543813) (lf 15369543813)) (node (lf 7315693613) (lf 7969741125347505913888) (lf 7315693613) (lf 7315693613)) (lf 3359103))) (node (node (node (lf 900799099506311300) (lf 116557561380948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 17046683734) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 7969714092754625363980) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 999900283486847014) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 13422362648) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1103490771094913056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 7305703368091958116372) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457321) (lf 8560199085085080240196) (lf 3457321) (lf 3457321))) (node (node (lf 1279072873453092876) (lf 7822257256844736544822) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691421873) (lf 6051207670890045292552) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134568226422340206660) (lf 8191327228716233981974) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3490133)) (node (node (lf 6912598055) (lf 9371972912422530613306) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453701) (lf 891813890416492552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1949928) (lf 8560145022098342395936) (lf 1949928) (lf 1949928)) (lf 9060401176))))) (node (node (node (node (node (lf 548871) (lf 125353386082328) (lf 548871) (lf 548871)) (node (lf 100066766635142) (lf 9371846814931498893376) (lf 100066766635142) (lf 100066766635142)) (node (lf 57729796874311) (lf 1044936277747367944) (lf 57729796874311) (lf 57729796874311)) (node (lf 1007735) (lf 891800692518862880) (lf 1007735) (lf 1007735))) (node (node (lf 1138699) (lf 1026937269984591883) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 7453223273088327909388) (lf 7449862223) (lf 7449862223)) (node (lf 69826438225983) (lf 882796791798988838) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 14227767320) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 747687706351681572) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 882806691967041556) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326251) (lf 8560289157077627813956) (lf 3326251) (lf 3326251))) (node (node (lf 6375612447) (lf 837769593094619190) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 7305586267904576503816) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425541) (lf 828750302701420570) (lf 128108474425541) (lf 128108474425541)) (lf 3277145))) (node (node (node (lf 1597575) (lf 837769590141796363) (lf 1597575) (lf 1597575)) (node (lf 1333122667527831560) (lf 1026926275002662976) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 99135754527527676485877768) (lf 8781541966586139164680) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023635) (lf 8560036937906308562980) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 15301640203) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 1103463281693196296) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 7010438369321756573716) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 972878686393663536) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 1144039658134208536) (lf 47830836387863) (lf 47830836387863)) (node (lf 855787295844221082) (lf 1103490771497566246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 1044916484390387732) (lf 122610379350219) (lf 122610379350219)) (lf 3473719)) (node (node (lf 14966841503) (lf 12214517814) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 8781343808202534502408) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118569510) (lf 828759098794573850) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457383))) (node (node (node (lf 4630814725) (lf 900822189384204346) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 9371972920119112007752) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296242312) (lf 828743704692031500) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8523800631) (lf 1071957877390688292) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433759) (lf 819749693805658136) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 134702523580428) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 6493974571253223391252) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 972885284000301124) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233367) (lf 8043681230626878980140) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691405495) (lf 1103500669249847366) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810651) (lf 738672807629848598) (lf 1810651) (lf 1810651)) (lf 3522881)) (node (node (lf 11208532131) (lf 864793388808405050) (lf 11208532131) (lf 11208532131)) (node (lf 125907571876035) (lf 7305649318299359805448) (lf 125907571876035) (lf 125907571876035)) (node (lf 16712016073) (lf 828752502127362080) (lf 16712016073) (lf 16712016073)) (lf 3473785))) (node (node (node (lf 1122439) (lf 12885426187) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 136353669906516) (lf 103915460010125) (lf 103915460010125)) (node (lf 14765605060) (lf 7305604284502109274124) (lf 14765605060) (lf 14765605060)) (node (lf 1121531563521933528) (lf 828759099599880230) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11879456909) (lf 900822184887795736) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1103469879702585366) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 8781388850795878055956) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326235) (lf 1071975470918910040) (lf 3326235) (lf 3326235))) (node (node (lf 981886983952621706) (lf 981879283612598316) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 7084410014100092207262) (lf 7010429355525432049672) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 972878684648833046) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 6778363941) (lf 1116994970223034426) (lf 6778363941) (lf 6778363941)) (node (lf 47834058006599) (lf 8560036922513145774088) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648386740299874350) (lf 828759099197227040) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 100064618266635)))) (node (node (node (node (lf 286739) (lf 819749693805658123) (lf 286739) (lf 286739)) (node (lf 2617548809) (lf 981890277923536960) (lf 2617548809) (lf 2617548809)) (node (lf 57729259986953) (lf 7969849198544423469064) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007715) (lf 999887084515360800) (lf 1007715) (lf 1007715))) (node (node (lf 614411) (lf 704523) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 1026940568653824090) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 828755799320117260) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388959) (lf 8560181054193896308774) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 204821) (lf 1144030862041055256) (lf 204821) (lf 204821)) (node (lf 11585104751532957909034) (lf 101166076616740) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564360392) (lf 999900282278887444) (lf 14564360392) (lf 14564360392)) (node (lf 3506477) (lf 1071965570347958342) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 7822284278442500816950) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118384) (lf 8559964864919107715080) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099005867797004484) (lf 7969714100451206758426) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490139))) (node (node (node (lf 1335443) (lf 954863182198259723) (lf 1335443) (lf 1335443)) (node (lf 10994520702000933650442) (lf 8043735289215570313288) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 110514274869385) (lf 999873890375827464) (lf 110514274869385) (lf 110514274869385)) (node (lf 1728691) (lf 7010555471708161441828) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1138790) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 1103472077786349576) (lf 11879686289) (lf 11879686289)) (node (lf 14698586323) (lf 7969669061156398088212) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 7969876242132420296752) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546404981246148614) (lf 100067101294636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953559227) (lf 999890384996515878) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 6125012669280108625942) (lf 122610245066907) (lf 122610245066907)) (lf 3440955)) (node (node (lf 105563922088080) (lf 8412697182392592056374) (lf 105563922088080) (lf 105563922088080)) (node (lf 15235375299) (lf 828750301493461000) (lf 15235375299) (lf 15235375299)) (node (lf 7047274597) (lf 855785094605422618) (lf 7047274597) (lf 7047274597)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 981886979388424203) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292772) (lf 981901273039814740) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175256455500754599946) (lf 7453151215494289850380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114800375) (lf 891802891542118436) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 11543085080) (lf 1187857) (lf 1187857)) (node (lf 20669939748) (lf 1103509461450686476) (lf 20669939748) (lf 20669939748)) (node (lf 121510599237781) (lf 720657309608706068) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326223) (lf 909835988728627270) (lf 3326223) (lf 3326223))) (node (node (lf 48929945329673) (lf 954857684774584364) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372719) (lf 5460866824533992112136) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364418639) (lf 828753600967917590) (lf 69825364418639) (lf 69825364418639)) (lf 3227973)) (node (node (lf 11476983971) (lf 9150449853951027707962) (lf 11476983971) (lf 11476983971)) (node (lf 14295834821) (lf 8191093033839028895752) (lf 14295834821) (lf 14295834821)) (node (lf 16040681643) (lf 8191093047033168429088) (lf 16040681643) (lf 16040681643)) (lf 3219847))) (node (node (node (lf 1122313) (lf 109960223178824) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 14630469718) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120959836651660) (lf 8781343810401557757964) (lf 120959836651660) (lf 120959836651660)) (node (lf 1040507) (lf 8560081975002093977638) (lf 1040507) (lf 1040507))) (node (node (lf 792721505079361672) (lf 1144016568389681176) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 135802505322663) (lf 1103500666028621846) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 7305658332095684329492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490077) (lf 7969885257028256448574) (lf 3490077) (lf 3490077))) (node (node (lf 6241394715) (lf 136350985551916) (lf 6241394715) (lf 6241394715)) (node (lf 9371810785588483047582) (lf 666607517010395144) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789635) (lf 7969876227838769135638) (lf 15369789635) (lf 15369789635)) (lf 3211601)) (node (node (lf 125355869642914) (lf 981886980193992762) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217785703672605851654) (lf 7305703361494888349704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958095) (lf 882806692772347936) (lf 1958095) (lf 1958095)) (lf 100064886702104)))) (node (node (node (node (lf 1106053) (lf 954857688331354156) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 119859653066816) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 882780299124572168) (lf 57730333745221) (lf 57730333745221)) (node (lf 811059) (lf 8560289137286418513952) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 9060532310) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (node (lf 1513254010252492816) (lf 891789697402585100) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140204243271870) (lf 8560262118987189125158) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 696341) (lf 6845808664) (lf 696341) (lf 696341)) (node (lf 105016045559979) (lf 1103490771363348516) (lf 105016045559979) (lf 105016045559979)) (node (lf 136354006204616) (lf 882786896194338836) (lf 136354006204616) (lf 136354006204616)) (node (lf 3391797) (lf 8781695123058330501190) (lf 3391797) (lf 3391797))) (node (node (lf 10805829783) (lf 9150449851752004452406) (lf 10805829783) (lf 10805829783)) (node (lf 869298094524989600) (lf 6272586614173472079880) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1099005867796758692) (lf 6272640667264605274138) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3514795))) (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 13422477384) (lf 11611234467) (lf 11611234467)) (node (lf 128107668906181) (lf 8560289124092278980616) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007253) (lf 7969786163542802956324) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (node (lf 450611) (lf 1103490769484300296) (lf 450611) (lf 450611)) (node (lf 14698569875) (lf 828747003763834900) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 891817192172601406) (lf 3260681) (lf 3260681))) (node (node (lf 86871553228934) (lf 7822257251347178405932) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 1103500667773452336) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 828750302432985110) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277119)) (node (node (lf 105563922088080) (lf 136351656640566) (lf 105563922088080) (lf 105563922088080)) (node (lf 55531042054213) (lf 8191075019440519381000) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 101165405175834) (lf 66527500738633) (lf 66527500738633)) (lf 3424627))) (node (node (node (lf 11074183301) (lf 12483387450) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 1144030862041071700) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663171) (lf 8559955859918876213260) (lf 1663171) (lf 1663171)) (node (lf 1693419988264484952) (lf 972867685371740196) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214731785) (lf 837769590141796376) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 738671711003901972) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 6493992585651732906004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277079) (lf 1044943977549987910) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 954857685848326188) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 6124949611188743929864) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 8191102048734865047574) (lf 140202699612367) (lf 140202699612367)) (lf 3227975)) (node (node (lf 15235113123) (lf 954865381355978810) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 828753600028393480) (lf 125907571875973) (lf 125907571875973)) (node (lf 15973564586) (lf 828753601639006240) (lf 15973564586) (lf 15973564586)) (lf 3441021))) (node (node (node (lf 4899151881) (lf 109960223309896) (lf 4899151881) (lf 4899151881)) (node (lf 3288719399) (lf 15301640278) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 7231844329804901122060) (lf 5436465223) (lf 5436465223)) (node (lf 1007709) (lf 909828290939273254) (lf 1007709) (lf 1007709))) (node (node (lf 10134659219) (lf 1026926274868150296) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1103472079396962336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 8560036929110215540756) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309863) (lf 8191246189211708604484) (lf 3309863) (lf 3309863))) (node (node (lf 6241394701) (lf 9371972904725949218860) (lf 6241394701) (lf 6241394701)) (node (lf 175926223028272) (lf 8781316786604770230280) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 972859988790345750) (lf 1876069) (lf 1876069)) (lf 3375445)) (node (node (lf 125355869642884) (lf 136351925076026) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263121064070) (lf 8560081958509419560968) (lf 113263121064070) (lf 113263121064070)) (node (lf 17114718415) (lf 972878685319921696) (lf 17114718415) (lf 17114718415)) (lf 109955994812427)))) (node (node (node (node (lf 1597573) (lf 11543830572) (lf 1597573) (lf 1597573)) (node (lf 7046832137) (lf 125357211287616) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852041) (lf 891787498379329544) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007267) (lf 7453232293481722200100) (lf 2007267) (lf 2007267))) (node (node (lf 11610988677) (lf 14630469643) (lf 11610988677) (lf 11610988677)) (node (lf 3288719405) (lf 1117018059967348836) (lf 3288719405) (lf 3288719405)) (node (lf 184723389874192) (lf 6124994653782087483412) (lf 184723389874192) (lf 184723389874192)) (node (lf 3187075) (lf 855785096081817648) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 835608) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 1044925281758674980) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 8560181044298291658772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522869) (lf 1044957166320730192) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 8043735279319965663286) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 7305604282303086018568) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 8191102050933888303130) (lf 61029808136231) (lf 61029808136231)) (lf 3506533))) (node (node (node (lf 2483134469) (lf 100064618659894) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 13422608456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044953874296258756) (lf 6051198665889813790732) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8121147479) (lf 101166076264484) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 1144039658134208523) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 1103463281961631756) (lf 3959873587) (lf 3959873587)) (node (lf 12544200349672429731908) (lf 693635711844433940) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3244301) (lf 1044939579503476798) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 105564659515436) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705591) (lf 134704671424600) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241869909) (lf 8560009908611962896406) (lf 6241869909) (lf 6241869909)) (lf 3375425)) (node (node (lf 2885984291) (lf 1144014369366786102) (lf 2885984291) (lf 2885984291)) (node (lf 11953940559313576148996) (lf 6493992579054663139336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757368004680) (lf 1044919782925271066) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375481))) (node (node (node (lf 73735) (lf 1144016569262653498) (lf 73735) (lf 73735)) (node (lf 103915460059277) (lf 9150566961834990714964) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832722117) (lf 6125012663782550487052) (lf 14832722117) (lf 14832722117)) (node (lf 136905775456473) (lf 8560262117887677497380) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5436088337) (lf 12214255640) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 1103489670777962516) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775721031) (lf 738671708118220820) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490073) (lf 122058139484240) (lf 3490073) (lf 3490073))) (node (node (lf 120409073901723) (lf 11543429164) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866543) (lf 6051198663690790535176) (lf 140200551866543) (lf 140200551866543)) (node (lf 139652943790238) (lf 8560081966206000955414) (lf 139652943790238) (lf 139652943790238)) (lf 3457353)) (node (node (lf 368677) (lf 9150539925943575281722) (lf 368677) (lf 368677)) (node (lf 125908377182341) (lf 7453232278088559411208) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 8191102054232423186464) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 981901273039798283) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 125351171489878) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 6125057699778824273932) (lf 6375989323) (lf 6375989323)) (node (lf 2007229) (lf 1044936279760633894) (lf 2007229) (lf 2007229))) (node (node (lf 10403111059) (lf 1026930672914726936) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 134700912476192) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882073) (lf 792714903646765076) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522857) (lf 972885277557784644) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 837769592020877366) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 6124994647185017716744) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134568226422340206628) (lf 8560262110191096102934) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3539285)) (node (node (lf 6912663591) (lf 1144016568390041658) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964805) (lf 909828288926007304) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973810352) (lf 7305793446681575456800) (lf 15973810352) (lf 15973810352)) (lf 119856096296984))))))
set_option maxRecDepth 524288 in
private def p30816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158a380c701045d1b2e033804d00fd02be36580ae9fdf01240338feea13b01347a5509b809a3df284cc43500fd01ee012801d00f5402e8058098a12f04d400d8fcc810b013c04250958ea61ac2353c05f011e1a9c83b50938122025c2365091873e113a3b2c7cf0ec9423e04a82890199423615780cca11703b40d8508988ee125a801c0af200604b2843c06b05160332842c415092d420e0c5808b01ea0b6480b5081851a180283fc037013141f63c987ad0bd141ee1458600a0ef11d402f839f20ed41e602f907788120fba367c6cf015d41d63438344a0e71344287507180be05140964fd5818e03047ea506f8d6a1dc2362c6c5015d1ed63ea87b50c353fce15683928e6f1eac39b41ad815e3fcc0d6506d84820aca7fbc015015e3fdc35047058f261c12835c0f720d104e60348138a0d301a40d28136a0c701a407b90628e9f1ef43a7506783de07cc0e4826ca0cb01a4831c197026d1d7639e875ca017402c057506180a6097482fc1c903d91b1e36380aea0bb0e34184505b851e17f282cc0e70565415e156826c9ffb071c7fe5055838e414e145820580d60812828c6550611413e35a86be84570c341154fdb80d63f6a826c08d0455412e11086fd0f8d4126151837a8de30cec1bb46d18da21f3437881ac8e5b1f54396504785723f02822c2ad03d9410e3ba873d0d85410602b8118a07f11ec24e503d81ce098c1594fed8122039c1318feca0771f0c3a142038516080a81cc659206f19ec3e087d50fa540d638d86fd8f621bf2819c0b50182401a818c06901ee04e2355c6ab0ef93f6e1458fdaa05f18ec32c502d8fc21e2e3ea878aa057190432c82db042a0dda3e1c7c50f851b3636680ae8ef31f543bc502985720b42395c3770d5f1abc395502785720b3a812c19f06e1408e15f833f0621408607290008fbb1f7c3ee8fc2a03f0ae4188872b0fbe1efc32c500981c640227f0c0b501763f827f3c06903463f9a80ac2b92029407614e86008e0302bc7fb87009ef701347bd501b8382167c10046f38f7a1bca80cc1a305ca04ea35ac7bd0d6904ee034813aa02f01840579003026540561678fa90621404e3ef872aa0230b3c807cfbf0cb101f6025807c8d7b1f3c35e47d18c3619ec3e887b2a01b1f3c380500b8d8a1f3435d50098122012405046a78eba02bc35386ce8d931b2405747578f7a1d5a37bc6f70f261d6a803c04b00f5401680180ae8e271c4c05746d58f7a1b52801c6d50f7a1b22389c6cb1ece04aa352c6a50e2540060488fe09fff1f343684fe3815e3f8c3584ffd852e01ac17182029ff7079453b4ff9831204aa371c7cf0dc51d4e3e687528d3f02bc34f86c49fef1f3c3634ff5870a0db27f9cfe30de13fc605a82b29fdf038c03d4fed80a6028237ac0f702691b5e36b87ab0de93fae36887cd0d613fa635286f69fcf0b9409a41f78dee02bc35286cc83df07bc00e81f682cf024c0b34fe5887202020b4c09301fe05a27f1c7cd0d893f8602880a09fbf02d47eec0b706e13f6e0e382028103019c0404fd989a204727ebc06b052e3f560e382049fa73ccc32b4fd180da0e841fa4fcf803e00cc0f64fcd81d201ea79ac09302d10dae31d8f3486d30dac06383689f9703241b647298c6e0f3c2a484d48d5b1ab43944fa99f521caa7e4c1d103a618c27e3c4c10efa196c355c6ab0f913f1631e85b10cad3f0e31d8fac9f333e643954fc185a23efe3e087178faa1c5a354c7c30d521d0c1bb4fbd853a0dda34fc69f1f771db424c4fb98c920fa42764fb7834e0db47dac0cb0ac13ece328863305fe19aa7d8cf6100691abe357873e8d1b191c34647218fbe1c827d7c5c70bf93eb6337868c8e331c641bc86a90e853eae3ee8fa98fbe1c527d3c2d11ec719ec7b187189f4b151c34147b782520b723c4c7b70c351dee3e2877a8dd31e243ef86e89f47193c34b46df8d561b7a7d0c07709fa2e2a7cfc78f0f2e1cc27cec7771f371f7c3c44f998fbe1efa7cbc6330b8e199a7cac51f0c361e343e287b69f271ddc3c0c7df0f013e463768f8f8f8a1c627c6c2b1055203327c5c12909dd3e26149823e895b12942568f87877a00543a587cd0d393e162a3845908cd163e31a858e9f0713d47c0c4a3097d3dfe1a683269efb019c075807a9ef7019c21e80809ef303ec08c4f7781ee04627bacf75185a101c6104f759ed230c42058c1e9ee7046401781f29ee30cc41954f6f816a02e42ae4f6d86661a0a7b5c0b9019206c27b4c41d080a30921f9c06d07e501f603380e900f93d9e3d586d69ecb19ec3cd8f638f8a1f5a7b0c1cb039a18c27afc06d09120fca7aec64f0ab53d6e33285169eb3065c0d74f578bfa18141478f55892603327a9c0fd09713d460cd855c9e9f11d424d4f4d81d2065c0d84f4b81d23d26033807a9e8f03a4033843900f906e605980c1036906ce0dc80b5036519b6319866c9e8b18cc327866a9e87031c0da4f4180ce03ac03f4f3f80ce10ec03f4f3d892e1d4c3e6876c8abf066c0d8455b8abe03242ad4f3b8cf60ddc3e987d50e811f463ef87d09e73073c11f4f378cb215fc3e087998faa1e62127c24f0cf61c343d887d89e6b19643458f338f7e3cc63ef87dc9e5f18fc27f865a9e5b041c0b24f2b8c82196a794c4b1096600d2793c60d059d3c9633982bf06720c3a791c1cf0522082a790c1ff0441) (ReplayFast.packedGroup 6 0x468e28d844e9adf107c20a8d6ea343015c08e519f851a0d9a8cec28d0565466e04a82930199466614b820aa32f03cc07a8c3aa007018480151958b1a07ca8c9c2ab066602741365191890a16641f7518f833a03fc09e500583064014098518d833e0c841498366a3173e3c3a15189868e0b0419251878ace15fa8c2c4df0981048607c81628237048400d811aa3070f3c26e51818c56163a8bfc4af09a945f62e08666a2f7199c3128590a2f317048a25177856e1c7c16751758a8a12bc26b51738a9a14928b8c4af09b50c4e19d8312a2df170c2c7516d856e0cf416e516b87b21652397c72f1f1e40a28b4c61905a1459e11c8f709f8f13dc7e351658ada174a8b1c337064d45862a384590a65457e1ea858ea2bb15c401a515b8bbe17f28acc77b0981455e31d865aa2ab0a4c1b651538ae215bc01a5151895e14ca846c2a72119453e1988682a29b150429151338a7e44ca8a5c5f5019940ee81d8378a293045c0be5147847217528a2c56d0b21450e81b8656a28308e4192513f855a180289ec5ed0d2d0c5615c8314a277142c7cb513983c2094289bd0370cb544d632d87c10ef2045c2605133894a148a812c29306424092898c09101ca0332897c01b03d944b62a38538a2570e8421583f2868b0c341a2512980ae07ca893c6bd0ea9449631a81f2a12b09e41ba86cd0e720d0a758c03d08060fbc757d09500f13aae7578eb108323aaa757c403081a3aba891c52f1e5944862cc85e4a23f03ac79fc04f1e7d44760c782d90255446e0ca8162a23303540208098a22f058c0b381070a6544560d18136a17315d485c51138a321572888c03107f1443e07681aea21b0eb41d586308e03023413f830d0e01442e1c586828f131e243c6851ca21317cc34a510781da408a7bbc0511eed4416219807ea20703b41c281b4a20311e4362500181ce400287fc02f023143f61c38682a1f7107c87cc07921ef1ae43ba849c9fcf3f9c00d8f48a1eb15b42c750f38bda175a850c069214143be07690ee8d831c1436087b0a1e3069c1b350ef870a408a876c2650d050d2e1a580cc9eab069c7aa50eb87360fb2874c5ef0199439e83883e0a1cb123c1fc4f5585363d52871c48f07ed43862b685d8a1bf0e8424783f2a1bb0ae4187449f8eea127a86dc54909ad4366167871721af1d041bb50d5885a0fca869c6330d0543462748132a19f0e841fc50cd804a07b2865c5490d0543267b081f4a18f1244862c3a107e540fe06c841f207d430e0268f48a183167485fc39b07dd42963a3867aa1331a4c14d836ea1233d942c150858b1a0f82841c1a3027541fe2c681eea0f30e841f05071874e0e943185033831a1b12811c199035d407e16d901b8e421c5280ac04b1e91402e07b9033026d401e07b81369ff310c41fb4f75828a3fe239ac3fb0a290bee806873485e70bcc31482fa8def1bdc1f74f738112402a256c641203d12ae25584ac8d4f11f4353422b811a08aa7b4c0db21091f7e23c849c8fb7023c84847d98506420a3ebc06520350dae337836a8fab16a47ba47d380ae3dca3e7c18321491f3603690988f8b060c83847bd88ee41e23d8c08920fd1ebe33990148f5b19cc811468d8cde1a323d5c41f1ed101e602f80788a4b19c429245218ce2148228ec6710a3902660448098845b0234116415d811605721f7c06507dd112e047844a87db01941f643f180ca0fc2100c063040104ce0308132825b0184096412f80c204ba098c061026104ae030812a889b023c226422f811a08ba227c08f089d1a263378688861f19cc18745238ce2148a28fc6710a3d0c563398314862719cc18943118ce60c42345c66f0d151e6e03490068f131f143c447258f8a1c923cbc7c50f351d8e3ea87d28e131f5438446eb8faa1baa00ac7bd00291b163e686c48d3b1f3434e47498f9a1d8a3a3c7490e8d1cce3a487328e3f1d2438f47118e921c4237fc7490dfd1b863a486e08f1f1e5c3c7477d8f2e1df23b0c7970ec11bbe3cb86ee8f4f1ec43d3475f8f621d7a3cec7b10f391a8e3ef86a28f471f7c3d1473d8e7a1eba3cac73d0f291dd639e87748ea31cf43a847938f261eb23d4c7930f511e1e3d587868d431f3c350474d8f9e1d3233dc7db0cf51f4e3e9867a8f771f6433d47b98fae19ea30dc7bb0c351ece3dc861a8d471ecc30d40158d460052350c6a100291a7634e8014a17b0c340c5827f06853fe607a80611ff1080e03582029f1302547c450bb80ae3de22c8c6350b21082e035820a840f01ac103420980d6082211fc095047d3ce604a8f388ccf18cc33344d78c6e135a09ec0690279020e033808281430244050413780d204da2cbc6350b2d164e31a85928b2b18d42ca44dd8c6e137226cc63709b1135631b84d489b718dc26d407f80ce01fa334c6330cd119ae319866a9e5b024c7964165812605920b1c09302c50fd603683f487ef01b41fb4f5f87523d7a7a0c04d1e813d1e0278f469e4701ac7914fcd80d23f3237ac0690de942e62b98034a16f1c6c386c7b10e1942d61998268a167065c09d413580d2065c09a509780d2065c84b4fcd80923f32152c375054942c63b6849a87f301b41fc50af8cca1452856c19b0ac142ae7b58560a15317b434d47398f261ce2853c681071d1dae39e876aa14b03cc09f812aa1470a6410250a1832e033284fc0b50172)) (q (ReplayFast.packedGroup 6 0x6c291bcc051ad20504687523580d601a40338023002e2f946ab8141023a33d2919c06d1da948b63288668a4430cc429e8682a43b0ddc90bc7470fc92fde1068bf69d271c5c1684e17828a052c6564bf3a42e199470b921d05fe2fcc9164e6b825221ba710c1b107252fce0358067002e009471081ed1cd630c45f08215055a2fca735c06b00d201dc415887703fe3a4c6a9821f028a39ac1c69220a45b01ac3fa87eb245a48bc749923183fe202290ed21d10ca06ac400522f80da01ac20782171d1548b6036806b00ce307c6188be10b3a2022915c215177d487606080b3036e488270bd2170cca142c90e4ddf80d6019c6ef8bb7042e385a914c2550565489e0358067244b334c662821716b9340e6818b63042e33a2911d1df2051487606080b30046005c90e82ff036e0474910888100d2019c4008113195a05145b7522180d6019c5d98ddb042e384290ece210c0a411600b8025208a0c02710c06b00ce48749108e21042e2f2a910c06b00ce084410e8be0a43b01ac0338c311d26083c72d52178c9e19a42e3864f0cd2170406080b300da3b4490e81b7242e487e40487f507d21ff290ec067180201ac73c8017004a084c1078ea51c7e0ab40f8521b8426083c716521983fe21da90bc06900ce359460081451be921d60ed81e50b2e21d290ac06d00ce2ff41078e3ca427005c01281f2a42317040f9520f80d601a41a982f2a41b10f4041520b9e92007410552098d6e1d6420483ed000a01e2903c331064d48160ce8136a4070e6c1ff83eca3e701248f94fe5809e3f92900c01f004e00b40198f2909b137ae24883f29bc337ac1098de0a3ff032405c81b6a3fb194c34b51fb8a5e3cd23b4c44b0bca1e4c3b451f98a36057283ac193050e41d28fbc0e5014147d613e8200a3e7038c03f51f1845a1c1c39e85e4909b21342f243df87be015c2ca5189865e46228f7c10f022e24227cac06b040a00ac066457d8f821e642be46e98a8219c415f81591f2905ee374817aa3db0cbc34151eb809602028f1c50b0e51182e305860d23c547a632983530d31479e0cc919aa3b3116423743d78ada08cc2ea43c7878e0f5c01a4d318bba0784151825290af0cf41bc46ff8f421bfc110483b9736091e1238856903316342354383812e025440c411182224792123c247070622d2234c1e10b090e0e448846910760e0c8ec8093100a04a4698815911412076015820a88d30e0c41a881d0cd219ac2a380970122479c21b8468a3cf025c048802d003217041f0846e996f171c334481d817e02ec04b80930c4e193c2b0853a8fa3171c2874247848e20ea16ec1e705a5091e8ec838305ba1f4441a88a1017a024404a802b012615040ac82bf0ce6368c6318d31048e19ec399831105b2082c6cc47d1a1260b7429e82bf0c8219cc04b8095110a151c45084a521c2176445485650bba1f4240cc6250bb11a6e2ae869a9023177c34547e987a2163a16ed1d910221fa416e4817999232dc0b68c468fd320441c191d9106a207404987e902b234c4094881885bb1fa415f8029003202540498817023a044c16887150e420b7440c51dd85a2415e38f87cb0cb53e4e0488019012a00ac0f9826e994f024404a826c994315fc64dc79d0e352e6e199905691170adc08782d090fb0adc168484d8f261b32425ccc302da30fa418c1e71e6d1ffe31a86828fdf1f0438b90268f6f12942604383817a00ac10591d90f6e20c41c1810f0fdd0e0e41a8029003204640588f490176043c3f887ff02b221341c1884b0362475a426c0931a5e07fc405484b85b2083c3d743838122024c5ca8b5305b205cc5cd838317210b7615f82dc90631edc41a80290032046405e802b0416476441d883123ce1fc241ac097012615148ee4831907600a400c8119017a00ac10580b11e9247640488093106221340948c9f16b2222c109838d194520c641d8029003204648ec8091012a024c425812911211ede3fd87b710521fbc41882b905a21c743be854323ca20d2425cca111160e0c65347fb821e045c3fd47b78f6e00a400c811923b2025404987fb10960afc16887150e4221f416ec64d0252328416e47b790ae00a400c8119017a00ac10591d91f261eda445cc9b187205b464e47b7a3ce0afc04a809305a21c543db8ca102520b64445815919693286650830d19351ede15f872120260c440ac888b0c9a1eda8f3c2bf01261ffc16881590e2a326c65a901305b20c427c9c0970126151c29b85390a9612844028f931121479625184f909813e4e2a1864d025213e408884ef1f2613028f1c4c123c30b448efc71f0efd47762578538a3b7024404a826ea3b302ec014813ca3af02440498d85196a05cc62f51d584de474e00c802b03e51ab63568658a0af024404a9056a3a3025c04a90f28d5b1ab43e5504f806e01e482787b098d705cc0b58c6aa2b345643dc51cf8d020e5a8e6c5ed0c0131f60b88c7ca3970a448e4c1cf0409471e0ea81d70c6147160e38204a1ab0e8486a51c38b3e0fc28e0c0f5200546fe047847f0d8946f610f8e7ea377036406d8e34a373067c1908162a36f190c34551b581da066406651b381da066c06651b19d8e105476e51af89220fda8d6c28904aa46ae0e4823e8fbb1f743df51a9a3360334049832a9d5f3abc1f651a798a6052461c502da05a147a8d2c3010cd5) (ReplayFast.packedGroup 6 0x304059806711261fac3e888610cca21d41fd882d036e20cc20483fd17f613443f3921e90671994036806b1cea17049099214905b0fec0368067004e005c416883317f920b61fd8067004e005c20483fd105934d63fa8bfc90ef1c648144875a4ae218606087d1016620040db87eb00d6350443b8d35028a05046af850b10c2489c268887505aa1c5c3a0837b053a087c6f04d5f9a6a200443b8141028a03043e880b3036e008c00b811d244d34d643b8d4101821f440598801036e1fac03580691abe34fc10b8d349abf01ac0348023002e21cc0a5850b023a32c410b8c9e90ef350440087eb00d2019c011801710ee21cc285811d1abd21de6a080c10fa202cc40081b70fd639ac0338bb900da2ec40358bab0b3a008c00b88770a16222408e8113244d39ae6a088010fd601b403580670046005c439813f0a1604745ba8b6116d616744554d419a8220026eec06d00d2019c5c78407170d350603b888d1a8222aa6bec06d00ce2ee42038bb09a8301b40338d409ac701dc6a0c5b507d230925b4c64f0cd11f463e8880096cf07941674897807a01e41df874d0d6511a62ee846890df128c7dc483f86660ab41cb4833881210542e083e11d8120b69298bfa905701b44158409082a3452415c06d00ce2dac1fe8b688fcf01a4033923a8fa31f443f587e70cca20ac9078893018a0304285856110e648cc0338409180920ae3f587e70cca224c3e8882b105a102420a806d00d2358c760814109a23422416c7eb0fa2142c439482b8fd61f9c332806b00ce2f5c3f587d10a161f9c419882b105a21ba419c7eb0fce19940368067112e20b441f83e917f920b609487eb0cca01a40338b828fa31f9c3e887ea8feb102420a8ec08fcf1fac449806b00d2008c00b88070fea142c419811d105a2d9c6a0821f0fce35626a0c06b00d2350464f8d4d02960e3469a4d4180d605140a09227071a33a25b3c06b00ce008c00b811d021e2d82416c8070fd61fd42858893106620b46a082150046005c08e806d00ce35f40878b6316d60e042ce8b6705b220fa6bec023002e047403480671abf043c5ac4d4180d2019c3f38b8e905b008c00b811d00d2085c10987e71abe32c41c6814b1a7d1f9e0118017023a01b4033882d0fce347c0a08c24905b01ac0338cf702822f9a3f3c4770046005c08e806700ba225c0948127024a1f9c416883f022607f40fd83eb16ea036c0388ff6906719a49209233246a22ac2ce8ee8900f194417f86688feb224c3fa880700ce3504203806b08122f9c6be81ff07d220ca6bec06900ce2e3c0358be7107e0b64302838118213506036806b00ce01dc5ee8c25042208545e3904517dd201e44980670cd249049198409080e30da3fac82b00d2019c735806b2432353c6ac8b7f043e08746a690451a811fae036806900ce490c92a92111f661fac22286670fea20ac920886f025235f23f5d2550fd61fd42e08ddc8fd748447d992430b8a37743f588069bbb484492c924300d6005c012923f03e649446ee924d1c454946107821324a20e3471b524582261312908d21124860c049225211a4b2495492186510cce48442e387f4a423030405981b7002e00946ee820f2422494292cd2552486019c61992410cce495e2e38872a4ab490c44992572482199c036806b002e009492c840924aa3a3292cc06700da308444683e91155495e03680671866102478852558b82083c0f98e50a1b30adc86c52538b820f82924c4e31a813ac61cd8eb0a48701b403392470b8e11128bec06d00d6019c5ee8e1d9c3a08647344d79841a083c5fa4b8d99360b3a449cd79171a224c924924100ce30b400b802522fa083c33392111cad45f68be8806912735e49208b8d22fa224c06080b3036e35e45c68067002e00940f99243249249441078c2ca4a301a40338d49179a05146e6524f8426053c66b524b9702050c5b15249a4823e5c9235243802e00940f98ddd249607944524ddd80d601a40338be31aaa05146ee48939af249049218b8d00d601a40338017004a0bfc333924911262f8c6aa85c103e6201c71181451bba49361c682191cd9201e0358017004a07cc40381e51c45492e035806900ce492a449c06d00d601a400b8025248e17140f98893249a201c0f28d4109c63872926c017004a07cc0358069106e229409481e51a81224e00b802503e601ac03480670ffa224c0f2924b977605246a05249a4860bfc91852479002223427e8872a483031406092409af32e3478d8069248e35e2918c83703fe22aa3f5d2310fd5491e036888d09c63c2a921cb8d00ce490c6028b8d248601a4036806b1dc63b546b48e7d081a138c4378f970ca2225e44b81ff1065490e06280c1248548fe06280c100d248fc9228149248635a2922c0c501823b8c921c66b2483193c2b0523f818a0304033866b0c9e15846024bf39806051c5c14b8d818a03045f98561171948ee6ef923b16ca01a4033923d827e2e0a91dc0691bbe019c5d74ddf9bbe05140a58ca49bbf33240a08d368267080436b81329b032e2409f8b6e9aaf008c00b811c971b200491d86650046005c91c8d5702322e326abc06b00d2377c6c08d56a47720040349239247635a46fcc1451bf148ee0338c049bbf05146ef4b8d80d2019c5c6923b176d36060348d80a47704fc5b94d81842e360291cc0c10166))) (q (q (ReplayFast.packedGroup 6 0x103c0e28d7b1aa637841078d46901305cc62d402780d2009c57647359aae05ac5bc41c580d22e1420184091ad9031606281b9038a01740a083fb101110a62a484da838b10a4062887503721cd403381c49013226c28a41c58cca0712214c0c509e621d402e83b1105622242d48665085204fc406923b242510a606288751112199402e882b247234542d483b109e62db4214875f0f8e20225b6c1b924722db26bec53f094a12fa68ac06702822eca444c82b018a21d40dc805d1b9635f41fd802702822224266868300ce34545d9488980d6019c6f188890b3a2f82444c1131111378e0338c309bb30e04302489b91361f426e5c05d027e35f60dc83fb243d35063448f330cb520ae02e882b037210241fd80c510ea48e48578d7c9a7314c40b24d29830603748014d1983da1652636c6370c6614325c1c5e9070234625b6c4030812103c036806b247e376c7088de1041e372a3fec17302d631b2062c1b916da102420684031dfe01ac748925300ba042c1fd80c501821ff42748f1b0aba45d4735820f1cad1ff602e8b6d02821ff25b6c05d16da06e40a1923496db2004033805d027e48e45da487590ea043c02e487580ce21d40348b830372226c43a806703723004203806b17ae01a460287d1116234a441b82f3066e2db2694c7d11162019c6028069170601ac5eb82d917f22db63ee88b70d2630242cf88aa90eb06e4207840900da01ac8238e791dc2083c6f08e3e8db30644360c4e9025906e6036887503721b043fa8ed08d8321d403681b90d823b5c2108ed08d8301b40dc887500d639d400b8025041e465471e41b990ea1b040dc86d916da37846944c79832204aa5b6c1b900da01ac5b68e8f04263aca5b6c421245d1b6643a806d15fa21d41fd806d215e1b6257ecafd082a106c7864afd9de6108477c46d98db2107c20c8ef28db33bd420a8f0883730e340dc46c190ea01740368fd91be245f46f486c100da2bf45b684651bfe105470346c180da31e40348d3901e601ac6ec810b1a82030c06080b30046362c0b1830b209a37ec0c7828305b2447436c820f0e7237241a183730566090412a86c11bc5413601180c102c60c2c06180b300da0e048dc8de320da1b06035806d1bb2070413e80d10d8241328bec8751fb201b403582131bb143b62328682a19b151c2364da9842636a27ecc87500ba052c4004fc582e601726abc0c10166008c00b9247014134a6926806d22fa34861078e309a3b005c8664d198d0a0dba68ac389037121d643a805c9957163c3b0c62b09b5109632b8761084921d6033806d00d22e1c4159239176120ae09f8800838b2ddc60e83fd186101760e2805d10ea20aa5c2c06900ce2e141fe8b8896ef101c7e2482b80ce20ac5b741c596ee10540e2806d10ea346a654c24901312dde0e2805d00da21d468a41c580ee2ddc02e8403038a226e27487fc8aa315443ca86da838b01a443a8ca880bb347401180171fb207145bb8cab090649741fd80271a3a01ac034889b081e349c6568cf103220174628846516da084c67f4b6d818602cc87e90ed056501761fd8027006e03445b68cff1a3243f40358cf1018602cc02e82b30bf6090469482851ee534662668f5a96db01ac1098cf09137019c5b741c59956102492e840700ce34745bb806916b213a4241806716ea0714332806916b2064402e889b16ba037c24d876d237e1b145b6808908c22d3a44dc4f303521ff444d81550dc21f2c32e4cab96ee01b46ab8cab1a3533f62668682995701b40338b6b0842347c67e80691956064423c80db00ba34648584cfd80d601b46778277050a33f42fd8d209a3301b4044808f189a118468c4d579aae347292fc71f05a9497668e925d1aae342a92ed25d00ce34742048d5716c9497668e806d1aae342292dd25b17fa1064760525b881a0ffc5fd52598c7e196a919cfc10cb1347643a806d2466496468e841f1a35496620684091a4548ce036806724662daa92bc4091db9495620f8ed0a4a701b403392510faa494c2028c30a4a31034928525380da019c3ea8c34a4a310242078f1c8b0b326c2c2524d853a084c8be47dd8fba40ba923c33102c5490e3278666a483403c43e4027804e005c31b863507c142c636290b08f6f14fc3db4b7790ea2dda82bd057205148fe6ff84091c01355e2688d569bdf1f0438b887c999b333420f84211e25333678484231e192dde5bb806d00ce48ec5b54cbb997633340b68c4c96ef2ddc204840f1a4e2ddc20184091bde345a91dc077100137be6f78de119bd2dde03383fb0fa2491c28a8b70838b019c0358b61050a09dc5bb85fb16c5070e0e281c30d4548d627187fca4672dc42028b6ea4331d643ab8f670d92002409652158e361bf41114fc58802305a404c80d1f8a20225fbcbf717cd484e32e84290ec31d843e452118d060e1c184520f8b1a44a28e0c4031e05421638b82d49bdf01ac1078cf09ac335840a28deea08f3b44822c4031d8939ae0138017210937862c692129b1737846c5817118f137860b9816b18cd357e30c860d09d9350603680691a7205046664b9188ca43b25adc63b0d112d5622c85d296a7099415948938312470243ac023002e0462430c7c110671c5c167482d83ca409a3f5d0470cb91f9e3f38b5d169e05b45ad47e78fce2d540b88b908fcf05cc0b58b528fa3) (ReplayFast.packedGroup 6 0x128430c9282a643189c2638666a43b4874345531f83be0b3a98ec54d16b54a0e94184daa4cf499c385531b85820d7419351dd8e2e1e0a89bd1370c0e184c8ee531985da0cb298bd02f262b3cdc3e0861710654c4e3068b8ca623442432e530f8b921812986c5dd01894c2e0f292b0a61312a428e526d821e06ac93653078a9a29ea982c54115154b7616092dd01f20caa909c6370a9247b27c8c62d064905f615b810f1f2205f289bd1370f72183490953038c7a2a6a980c94925ff13ec4af52fd8f82043c3758178a5f7328416a52f98a8a12bc02d92f780ae136a8b1cfc302ae458a79dc2a31e754bd65318dfb12a54bce31982c10ca218c2978c4a9129d4bbe2a08a588d531aa432c52ed85820cb286cc33d21b14bae2548a54a5d317743b14a75894629d2973c05b07c14b962a68a76a5c713dc53e52e18bba497a96fc5c70cd94b76160832b253a05928dac0eb236947868f084c4a5b7077c95852d787d216c427d92d6a5b3079c95892cfa59e1c6a96bd2d70cb51e8e3d187bea5af1f1c3d385a0a5ab0adc32586a2a5a716f4518515d8b2e16441ee915ca5a30cdc7de52cba5961e82967c79d1bf54b3664d82d4a0b7416c30252cb8e8e4122964c5c1258f1944962c50f0ccd4b0e27b8501146d3d0e0768f43056521864308f2aa5833e3c3bd9271a4e20b4a95fd1e102214af616a82d10c32183426185790cb14aee31991eca5733e3430052b78c9e1a52951c63d25454ad62ef8600a56716a414e8602a5630adc167525fa4be19ea957c5c10bf90ebe019801f075d4ab614e86049a330cbc1608347064d0ebe1d783a31a314aae08b9274a553326c16952758c1649d2936c33d24d94a9e31e85b324814a5608b860b25294a960f291869eff18a47bf52a38b561962308c71d0e3e1df433d861109854a861ae86530d3145a68b484c2a2b3128c8ac529f887e013c2224e6b9cd61a6294ec2c106b60c9294dc325033e05927b2cf650afd218615b8860a53306ac48e529784ae180294ad1090cb54a4e51e850712394a46064836ea51f0ccc869528d81f20462945c5490c6e453a944c549079e046426d528782b20c52942c19f06d94a0e08582d0a5030adc169527f86122c3293ec647067a1a2a93dc031003e047293cd08d0c013ea67d490dc9f330cec8178f9921b9487e90f87e29f573eac3455277833a03fc0b252758cb649ce3e087170ef246fa938c619098149be430865ca4db1c6443e52098cde4822935c7c10cb149a63328baea4cf3e3c16a52658e2a0b3a7d0c1291f41498e0f29109a10a1f023eac64f22111eae3ea87aa9f3b12948998f9d097d49862a68a78a4bb038434f4fc789463f1a8d8d1b118051e367c7878ca4a7007c0f95251862a3ea4813524d8b821642923c5c70c09030e06180349f8f045c7e3523f87a216527e3c63f1f8d48ee1e984709bdf37bc7954fc1856e045c7e08f2aa47340ec795523587ba07ac2ca522f8b860f44221521f8f8640ba909cf8f05a1482e0ca80cca4131d8c3e0902ea40b28f42d88a92a00b01848024cfd8b3a33f28fdc33b0f5d47e608b82d4a3eb045c26291d9a3be0b528e1c64f0d3106d60ca81b4a37f45a42605037a06e19723b4c4810ed11c060c58700895b19cc2564d5381b6354a062c5ab018946e606d9208a24303a4041434584fe0d12654c48522411a9e06d86a689e318fc278403f807e32a28dac28b24152dde2078b76a2fb06348fc51738a8e4762891c485238543b614691b4a15f12a48b9422b84fe08aa3efc0df0fbd377623e87da8faf0a043eb41d183a237726a3c05b1a8d316e23a8c5aa133068469c489b81ce226a83dc0ff240941b619e868ca09b069c84c4fe781d63f9a3e7c0610f9d411e07587cc8f6303443d84f7f865e3dfa6abc1a11aad3fae0d091229e730a4479c4fd98116023418a4e3389262fc614a80cc97932fc45e482131c652fc6106820f17e13f4e2cf88ac9f8b123c8954f919f220b42735c629064938761a991fc9bf716bc0f085dd230d37a614582089bc700bc00d81f296a7039c5a94de184120a6483d4ddd85c2081a6e5c1c7040d363e7f5807898fb07048fa44f189ee128c27847fd8ffa31f46c74d6d8c9218fc3228aa2999b102457e47d5999a1f523d5cccd18621eac61a4ccda4a233326abc10723f5354e20f84969a8f09542c68d21839207c268ac4af0a6904860d0812099fb18ec7e9868898b70e742274b8986e20dbc197832a970b38741098d2096f303a49064b6d808e104c2bc83be96a315cc22b85d295db08e41344aa98c4a187c3158fc920a5226e12c888980aa028243ac771092d20ae04580f503123fda406c4f909fe299a404c39b08ee010488c8f730d7e049c3ab83ec8e6b3db40d7457d81d648320e2c083010202e40dcc01f07e5031631e85670afa196202ec88109ee2232013c06903720314013805d081a10246bb405d80d2019c5c584051711009e0348067018a21d40dc83fb0e6a009c02e8aa9038a2e246ee8cfd1eb5017620480c1016601a40d88d3a804f1cd406281b900ba2034204802700d22022013c02708ca0712013c3fb0806009c341480d80ba031403480671056019c062806915521cd40dc90ed03891cd691c806900ce03140dc880d0e6a2dea415c17316a11cd603380c500d201747e2873516a12036034806b0812)) (q (ReplayFast.packedGroup 6 0x32c464f8831842e2d6240fc05d116201ac03492311a9e198c6aa405d915618f49c7802710e601742e188a5103e20c443286590f821f1c38b86fd24d6388414e85fb10a620dc0f28f2090a718f442986a89c43450430048b789d21f12429c3371c42214c19d91fd116d4506013887300ba170c452881f271e22ac31e88310cb21f0438b926b0f8e1e9c43285670bbe450491885a2a4d70cc44168852a283177c2f688b706d60cdc19d88531c430b048a04831903e4e3c06080b3055a0ccc41885df24d622dc1b583371c4149ae2f68831a27e207e455802710e601742e188a50ace18f49c7881f0bba20c202ec8ab0c7a4e3c02e926aa7ff0ab430253fd8bda4592062c2ad0bfd0176013887300ba4ff4452405d911a009c43988ab0caa4ffc06283cf00b94ffe013887300da019c22140c58ef2009c43983b1018a19e47c083cf11014ff60368067245d4dde19891408ec31d842ca405d80ba22c21a2c18b06894bbe2a49376a49f150c9774aed86622bb201fc0d3007d45fe2a2917e90130184404471380c21c4a84ac185212948660309218a373083c9274eaf882a00f403c47c5828a46e42048f670f8a00440018eaea7f701347d853f9822e40a281dd03b0cb1452e2f9914aa7ef17cc06653f5851e46ca9f9c35706aa0332995c32f26554d869b092eaa7e3024404b846ea7df024c04b85388fb7146c3ed53ed8c4e18a408440c3817a030a9f5c62d0c4a0bda541c63b1505235e19d88d6a7d308141794a2d8ae207a42c849c1938228b29f3ce71041e2fe29f2c56d0b29397e72f8c35041e3a5a7d5c33b1f56409a91ec2eb0c61377e6ef8baf247a2d929eec2b927b94f8e1f48a84a7c3024c04a832a9d333a64753824319293b3675a8ec90d0e3b329e5c09727954f7e0d383269dcb0c2477253dd86760c429edc0b1017a0aca9ecc5610a6d4f3606593cca7af0a2414785d4a7ab0a2411f53d3809e02029d5c56d0b224eac02d858e9fe3031c7f853d1a76a46729e7c5fb22c94f3605c82b2a6af18b40e59356a25f00bc89753cb874600d269ec9d30a02276a657cd3d19a22dc40a28caea79307fc53253c78bce1cf439d53c5825a002436253c381e604b29e0c2ad04e134f69df8b8b029634f29dfc13f02822ed2994d3291359445617c911505e94e169838a8a8e331c641674d6d98063a9c1098e7a950735b4541516d852e0812500c64722d9224e27488929383280419c89c0a5d70cec1bc4a758ada45942ec81c92761297e22a8466932f4bac53a8a5e931326244cb497b867625ea525c5b314954dbe0ef936e97db2fb49c253bd83be4eee151824c9417077c81349df94160cec4ef53b985f24ede0818630a76b02dc05a836ca767101c2108bfca76317642f8823ea75715b42ec905f0b213cce1618f32921b250c4864beda7562fb2799c2c50069350631d8f32939f18ec6a04997939e0cfc4cb53af9cf639041078c02a75b068c1b653ab843208345eb4ea9980e3aa41098e7ea74f4e9c34553a98a962d6a9d3d27d0676260a9d2d02713c125fe19d833d12fd4e8e5118a090a0228129d0c33b061d23be19c88eea73f29442a68a58a73b246c9cdc54d12252fb6733921b17d9271602c811c931f271419f898e93130cf419d89888e4b1c943f153998ca24e529cbc0fb01fa18c29cac2c505e94e4e0cc836ca43f487c733821717d93ea6813833b1f514e4615c82b713054e3e2d988aaa71b1fbc817470183821c02981c659205e4c0a90fc215043e2f5a81ad035059d2d6e90f8b5a86971a44318434986920d2a97dc1e725f54cf62478444921b4cf4486538b8a02141c481538992a613dc28288cc9287250c28084f71289250e4a784fb1285243652a890d09fa28ca2c2c585059d4a7e222929f1e914c5e0f393169507190c5415387816e02d41b753859782386c1098e2c9f1715347c55383867a0dda7c5c4a91f154e061808668a6ff410c24d5363a6c6094a9bec35f0bea1a5a978c4a525e14bae25292eaa6f729dc27f891ca6f33e341cb5313a62615fa9bbc3cf08cd4dd62a6895ea2c715348b153738792136a2c1c5dd0b05458e3e087bf0f163cc48b1851e8f2f037c34f458383ce1ee43cb8f8f05aa0b3c08586170b06136a9b8c1291a6d4dbe03b8bc0a6db038424c51dd8a0a13dc48944ef85a24774277502d8c8a12a42a6902d1f594dae8e1935f0ab94da62879242a6cf0c045b453658a16199a6aec1411ab9160e1d88582a4cf079c9338250a6c71c443d05361a3160b429afcfa30926470a9aec48b0ab94d6e88683f8a6b3014408e53578b1e016c0f6534fa69e28dc27c88fca6ab17149214f338cb63ccc345469b81960a5434d5353892615729a8c10302714d3e27a850312254d36287866c878f0f1c2c7534b85c60c929a4d3370a7112e6017803309714afe08992bea68f02e42b053458f8e1e9c2d1469d8d3a1d2c1df53438c521a5a9a0c2b70c820b6a7cec2a306ed14fe29f8f9ca67f4cb419252c3a67e4b0c99e533f94a2299c27d8a30a67b290427a8a7aa67718ec320863d137d4ce6245848d256d4cde2458560a66b0c9c194809526594cce049809506514cc62498f50a65f4cbc27f8507146d4cbe47e84fb12254cb616382c900693dfe7bf9322a6570d341c853298952269a993c63f0c82269a992c0cb0ab94c8e1a68698a507) (q (ReplayFast.packedGroup 6 0x7b4423c217043e087470c451f8952147a420d481117a16bc461482985824f82412c85d0b6a48bc4234823812a024c1608f70901705c463947919b1632ea2bcc091012a15e2122d481048915e6198826c848f02f405d824706cd0bee61f85791895091612280b100323d22122c0950126202c411824506ba4bb2122c8231016524c41294950b32167434282d7017a024400c80950056024c2d48b69040a07cc5dd8bd3172a2d5c5f481bf048a1e445ec834505f608aa3c8c68505ca1a4c5bf879117c9209605e8019012a00ac04985a91176230c42e880710d608140f981e5204e2e4c5de8bbb0e2e0c3410a90d69047202c05e80bb0b52208c41288c3118a2174403836d10d60cec05e8019005608140f98bd904222f0a412c8231016524c2d4859d0b5e02f405d802b117a230442d880706da21a419d820517b1208e4059493017a006404a802b01260b047b881f5104a16742d7882303be08145dd4825803200ac04a809305823dc40fa9189017a02c445d882503ce0814159922b1775202ea4980bb0052006401591d110521674420880b027a07cc44c812904222df2414c0bd0056082c05d809501262f4c5ca949f0c5a2e245ec9499065a0c344218829067a217a44cc59d11311e460498b950312025c5ef839f08fa13a428d855528a21e42a4fc097012a1762a4ec75707dd526e3ae942ca93320eca4bc09501260cbc19454958b5e22f2a49c0bd003200ac1028bdd042207cc5e35215a42a0b4a8c1c50b2305524634083d10b8611c42cb8fed0c0944262dc81e5221240ba94bc5ed252e22aaa47cf5f08d90b2e019803105951d862a483d90ec152362a189daa91700c425a941da25a5074299548986620964146832b033e0332a43c679290b16e4a1e54838a82285a99ac03502c24cd2a40c095012e4382a3fc57103d245aa086c2bd021a0b42554d1cb155217525a4cabd16922d32a3ec409162d51ee2a59160a8f318dc46dc11711b551de22985d2969310245a4547588122d1a419c8330c2e16027a8c5311ea151ce33e8470966b036c06c8b34825f03cc09754718c82403c958546f83ca077c4b5546d8c2e0b3aa35c6350c6e079453154418bba5102a34c2392311519e95a8688a8ab043ca2a5465822e28c2a31c09d04e151860c793c2a8bf036c757545d8c8240eaa2dc11714cd51662808a62a0f318d431b90789eaf03247ab54578a0a247aa2ac63728a7045c48154518eca113a68ac0451a294e769ce892283e308e411e81f0a89f07949c6544d8bda17f2a25d407289337a42ff5447832a422a7bfc19b032a3dfaa22c2f505f2068c9dc8136a8870d341c74121a25a0484299544183ce4c52a1fcbcb081a393aa1ec1e5262950ee07481b0a87315241ec84d4a7eb124c9fa53df83424f7a400c1ff10012fdea1c8bf717a150e6a1c8213041e38e2a1cce27043239baa1bc0d901ba03845d953178c76177498b54358c6e151434154338d0209b2a18c1e5127550ae02c84d4861f0cfc15f830e98eb08e419483250c5a041484c85d8945728aca158c74a85f03e407e8534945705cc63a49cd82e605ac62f49959456273419f8994a85b061406f86ce8e573c9419c872a9b134fcc34c4cd18a921372665d21710ad31de2a1876298cb31940b8816b18ed319663281731b1132d665a8c40998b314c660816d19a132e665c816d199532d665a816d198931d663a816b18c550ae0b88d86926307940ef8930903b20740665429807601e25f9cbf302a205146b3488da85205444465429979a051c5be5427841208141748fc881eb03d40965425a72e0462894cf612251471e8e3823ea84714640b25421a38e3e221bec37d0d0506b613c81aca83f00dc03c4311857e0c42a0ec1a102c5506e0d2813a98c302340458c60992f11ec2428c968da3060ca0c86d10255506609f8c46a5534aa423447518ea21b0aa0bd0d10412040c063813ca82b0824063813aa827012c08e5411827604e405a801b00fd503e24483a907f1503651281ab1245502e20284968bd7121c2f5540988b244b2a03c29904113a4e0898e92a62b4c54989c60926254c5698a8658a4eb045c2a192748d571aac92c540588ea1262a01c05b03e950062a48470a71f177c89f526b8e3e409a918c5410ec53fce1998ff2a44f016c9e551418b3e166c76b4ff583323fd2868cfc9040d415e0e883f926b600cc17482069e43064427093c29c43120c9014df988ee138c9014d6988fa0e7c1f641d7847e075c2e94d5181fe42621bfc37f0d0535260c890d09a2b0e6c1ff8cfd897a0ef2651c14b028a328a458c56d0ba922ae2f685d4914b151468a45a783fe169a446c1451a91220639188738e2e222a432c63f20ad1f3e06b87cf0072363a429cd691bf2301241bc5fb088520c608b887c903f0ae41884801857e0b6a3e8c59f19f903061ea916e8167150c262406b828204fc5dc40698ce60ae4351405d97ae167c5fe4027886e136a00bc0c1016601ac0348023002e017445887d1004e21cc2e3888d103e201c328913b100206dc440811d0226489c41b8831193d20de036806709d205145b5483180d2019c4188cb0903f20dc02e88b1004e21cc44687d100da01ac03488010252214c89d9231103e137c6a8485380ba22c40138873111a20dc40081290b8e01ac03480670046005c440811d0226) (ReplayFast.packedGroup 6 0xa048f84d5185c6311a69bc42f010932ee16b8c43231a30ea659c20d187e31442cf848501c2329c62b8213169e3dec84e8c53187a2b7c20287710eae0fbc1f8839f1966137c6278cbb18a9340e23d8c509997085462b4cc59ebe313a65dc183030230ec6a88c389967003413d80e108ee019434f4ca9a396310a653c27b01c211dc0328407043e085410d8b4f188e310461f909d1ffa30f46248185194e4644006869e994f09ec3ad87931951328e3ab877126d9327623b8c50992f05fc09d46f78dee315c3ebc211213630fa37bc87107f6447c6258435189a325c2cf839b0dee447c62580eb011a0a14031859f0fae12141cd82d7212e30f46238fe71892020c1fd83ef293631425f2c72f103d28ae2168dea93ff3e748c5931e932b452c3004987930e30642048efe930f0ff42018c2c902f28ac40b48f9932a27fc19c89be91df265419e833b130d238e46288ef11f1231646288e2938337dc5d781491a6d26264c489c0937b3cac4de4bbd93260cfc4e54b3b8292053c0a88c9c942b0cc450a490f822e243a465c10f022e232a57fcd6117f52bee2e485fc95e73fbc238402595e600941568afb17852bce59d82ad15e618dca098afe967b1244851803307f12bfe319830921362fdc59f8be516192bee33e8fef1fca11c2098c18309c604c2579c025055a2f0a56fc47728152b360798712804b18cc156830900492b0ea3a8b4a804b2b0c0128b3b0c6e0ab49ac8bf717ca2cfc563c6330c6e1442561c6330c6e0abc15683091586046c5fb4ac3958e05cc0b88af9036a2bca012ccc519962b0c66282ad159a2b7c6628ccb0c6a474c0128b3b0cfa0abc15382ad048211c406d86330c6e413c3d886c3061227145fb877502821264575847321412b7e1568ade95ef03448274adf8c660c2459e4acd8c660c245634acb873a2b26a028ac58ede098e3b2844a804b0a9c156802501ae034457b903d15890096659802507f62b241318b1516322efca3e4ac987f619f45618b19081211b47af8b1695870fec33e8bbd08e1009659d82a7055a09040128b1915fe40f4653904f159500966598b3b0c6e0ab46628cbb004a2bec564817323422b7a012c633055a328c31a805b03e6009431b8b3b055a090465391a1209e2afc01c80790d721dd4566816b158531c616b87d6959b1f7c24c8acd08e606846384ccb855a32ea663c47521ed32ce6598cc5855a098c65dc63324fd32ce1d89472994f18dc0a591a117ed328e1848af898e318d433f82af211a423c04891d496772cec5ecc63702352cee0118029005e187431186330c420abc15382ad06122fdc6518ca702122bac5ec80cd033e0bdc59d820b28f20b645924bd999462f641568633061218d46f18b0d167a036c6388c73043a2d02653c633055a0c245fb80ff1966065c6534cb395e605ac57c4ca7855a0abc0d74ca397b20ab4319830917ee0abc0a0814b15d63d6457c4c738c6a18cc2e44c7197b200ec23983fb21f12fde319830915b92fa606d90fa97cb2f94a2a4bd980360abc1568bd897cb18d4319946b09ee079454a4bdf89220fe25eccf4917852f56821849897a7472c82a826e978718cc1848ab4977f015483c4bbd8cfa18d431b805b08da0e8c1f04b57a0064864008c01107d92bf657e8e451cfe083c6034afd95fa085c1088bc095fb386c10e8bd6942b3dc40cf832491b3487c75448d7834214a40b348c591ae2362461c33b067a260a3f8cd030fe22dd41098cf68fe31fc410a8b60908f2fdc462884711862fdc4628847177d27a610282fc92f70cf44bd49a5934a278419c8a0c935727a44d58339142923165fb821b043a08445ea48c3842a2eea460d3d70be217fa45ec1ab06f522ee0d38560915310241fe8c1c913321c4302489181d60212438c0eb010521ae1f08033280521a600e803307c1217e08b92bc90b7221427b88909083128c27b84c08653025c04a809306520cb4340862f0a711ff63fe8cc49053150c44240218042520445485ab115d20960879136903b15241ec93f0805b332c8364021804202fc01683f8900b025c04883d108d51fee05f80bb012e024c9ec47f38d0211b23f8c217043e33a22bcc32f27c10e0e7cf8522848b0ae49b040bd8b52103c57e4021848a02ec04880290032024c4208021042e15e43f88ca7221e046405e83830ff632d21c1c217070619442d480210af21fc465380bb221e006401481190cce00ac04a809104de07cc05e91d7105201bc4128093106a142c3c88159081e21c205ec0bd005608123f8c021103915e610e821f0706194401080bd0162006404a802b012616a433487f10fe60acc0f685791b2638a4171830d1c5d1fce32885a90cd2087c10b80bb016206bc42d82610fe6087c00c8029023220140d5810f198d1fce05d80b1035e006401481190122024c3f9810f196a331c1738ca290b702ec05881af003200a408c821d0122024c42d87f3021e212e4258cb290bb31c46c181711985216e10e80190052046440288438356043c66147f1843a087c05d80b10052006440e882310861fc408c81af0356043c66382611985207605e802b040a15e21c1c38300420c022bcc0bd0162006401582b310b50e0e2d483830cd100862d488071076008405d80bf016202f42d48807103a006404a802b0126525c1a68b890c5219a41c0857910b7))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc86a8c4a8faf31442df807b188205fc3eb8197032a06645a78c391876465c624808b05060b643898213042e0d147fccc451fce315a2dfc0db01be3fe20fec131189a07f45a785bf085e312c0988c4d281e31445658c4e8b7f04c462680c907ed07f60988c4d18a201ec620806302fe07f42df8f5f189e023c34f41fd80f607f462045bf8262313403d8c41019241742df8c4b21aa0fc22dfc5bf18a201ec620806302fe3abc35881ff1ffe1b140458009187604ac0ce8c38a0bb04c4626807b188210c41f8c21718ad04c6628807b1882018c0bf81311872068c0ce81a5032e312461d8c55187a0a0c04580df07e22d3c204910687e30fc482e46c187fa43aa1f8cc51026230e40ce8c3b011605fc03d8c4100c6065c61e80df0346312414181a518aa0fec883413198a211dc03d8c4100c605fc0988c530d8230f406f83f109d231540d381a1189230ec8cb828305b2022c36487130eae05145a7905d200b0fec21e843918ae430462543f198a21b0461e80df08ee01ec620806302fe02d43e28b4f234e31240cf8c3b011640148ea86c90eae0fc41fd8082a3ab401462886c1187a11dc06f807b188209dc62291d507f63cf41f851d598a21b0461e847701be1f144388b4ea00b31443608c3d08ee037c3e28b4f0262314c03d8c41016a40128d3cc510d8230f423b80df0f8a2d3c0988c5300f6310405a8283026640162ce920d18ad1b06628847700f631043eb8195033606645a78c3b18aa312406d84e90fb104c6628847700f631042718131187a1f5c0ca8199169e30ec62480db0fb104c662880df23ae051c03d8c4102621b04802505d816a020a82bd12b1895401616c8c4881b3037406c8ff9987a0bec5a746c182fe068c0cf81a71872465c3608c549fab032405a8433037306e403f407b818e01ec5a78fd5068a31648e28ff880f702d4063807b04093f560bf80c7169e47148e58209187e3fe462182d71f3e316404682811872311c1718fd518a230f489b80db032a465c3894ff9987e087410c905c868b0d142dfcc53234e05440cb8c3c868b16fc1a28c3c8b7f031c0a28c39188e16fc82b8c408b7f032468191d518ae051461c8c470cca401462680d702fe017c0d18c49050e067461d808b0d921d5c7fc851507f610dc2df83eea00b10c428a4ff98b3e3fe21a2cd0323aa315c0cb81950336066461c8c3b18aa31241a28c41200a03243ec84e91ff33fe462651d5988e031c10b8c41068a30e482bc2e723a90d160a28c3d00c20d14802c0db18a11cde27483f0868b06646248287033631543438487032a30ec045817f018e02bc39b820923960b5c1a28c429fab031c7ea82d704113f5693f8c57169e035c62480c9157e3f5461f8219188a311c2fd8c59200a415c626500582fe0a1c242900509d231540d08c3b232e022c3895005a00a0234654527f969e49fc10f8c44a4ff2d3c10e922ba0aa30fa901c2d7041547c67a48b4ea3af2b7c3ba86daa3ab082c0178138a3930a2c82a82091f3e30fa6fcc0ed2141328e23a839d0895011e023839b01be11dc03287710eea1d5c6fc92031872137c62a91cb034a310c04681bf0502005436780f1239204f21f1c01d04090bee6518c4d07c6315c84e8c3f05f63142651c7d707c6315c0748c47213a020c61f8433043631148da838d05d23e5c18447d798820f8c62b8ca30fae31121f1d1d707c631323d4c5fb18890f8e3d48c4107c6475462c51d7886a44828ead1d5041a084482ed05d1889475684e8c3e8267063c03082d900161b2480b86f3001e0802005c009001604ca8e9ccb3188147260c1818518720bb4624518d82024eda89bc47508ee313ca078c4ca09b0e048264e29828a38a2883c4790d3d43ee0d386930ac1435e07584350c09425e3b8876d0daa4f1283cc019012e02c40108c4f18ae01fc62884351e96313282ec5fb18ad413e03380eb019940f60c282790d893ff6046827f0d913e7e1078c4705ce31027a5cea91f3e3d2c6224fe78bf631627cfcf9f18aa447c62580eb01be11d42be8f4918a6006ca0587710eae37e48348c389f3f037c23a84970ee21d5c6b484df0afa314a7a5c47501be01940478f2b1e9631540c3869e9e973d2c0c1818118723d6683d8c3a9e973cac032808f08ea037c36387650d8a1db47a580df15be314a7a5c43d1fca020c62580b50172444c62d4f2b84e609d413b8c4323923102754c3fd1896013c1fd80809c5f0e046234e29827a30e270cc47b18b1329e10d8c44994742741068c3e8f530f8c62c8299040a00747a543e38bbe1ea461c83e3194631121f1d11f189612141f18b7918a6480c3ad8fe901d2426c7a48c3f003a414c62082850b3e06f41008c4705b20e348838c48994703a479f8c4b07c612145bc808318a60fec9018ca318a11ea662881970f5231145b6d10f071a311a3d4cc59090a0f8c0748f3f18960e6c6c58ca307d916fe1cd8c4a87c70f8c7a68c3887c703a4274855f18a90bee10e821b169e311462383e318a63d1c625909b187e0bec033802127ea31541cd8d8b08ee0e348878197187213a41f687550e9a2db217dc3e318a63d1c625839b1b1631646538599232231143ad909b0f520bec2df865520ba311a1f1c5a901d20f8c2798e19087e020a70cc04f1e95362e204840507fa2d3c6298f471895360e1738c469ac3) (ReplayFast.packedGroup 6 0x17ec2e78c4518a2313c1098b4f05f63d2c61e4103806203fc0808103089a00a4011800f019a2afc3738c411c5e033c0f88c4900c630ec04580a704521c043188c970d2631540c686cf0ed61f6c2e58c4e992f003c5c482e5188d1c0634882f11711113617581f11892113462382e5192d113623986e71882018c07f8c3b0116029c36686cf0f261dac2e68c59089a1224380444d81fe30ec04580a708e61b9c62080630d9e1dac2e68c4f18b211cc04580a700c61b3c3b586cd0f26113428d8c55091e1c06626859f0bc91136239844c8b9b11cc2488493091a313462a87db189d07c63738c4100c603fc61d808b014e062c0f882eb0b9a11cc2488493091a1b3c6268c55189e1dac3ed468f801e085410b8c45209e2d3a2e6c1f105d603fc61d86e7188200c471785cd1d62313a2e6c03103e23aa45ef8c4d05d603fc61d808b014e062c3738c4100c604040818e2f0d9e1dac1cf8063001e2afc22785190d1e18c42e687008d1f1a3c2b14ea983e20bac07f8c3b0116029c0c586e71882018c0188e2f0d9e1dac62a8f59189e146c227839f1d513d6661d8eb180c6173c380c70118853aa65ef8c4c9c5f2f7c6c1cc9d189917ae89b8c5083e307c4175c5bf18a107c662c80ff1876022c053818b0dce31040318d030d9e1dac3668793006207c462a82eb0b3e166c6268c57281e0fd4627842d18a2146c62d8c4a85d71a1c05385ea83e3340c01890e5189a311ca0d86e71882167c03180ff1876022c053818b0d9a3fa4081810100362afc16b82eb18fa08043188c43037a32cc61f8c450ada07c48d646e79b061b9a45bc00f02751b9e017820a8da345f462742ab88123aa45a740a784e6029c056c02f0409029e620828318921b441428c59014e43ec62a40a7988209f4621828518b2173c62782831892029c1908c3b061602b4078851b22fa1b9c3b5844c814f310413b8c45001e00a413986d1209e2d3c1418c49004643b461e80cd18a209f4621828518b202b40538031005e2afc7c482ab06ce455416286931c5e31540818bdf187222dc62646d1988209f46218277188a0a0c624828518b2029c13980f1001e2afc7588f5906e23fd41b682d7058a30f41b983810b9a4ee417886d118713d661428c59091a313c2488c4d073e124c62a827d18860a0c62480ad01e20c2c1908c3b0a3645f4373876b089d3ac614285f718b138be34885cd0c61363e34a86250ba531c60c98c9705ca3122562c05f08f216fc362876d1ed10d1623d8c4f068a0e7456245db80660fe4a078bdf07ea313c62c8c711882073c0e985da98e3023c2478c5507f611cc2df8063050a31c462b8217169e0bec61e8cc5830e441a638c435085a2d3c625839d158a3da25b6c36f0bd31a142f44837831e01842df814516da31c435886b51ffe04ac004883718b22cf4626847719533ff46544c718b7e2afc7578c4b20e201e41fd840907ea31325b6c03b245520de23d82870d911f5e624818f1872062c7ac47a9801e04da023cc4d07f61ea42cc859f18ae310421e905518a630fc02387de8f5331341cd847707f6127e1f787570ee21f7a1f8cc4b189a0e6c23b8065012e0fec2df800f09160fc462c849f187a1ea403380eb209e421c847828d1882310c624859f030a52747fe47a9812e0fc462c849f187a313462583fb169e1cdc2cf8aa918811cde1cd847700ca16fc75883ef028a1d746238c392392506c83d8c4105ca30ec1428c49011650b224fc00f16d90fc6245800f051e413c41b43e3858a040c91e43458b7e501462740198922003c147904f003200848238c56845b023c66241fd85360bec61e8067001e03ac1c0907927ee0dba0dcc0d702a201e2057c0af0326061c6248c3d1c5e003c88740af881216fc24280650502023405786cf1ece1d740dc859f188237a416b91c9187213a40088d4883730234140848500ca16fc3668fe90d9e1d74204800f0e6e30e48e48c4118e204ea0d1d1cb040a310c0dd8281045904ce7bd8c3f041a3104098c083010202dc1f1412d866209c2054d21907d901ee1d483a108d5003e03d8b4f001e0fec0988c4d019202d40dc407b801e31440988c4d0192107c20a905718a5003e62885bf0262313403d8c41001e11ec23c847518b2315462781a5034e06840cd83a91872312461d8c3d05b202a45a781451eea085c7b38c570d6e28ac7578c4a815331440078475189e04c462680a918a610cc7af40a980f63104628800f08f231540d38c49034a30e40cd8c3d0342465c2df8147223a127c36d400f98a205fc3eb8c3d068a2d3c0078c490346067c0d38c39232e3154054813318a6138409687a90db504ce1a28b4f02623f5462640a98262313403d8c41016a051c62984330d9621c461f820d1889003e62885bf03fa0d145a780a90fae30f403d8c4100c605fc141800f187206948838c54801f01ec620806318a216fc054817f05061b243798131189a0b64100800f1faa1c4c0a38c52815331442df8131189a01ec62080c9011e022c0548c4f18760ea40ce819f034230e46248c55026613841f9843318a50d163eb8c3d18a216fc03d8c41068a022c0008009187606740cf8c39189205146c7911c868b01ec620834507e11ea63ba87de868b0d1462c807b1882084c3d4434598a216fc0988c4d00f63104031817f01920d1414286c90d6a)) (q (ReplayFast.packedGroup 6 0x1c60f88c4d00c630e42718c5301b231040058c5500c2029c07882d9002701cc0fb8c590386124c36486c70e261d5c00983eb01b231040f88c4d00c630e403080f1003607ec350807105562d3a009c0631872029c078871300c21b24379875701b231040f88c4d005208043478013037a315c1f78c3f00ee3dec5a741f781b231040f88c4d00c630e403080a70b3e06dc36487570de632cc1008c45002606f41f78c3f18a2102484d8b4e836f07c462680d91fa63102039c1b7188a02dc06c8c41003601ca0dbc0d9188207c4626806318720184053828f05123164621859f011a07dc63e40d980163154056829118860234053828b188a03640318c3900c20a5c624818f0d9e1dac0db80cb001e15720dbc103187607c462685190a623774627415d89261a4c856410789163d42005c02f001631040ae82972406002c620815d052e018c61c819103e2313427481031876041c08280a701e200bc55f82eb202e02340478c43189e082c2e882ef0c61057662481f1189a03c40318c3902ba352436a800b1882064403082eb195105760058c4105ae00bc103400b80c630e400582d902ba3122005c1f1189a07f462c859f00c630e40c884e9014e03c4175800b202d05760ae8c4503e231340fe8c590b3e06dc2a5800f05ae311c1c0836f256e0c1a0dbc1f1189a018c61c80f105120a346218c4905b206dc6a441fd82ba31140318c39032207c462684e9014e03c400782eb0386405c0fe82d9187a440c62441fd82ba31141758063187206440f88c4d09d2029c0789003202e0514a0c82d705b22d3c0fe8c4882bb018c61c819103e231342748061014e03c400d80d904262d3c17d8c3d02ba31640e190030d9e051c3ae830d98a60aae80280808387023404784eb188505760f88cb31899040e0ae8102831b2d3c7bd8c5682bb070c62c818d1882018c61c8189011607c462680a701e2008c014800f051e0bac0ae80cd209e03b45a78c3d18a2051423b8c4711261c4c62a82d705b24134624415d838631640318c390312022c0f88c4d00c2029c239848d09261b3c6278c5518a21d740ae4103838631640318c390312022c0f88c4d00c2029c62280d9090a1b3c3ae8103091a124c6278c5518a205761cf84e905560fb2081cc4501b2018c61c8189014e022c03084850d9e1e540c68c4102ba0b6462482d70206070c62c81570062006c0118029001e43ec62a8371061a07c46268063187213a40c486850aa50dc60f88c4d00c630e40e18c59188a040c0ae82d7031a310416c8c4921f6315427480d90312029c0458061090a1b3c3ca86c70dc603c41b886850aaa146c275c5cf189d0dc600783710b9e0c2c368448580c630e40c68c4102ba0b6462482d7188a040c0e18c5902ae07c462680310036008c014800f090611f462a8c4f0d26173c186c371265a2e220aec1f1189a3274622815d189203640e18c5900c630e40c4808b03e2313405380f1202e13a462a8295892643ea0aec0d9038631640c68c4100c630e40c4808b03e2313403080a7001e1b9c36387d90dae1d942748c4318aa17342e78c4f073e444c227410381b2070c62c818d1882018c61c818903e23134078800f01960a6c14a8c4918860b6418681030dae0574241851918aa17e42b141c3831a31040f88c4d090a070c0c68c4100c630e41468c4905b20bac27541c385d607c4626818d1882070c242ccb31889070e0318c39031a31042758c4705b231240f88c4d090a0624053808b00c21b343c981c30b3e003c5c144eb83e23134242806318720624053808b00c21b3c3ae86cd1fd20634620859f01e21c4c1008cb3002606f462283ef187e0fec03b8f41169d070e0f88c4d090a0634620859f00c6055c61c81890116018405380f115820b5c162810909420bac36686cf0e26405c7f4875d09d632cc1008013037a070c1f786f918a201dc2038226831b00bc0c680d920a631120c6c6e7005e02b414882970516310c6248c45031a1b5a373c1f11b051b96349909e8daf018c61c808b0312029c03086cd0e720c3485e909506e606cc61e45e984262d3a226c213188908be10a8c40845702e41f941f180c630e403080a700624444239848f091231546278c510322023c2df86cf0eea0fd41fd9404836f1b5c63e418d85ae081a081c6e50e721c140e082d904560a8c85e40638206018c62c82991882006c05b828f00e631120c5c1b7187901ce10991f080c707c4081818d188a0a2c620806301fe30ec1468c490512310c1868101065a062c04580a71a061b1c1178c4d0b3e1bdc5a7807311d908be08180cb222107c607f8c3b02060634622828d18920a24621830d051631040e080a7201a08ba0c6c18d1882311c17388b6831b040c05b801b042632cc10a8b4f189a1f3462b418b8206032c07f8c3b004600a40c0818b187a312417d90ed052e2d3c62282131881040e0148023001e113406680cf03e231243738c4100c603fc61d808b014e00c43478c57020631341f983fb085a10d42188c4b18a22d3c629803d0426311c62282e5070243b49c38c3d030206e456286b118aa1b143498e18820700a4011800f089a033406781f118921b9c620806301fe30ec04580a7020631642cf8cb3090a31148768c3d0302311c36682e507021e4c2f49386820700a43738c41089a1a3c62b81031886) (ReplayFast.packedGroup 6 0x354400580b70411000e00780131872002c06780b9016e02c400c8b4f00be084c347820f188a315c61f8c4701da0e046288c3d028a060c03186c50d921ac43ab8eaf008e312c00280030e2607fc3de806c80c7004c61c800b01da30f40c18019169e0514046808b1976018a023c00b019e02e400c8b4f1d5e01e4625841f0812314c8958c4c801f004c61c800b019e02e400c8b4f00be31240c7800f188a03b46288c3d028a011c62082d9042e083c62b8073187d011e0078029988a00645a780710015003e0078019169e08641098029187e071c6204029801602dc00c8b4f0426082c620400f808e310400580b700322d3c6288029001e3112014c00b00322d3c0768028808f0b5c0098c391892063c00580cf017200645a7805f008e083c10b8213187e315c6228c5100e7018c36287130d62000c757807918961024036d0d51899018e0058c51002630e40678019169e02340048c430256351c7b38c4b0d6e3aba023c0131872002c00c8b4f028a30f4076844c8017002c0238c41003217a2023c00b008e0a6480e4047801600645a7800fa38a086461f400b988a002c628800f18820a2c039400f98a23114005806d001e040c023847b08ea3164627828f012e0332023cc45008e315c7f38c450152018c621827d18a216fc00c8b4f00be02bc0318c430382311c62280a9008e315c05587d7051a0e042fd82b318b209046b0410380c6310c13e8019169e311c62885bf188a002c054805f08e6123c2488c5518b202bc6388191187102be046884c80c700645a78c47041e30fc62885bf188a002c036804718ae017c007908f00c6351c247848909220e341c08c4b18aa313c62c8c3d189210540478285030a441a005cc4d015200645a78c510b7e102423b800b0266313a005c00b001e025c8438c41189a00645a7820f187e02bc1568d1d1f1902be00c8b4f008e315c2fd8c5918a2083c61f8abf015e1a0c13081ef0b1a11c2057c019169e083c61f8063188602bc62a84090152003c22f8c4b0e6e062a031c2892451002e62680a9008e315c0818681001617ec62c806317a63102099cf3d20ed018e120847300322d3c1078c3f04aa310c0e08d608053018c61e400b808e02a462b85fb18b200645a78c51081216fc9e6847300be002c00781331882415461f8c47071a0e0461e8c49005206147918e29188650a435a8ffc826700645a7840908e60a14623838d070230f462481850d4e313c2458c550fbe1a1c83e877282072afc0998103279904ce1208047015211cc62b8abf0bf63164341825704c2310c61f81bf1ac1040e87e8c46815331442df804718ae17ec62c80a91882167c62681031ebe313c00c8b4f02663f44625413389021054565410387f6011c62b85fb18b210b4625940f068a3142054cc51008e315c8e58c43001e17ec62c8281011a0a2c7ca80a9189a00645a79055187e00ec10281bb08e6017c00585bf015e31542458c4f073e040c9e6824117a6068c19887030e0e40340b180150ed61b1c61d815b1bb9040e00c8b4f20aa30fc01d828b040a06ec6f491cb00be2afc8c48f9f1872311c41594271aae30ea054c28b00e6314203dcfc90409011e00c8b4f042e08749158c408033011c62b80210152310400c80b701721a3a00cc019189a011c62b80a91882167403d8c5900420bec61e8067001e04cc622828f020631440668c4f08ee101c249839f093e3152099cc41008e332a098c04f1e9102a603d8c590532428c8e2801d187e3d240238c5701d6329a00cc07b18b2006424890d707ed006603d8c5900323114248804718ae0084033800f019a0a6411740a784f61b2203dc5df0bfa011e0538c59008e313421a807b1bd5011e0238c451e5631442df82fb187a004c61c800d18a610f4099400d88ee060c0a3840509c602a40068b56814f011c6228f2b18a216fc17d8c3d002630e40c1806108f604c462680a718a6051c56f84e3212d029e62680a723a502a60a38405015104c621a822d18a216fc23d8013187201840238c451e560bec61e81832161011e17d8c3d20f204c40238c588263314417d8c3d001e00640818c4d1e96313a023c871223e312c62882fb187a10d462680471e9631541f88c4e82071234147904e8153060c27180a881b311dc1fe90be814f10f409840738bb60812038cde901da30f46288063988e00a616b82e705c60ba41708c39106e3122011c3a11455004e3d4800b83e2313464e8c5100e2316406c8c41001631540118029002630f417d93f5089a2d3a009c07118b2070c175801301b231040f88c4d00c630e403080a701e2006c0c187c520061b245a781470eae0c32038c2eb002607c462680631872006c0388c4518a201cc61e87c51efa2d3a039cc510026036462080a703e231342cf8d8b22461d6c3c985e480e307c462680d923a5004e175806318720364620800b18aa040c61d80230052004c0c1818f187a312417d8b4f00e2084c62291b3070a47fa038c0b7019642b41aa81b48027036462081f1189a01c46248013051a0a6c6228cb318b1004e00981c3036e3162009c063187203646208013188e0b5c0388c4903e231342718c530016315403080a7001e1b3c39e81ff00e63114826838116da3162039c20d042608540c68c3e802707c462680631872138c629800b18aa018405380f10025))) (q (q (ReplayFast.packedGroup 6 0xc8c8e346f3865e0d3499986f2948b291454f85bb149129162da85af148922a64548c3123823c32454cccd11523092716ce2d0cca38da7acd41b2106470a655c3d90a9232aa7a9c5c526c9164e31285929d4b18948af485da0360b7a0e3c571038e1642425c85d109531ee63d817102da333a63dc00302d631ea648c0932415217642e817302d63172069c0d31926038464840d381a60354752422b874210bc1154c458166045c6224c698112023c6344f4b82b240b2795c33106493c8623a8497208602620e1cf2909b506ee0e181ba9e1318c477ac4b7096a00d2775d0532146180a75dc5c5194d3ac62658f52891b02ac24691469d5f014c0f947eb89fe1faa754c575046e1752719c331047209b2717c543022e497a714c6c1224e4462710c0951c65386604590329a3b159c0f28d1c9bab4b9454b4dc58b8e51323f7c7ef0cad370e31b90ca9b430cbc1924d97a0d20bf26c5ceeb228239fa6c1c69727ea1a6252fc3691d750f0e1e18a5e9ac3023413a86c89aaf4cbc5204d51847222c26a4c5dd054607841864d4788da22242334d3f8bf622c269ac58d0c09349625981189a3b16bc2c04d03a87218ac8b54cd38bda1a52665d1df0f6d097e12f82670b2a11842ec4cbb8c8248ca659c5010cb932a62a08a38994f0f4487a41fd83fa18024eac97b13a9327631e85b30cb1325e7208ea7041a39ea62cc0d518b131f608788ea91cf043c4734b59828e2d62487c10f121d31d61179232878f28b41e342a7854e1802638c11713c1318608781171209316623a8f72989b043c626431186720c4262bcc4f0676523262acf31236d314e669806b1a7d31463168702989f150c5044c4d835609125cbcda11b2e084c5cb4c4ba3e64f4c2384c498af64c4213fc28304fe3992623c16b25d531168ef82d289db12a42a684ec85130b14144400d81be003256fc0df15bd22a620388a898871154a454c41866231d261fc651282930f62dc944e987711ec9b64355818e0d5261cc54322912fce10991bc8903187c24046c188ee1b025f8c54926e52f4e2a4918281a30344a0f4bad855a42d25d5c1431e412e2626f8e2095071a145414b838a8a45425b6c08918c105a60ce816880cf019c9fd480987fa20225abc2c527712d3e31f92d69597150c94a4ac58c8a3e2a560c5dd22711a6e2ee926686ab0d5434d4abf82864efa52fc54714bd29ce19993c09457026c91d4a0d87420eac26d45518aa24f0a4e0c5d30bb212445f8499183de07cc0e49432837b14c40de498780ae3ec2485c119023601648bf40f5831203d20d1c1a3130e103420283ff182d068e0d1890b0832104460f490b9de6107c60941a383463bd2476cd351da11206312862d09010a5e14b820891cb478c313913a8b4f16d42d3469d8ace15ac34e48018c962002471c5c1100d231610290550ae2164245bc4311bd5224e31e85ab0bba450a223c2ad20ce4f02222c447219e1112426c19b215520de9658dfa8b4f19341f485a69057191419d86f1242e3eb2092c127024a3fda406c339062205ac91c47db8b6a07fc74741a383463c220dac33303691f663cc87790afe19e48f240b3822e02ca3ebc2c1020a446a3e6c11714191f162ac8d8e8f7b03342ab85f71b1d1eee1e8916e8f5313ec9c54795a69e28c448384fd14a11e4e2a484d48ee70e240d9476b89a217e23add12f2341076611e81d88e730ae41694737a59a461a389c47b24b91c1e268811a8e0b133c08d470385ee0be414b807a8e03375c6a7814517ad1bde0d98dde8c1f183c34c46f3869a183c99146e7865e510a371c673057e1ed236ac7bb0cf61e7438f86d48daf17740f387990e2e1b56a36857e8da320442ea46cf814e18aca0446c7a172176216cce1b1c760b646a246a788ee1f1230dc5670c92186a2c2c2b90b09048625784590242136a349c3d10b2d1a3e2d5863d2021183e1c8838f27ea1a5a2fcc05924f60f822f5d10d07e517a6017803322ba0f822edc05921cd173608b810f121516fe2a191f48aab163c02d905e8aa717b470e44eb8b864512262c339067e281a24fc47f234512161999434890344341fa447392fe2642137c5d908c209ba226d385153908b60f2822d05a90fc622c90f287d715d4053437186e20fac5d6820f1ba90fae10c820d17550dc66e28ba90426370a1a2c04d01010c369b1857e85f708e4198826e85d7079415c901085c3152486942ab8b8245e402d90f485230d349af42899a3246241a380ff23960bf2142c5f121d109f61ed842884d7183c79b422f8c7e18f4539422d99361602100c077180d07f613582710d02173c23641f78062007c08c41c3901a070c2828a5083e3515c53241c3901a29ea0e0c195287506ee0dd8920837b06849ae41bba3ba241a0dbc6270c5e0bda0dac2ad071d068e4c384151841064e1978162831b194483d82f683172fcc4e0415b8a86045c91184c48267093485b82ce82570f3c66841038952458a057cf6325b502ae11c85d8815300d42ba823d014f11642ec40738a86299a038c62d0c4a0bd2036c47903261b12031c11b1bbd011e07c8164805303740534019918a238c19e833f11c9004e0259104801f037c880400b80aa4f2a002c4e91a49000e001800b017202dc0588005188209dc142868f1ff100160018005189209e401440038bd6003c0018c41000b) (ReplayFast.packedGroup 6 0x435e1ec918128711ff6525932f216e42fc31a85a90ffa440c08d90d727a618142fe838d21fa177c6578547273a273a0e3c1c7214603140f642a9a1460aa42ff50d78b2e163c31686250ae243a417e47fda1da00842d4811b220e0f2c1ee8f3321ae18942c8912f03da417c0e3918905e60d440b186051fda43bc3fe51078b2e163c9ab862521ad441608d8d0d0b661732881c5a91bb144069ab8590a1db16a49ff50d785f2435c17b50e9a14641542ff50e78516509a525c5bd1495435e0e3916c946b493c32a92c3098a4aac51a44ff89fe29da86ad1cb238a09a2865c38f07220bcc1548df8a18316e486050bf8b7242fa0dbc1b700f537566ea8a86a18316cc55050bf8b662a4a85ec5b92409075e0eb85d6a17302d49a344478666111a85bc6550a2910fe1e7843ea1573dc4302435986b20d6c06650978ac2068429c50959aca05146004eaf84d23abc136508f804a3fc2846d42b09ad38768f484931c393d2e2a08f4a89ff13fc27b89089f8f150c7e35087a04e462c378507da0f60bf27eec0f705f127561a880cc93870d2482b49478a82251a4cec1991fba06c24c6c543146125ee2a48f6c929b08a45d644c59472153451b43c9879226341e484c513850f264ea833912f626720e1c94d0aa60f244a681c30c9e0d3489e41c3879225340e1883b0c9e2ea689e83570bda18dc2a48fe906fa26524a6c3c90c9e25345d4835d22793dfe16083311e56481ca1a91cb24ee0bf25d4c3c91eb228140d983011751253651e87bd13a628e451b84a91299365e2f6913d215218a43129005064d360e1998dc29a670cd4341417b82f6148a5d4c8fd146e266c0d593708213042413e8034911b22345d48dcd029234ca5d4c88d17511f161c28d82848f0d4c12390528bd71a64998869689df19342774289859617aa0e1c7c503860d34144864f22790a263e281c31b2e3dfc144932a9b2f1f140e1834d292e0a24373932b1ed63c22144c34d060a194c160918923d20a248e58d968387070c518485f993634720e1c85f0c661f1432788350c9e17b48e88efd227a4adc1b0855d01724f344ca4017802e070a710c0171c41324600b8c909deb005c77a46f3802e1bca4c3c017130d360e00b8d829383005c4e043c7802e0f1a307c0170c1d1b1e00b86c68bd3005c2f44285802e0a12005c017001541e600b9226932b005c4ca5077802e5222833c0172669417600b91529eaf005c7ab4d89802e362282bc017267d414e00b93f2a09f005c95c504d802e452a823c01727e9410e00b93ca8693005c1a44f33802e3cca819c01726f1407600b932ca023005c8f3500d802e423a7fac01723653e4600b919a9f1b005c8d44f71802e42327aac01722613ca600b8f549e13005c7c640cd802e033201ac0170069251600b8f2890bf1f1451e885f290e290242fca4110be17744a28efd8bda451c11c862d0c4a43cc7b881bd0d2925167e3894490bf0b743b187b90f823e3c3bd885e9c5f17747174111a3b20442717c1e71c5d36ee2b381e50afe49ac3d047c5946228f44e98a37094625323dec0170bda474422c87bd05261f1493c42938bda11641f88b5503ae1894149913c8f7b005c06580b901921ef243bc1ab021e21da523c50f1f6528ee0f28567056e4b54932494d85720b7451f8a37105a242e38f861a90f71774a424613855a47321e4c5ed15f50e8e0708ff686333c1c77e851b1b750b7633786711fea0e8c43d8a3b05ba0c5e31a83170c4e0c6218bc01708b215b42ec823d281219dc7c2831b07ba0f2c99a42dd8cde0e8c3388a3b10f63fd416e84af1f0a0f241ed80a885bb005c1d1866f148e19c451d887b1fea28d422c890b0c4218ac31785d916aa02ac11e894d1dea0b740af861305090b763378671074628ec2a38ff5062e0b741d89173022e079c028805315ad242e33783a30ce228ec51a8a4710f63fd48b0940902c219dc6208f8503de27140f2811715ad19de00b940902c2458422c83210d8e175c7aa86138136433216ec3a31fea19dc30986750cde481c16e461184723e4405542dd822e253430882dc87473fd41d1864f0c66403441ac5ed10690c6600b94810ada3e9418c8f84874f17b45aa4319814e0f7411e83191e110e8e1d192c3074614347fa85ed154a40341d38625106b404489e43a78bda2d5480643a3a01a1514257890b09b60f6c7fa900d0c6e12bc41a85451216136c8ba914f01520e8c1d385390a2a193c9be832321e502a600b940902c202a280dc56d1155242e806890b09a2406c0289172a03740347fa84af02320584a04490ba01a15142578ff508b214e40b0890aa02f005c85c50118a8e11642eb8317862e1a0a3dec45b0f7940363388a38a00b06f42e94ff98b5251327fac67313a53fa615886009fcf005c0489359006a3ca47eac3c90f253f4e19081669c5313a47144fb1a31a04da7cfc39b07793e5625d811c9d2b167c7734ce99cba30cc1078e9499af33545af821319ad2d8e6748b63041e335a277c129056e13ba7c5c54522e135766ae8d009f032dfc1068b7c9efb083c6a64f7588ee0fb27b9c2b7257d1a4e0ed869299770adc65d4ccd8ace08b2355c4f70d56150c6664f6789a22712723ce471c793d8e71e8e1b1c8f167c723469d993a159c9a245698ad21a72666c4f71f012a7e10c8be2949312bc79643238c62)) (q (ReplayFast.packedGroup 6 0x3325dec1ff11bd255e4aa895112ae4bc45de519b845211248705199a10604ec0cb8ff283a7081c79181d3115543c62d490f491d319c433988e8949b4f8c5264a6ba67a1112519ca5514d60fa45194e178bda43c489e49c98ce219cc4e44cb98ca60bdc834869898cb319465c80029b03385c6c051978a2e4b0c657518da8361a62878d0f10d29462e14285d4a2834504a4f5183806a11743634a7f8c7e18f453f46098c123d928c0c5670b4545f62a18a68a28318ac9f74f25a282119a188c31122c63c925dec5670dc505e60d5817892ff0ec409048c392fe230c5de51638452055c3674dfd879e5002689c7e5236d2626192836f12fb0c940cf832a8d5725f423986ab131131567af90c70ba5108e065820a80d7108c0358b74982330446fe814b1a25271e8d785fc916b3d7c78e8033116926ae5c1939c934b13f4769498f81964a423bbcc550eed25fe4fc8a25067226e245ac573116911ce4d58473067e25fc4e3497d934a263c19d833d12f9457e0d58a22a2273bc460784091ddd3c761f98deb1ebe032c0eb48b5a762174a42dc85b11693a2622b85d89aff122c2eb4d6fa69214d2658d1131535314e2c685c8986b100c7274be197c23a22615cd2d1afe30d2405c80b0fcd306628d8c2a8847314c0a58145196110766b78c190846105c20e8c169ae335c45c74d7b9ebe37ac8b24d7796be08345b04d6f983235bc20c8411186135be60e841f1e050f8601883e0985b35dc6b78b8a983330646168413082a30d2616cc2d08363c72425c4910d2901ae0358b8e9017212c107880a9ae335ec20a8d709d33460474c51039ebe46bc8b250559e46501c4584e6d9cda2f5a77fcfd720aa0e3a6abceff1aad41163c9881d12893c1664a83949dff4cbc8c1446f8a9211ba71bc55b1c6d3b8e73d81491a9d3b6692d916297b72f741ff8bda8b3316642cd859d1db1166673a85991d012f867718be108323a1a771c41f08222f6a755c8b10b913a667699257180539b673a84091cf138de2628ee29af317542eb8097202d30667828eff08423062101c20323320e4a54fca9f1af22f341098e36953f39b454f8e229abb2f3472b84091ca135566aa82131ab9355667981411aa93a267448be29d2338f42048e3e9d133a2420a8e9090d716344354e8b9d162f842028bdc9d17103420f8e8a9acf359c5f14e8d97c63a342048e909c533aac1098d679d12100c7464c95816e031c0d84bcb9d32359c7718c951da63b747148ec6978b2f1c5e583fd178913162628a42915300e401b8002817b02f44544ecba2be3b2c210841317f53b2e60384151d9523b6881917c8feb23b43fa90451801460e49084fd14f546068c08c01080a2ff28c0c40d24a945f66038ee108123b5a8b8d0e3235e4ada8b1d1631d8d45be03b81528feb1fd41fe8bfaa2c7300c2018ed2a2bf3b84600841b1d89457637d8226a2ab2ee49348bb48f471e8c32c41778cf241241518176988f4f7462390288c2b409c4c044c38c2a130a8a9c76107b251fc0f58016a2a347cc5eb514b8a822a1a8a4c4a925a9432e32086590f821c5c43e810b219651c28a1c339062205aca2e5141a81e110289cc641220f441c32c48738a86241a0f4c1e90b291f2632b88730f8105de0bb81df04a5197632e87cb0e8e1f2436f81ab117a043c988821902a9432e0ed876091e3045c08788f0a17b081c00e8080a0ef14546815067a532287a522c3f507561352123c34d048d181e85e8a4489db1914276426b8c0e09aa353c0d70d4d0f562e183d49fa7132c8654eb1833e3f4a308c3310c213a962e28ea4874b0e947584c438a8e310a7abc0b91ead17d62b785f498d3022c6344bf189622fc2092c0610249063617f818c959311d4564430d8bba0c32175c5b905d51c4e13d8712a07b024483b480981aa2022462c28b118909ae33a826a8243151c09040dd81ba40f2007c187001d0ca619490669eaf02fc7ab5057a666415a7c6c10f11c135fe0a08d7e86bf0d841af8f8ca26f050c16f51318276420c0cb8390a24f1c7c96d51238a86299288ec11710812dde15b8b76a237249c470833d11ed0f561ea8596878b046401a83c5002d32d6320863d137527369718a6891f3057c47c85370c5e4f7a47cc15f0a7123be47788f8901732d44e6880b1b09141646f85051341444e9308a88a223150c4d049c3865e270a883c7c10e2e4b6a882c54314c52dde2a1811723c102f605e8b771826104c60f5103a76630042078ed0a203031c992458b87b2165a1a8c6350b160d42877cbdf21ca1a522fac3cb0b1d11b604e846c838f3fe40e3436386c617d48fe50e987b2163a865c0fd138942fe06583f8994f14442224a4b8ada1eea51aca35253d071e0e390bf0b52329a51acbdf0bf91ff69178053281e11aa2f4c1ab123d0d46263863085db18b488041c7a65e42dc32a81c7061216a485f90d722090aa61a293d30b2d071e52585a9217e42dc99781c721ea3f449e990d70c6a18142fe87ab21fa177c2a38a35139d071e2d490bf216e435c3fe90ed06a20aa42c5932f00420f2c1ee8f3320f618d408d81c7225e511409b862705e203240d290cb1dc61a0429a8d0d146a16c42e642a9804242fc2d490ed06a20f2c1ee8f3327a6435c2c885e90c4a0aa41768afc85530bd4154820486a3165c2c7857121d201c41a8912f026d) (q (ReplayFast.packedGroup 6 0x1e42464c90111fe4c3446449a393460fd2621c1f702323ccc7ee4c41a1c646bc34a4ba987ea3b4a5c1c2c120f64c625b3d00f05a924b6313892c874b13241d28440804f009c26b4b55838e0daa576cd0b1a0e0ff46844aa38a163eca530cc650f220ff4526cc7b1b1a31ec6358cbe8ae345b48518fa2864b472c8b6832483d707ac1ee93e483d315c40f447fd8a8e4a3a3e8c543223914b608d8d2d1e263a5c48787d10b99019e2e1863507a213ac3dd85f5225e18ac312905d00ce1ff21aec6350ca617b489e901b0d2a45941b2835d2842122c296855c92f7516c08d897a944b194c89e901b06ba3e22506c63f0c7a29e21a8cf3306a128062b68b5493d712047e8858e938312244e041f583ea500c97b49e1850a17f2307c3330c1d27262a18952938744547eb91c505ee031c09b41b78ca218cc0db82f29373084c66a49a383ee28324c9c02f058632e24bdd1e9089a34aa0c6c2c1068e063468c495783ee2fc2497ce1d0aba47a2496c62b0c5e5112495c5032489224e160937691073924725840917891ece2a287b290af0b041ae9376901b026c23847fba3160a1411d91a30ba51f365268aa28f6712bc6b7472988a6075a374c45306b11aae8f984708c23378c8d045e18e523494095450596a2175411e8034895b00cc929446da09a51da1afc3b10b01093e2ee81e7049d029e2dc80a686230c445aa87330bbe47c217dc33104720bec04f809d0ae6024480e905712fa0d7c82684530bad0d86198823915da0bec2b98091013e407482b898f2079029e28280a723a211b41988239188243cc1b08453237911b605386770bda4c9c2369391095a196491987c10f7e1cb42f0914313d6278c4fa86711fa917864c189b52652159c03444ad9392520c4e58993142e288450881590ace12a43d986e90f1e152c29184491b1d029e28285e1251611b405386111372230c4fc84ad1519184681787c10e2e4e445b344ad82b212b22f0c0a708da14142bb86ab066208e47c98573267619643e587470bc226e465d94710f9a076c2f1c2fb2292027c80e45e188da4cec32c87c10e2e184492792090cb21f2c3a387bf0e423cc43e087790e2e04343fd857b1342220c532927d140241b49c1885724da178c2f0854d1a511fee4d6883114b11aae053924f08da4cec32c87c10e5a1aac4e689b9144a182c65d880d13c11aae236933b11864e443ee9233022e4e7a308ca091062264a053c46d0a0a151c3fd892908b24cec32c87c10e5a029c2578b832812152c0ab81a121720a142eb8229062a27e446187dc814f11b432a933b0cb21f0439685051252151c3fd892b0c223e141d886ab1126029c3ee862b28f524ae23685050caa24a462192c30a1a0fd418191dc912728944dc8cbb062231c23dec2391311141644994410f7a141432c47bd8cee259433887bf12ae19de8e885ed0f7a2d5431586250cee44f2449c89312564c5c32c87c10e2e4c2c497492b8c7619048b0446d8b7211b2282c63f0c8224ac496446d88da18dc4bd850488db1414309846c9253151c3fd848c88db2e6c15689a306662e6c23689291372190449486590f821c5c4e188311371270e3968717274a29840ed894c88db151c22c8fa50c42187c299912d16aa06842368284934708e471985732326027c4e189378bde1802282c505242619542bb89370f7a2ea42f686270c4a17541aa823f003a00bc9448afa92af25b4497895f1faa259249bc9291cd64582495c1e70bba4c4a282c50512520d3444945058aee1414320892b249e51049c4860b0cae24dc4ab87c0925724a43de8893a88225c2282c929222245843de89ad0ce21414305892b1126268a8b0d441126924a64948655227e177c1b58ef5866e0c140da42378e923eea053c0a722c208dc77a4611813e0f4c8b9448d88b202ac308862b0ced0d2611c9377091a464c1a452178a822592495c60b125524a6494943ca2c32d548b085df275124a62ee8e6b0c76442417581171252484c49541d9858e0762905c7c10f961c5c3968747188d47c63f2927ca2d30b048a4d37725a22bb22bdc11705aa15ec8b4504586ba47c23f5c10f0fd53e661148f989fab159c8a44f53923a222c4d941118226044218bd481062d07662ba81d89d130f6482245738ae63a22258c4b11fa93a967528f5282132fc408447898ce21e220bdc54102f53f9e0288fe684bf15b412f4cc581be3312564c39d15912ea68e88ba8a07b039c81e50e7919617748f75039a1ce0bf2735c1e528e11406280860a988308e46208e6a8c132ae459b8219163509ae13586092071449e89387a0a40b0c141c7507d865e3c241a4838e8127024c04b8536864f0b0483e83269e4303547905203894601a2530c9e1250e29828fad1d705f93f2e0658fcaa3e317b48fe4c518c5631428f3d1891a32472c93b82f2a3cb4e5483482f28c1f0d4c329860e8c17045c30592730cad47860758270869b0cbc1a68d969f7f4b6c7df8c9c9d4f390460182191d4d09be198823904dd47761b48ebd1da6476623983c907d223ba8ebd1cb269541669eb9058a3ab472c5f651d38b52451269fd3d51a7d47269f38e3a8aa306442a851c7817a110c0e151c189723f22579cfe515e546f67b891cca36f3dbc34a4af38d022bca8d9cfef213609b28d4cf5f1bd6175a8d3cb8517ba08345f751a388a6) (ReplayFast.packedGroup 6 0x5bc8fd430f82ea0c34882911126161c6c3ce8dfb22450c360ba911104a645f4323924f0a7a18d418691ed291a0cfc212868b0fc21cb418791630f59109692785df14010c460ed91d2861b094c8be81752222493c627856d06220c5ca4642538cee493a0bac253220a14f40ba90d3290e01ca129c53d0ffe05d689181750b52071c03986510cce143c2d79491220905d62ac81752246094c4e4830d0c920cc4a4682b90cf236ec8829491131a0fa49648073258649bc10c84248ab3493c1d88f84861b150c528417584a62724198948d16b220a4814830d0e8e05d41bd430d861a079488281db04a6272489187cb193a01cca4885589053094c4e48331291a2d64891871f0e2e1f2c3a08c9d06ee1bc4039833722fa194489e45598b8228b2186c25313920cc4a468b592246493c33c9027210e1c6c38f871722fa1e743e587410ca6461c64e8377220a01cc19b935f0d32156441485c12155094e5ac91230546077c12991050ace16bc6fd830d0f421c7c61582d484a7448c5ac81df054652444c685b504a61bec113807710e5094e8918b592922077c15186790e121c5c12982d518561f2c64e92c900e530ae3a38d5c96b3313c199832f291a0ae44e49123263e1c6c38f879d0f9637ec64e910511c601ca516ca2d1dd64ffc2c585910c4a0aa457e92c506112c866728b75041e33da437c4f510dd2c4e9fc87151f36404c899919b06292b2e1098b64945f0c24496497b82c2460a261c77d098523ee13a8cc4919347bc053945a88b7444c22d8c2a85330a648e247fb822e28ba39ed1af03451cee5ac8a9e8d3b00e45f445e787f607147e883f5006204e461645e587f617940e28fd107ea00c409c8d708bcb179485990312822382c68f814b184917966ba86651ae515e631e869c8a5b007487f445b883e103477643af9d163a32192c5190ab5093e68c9189047608f4160857928d20d1c19783730aa60e441d785cf08b614b430082b11e1232440af824f1b86493ca37811b038e07bc2f2832519b6243c87392088bcb2c846e98ce70d0605cc2318c8a849f116c8c48d19065e0d1c1d785cf0c020b042bc8f0902be154c2969469072207bc11e8229031a0dcc4ba824f064a1134730424f853a2c4458986830a7a093a192c30b05ae0d0c192452d8af20cbc9ef904e86870a1c24390750d0e4f1a192c28706160b5c58e86830a5649dc6a5818f06861cec39e832508f63962192c2c1281e0c9222dc453075d093e4b7824f15290c9614385e70bca1a1c72983250b3e38921d7c32f231208f41608325068e0ebc3128d6f00e10ebe1979189058208ec2bc8d19068e174c2f783af02be3c241c98f5521990ebe1979189047a0b041929469072208ec1a3818d075e116c7f78f49009e11aa22dc347065e17bc8c4823b1a3232441c985fb058215e414281a124ee0e44a34818d08b6370c1d890cf023606ec2888ca712f62afc3d588c888b70cbc8c4823d05820c942f783910aa606346e181bb0a22329c4bd841d0c0e0fdc262852c875f17bc05a82b107263d54074860508d617240f78437153e370c0dd4391a31208ec11e82c128d234641a3832f031a15b41c885d327560c942f785fb072606546488f5501d20ebc6678d8f153d0ebe0f6805b08d50e468c485cf1a323fa4160857908b6068419787ff28d20ebc8c485cf0722292c22f808327ca35ec30081db065e370c08d845f1a3214ac93b818d071a4b0c28b9197034625ec56588fa88b715b43fd4391865e1ffc2b682c10af234641a390a707220ac40ca828520fa174c22d91e692eb07944ba4d8f8a2a0304288497583be25d26c6d0cd213d31de8b590e903b616a49c64789895215343c4426f8ada09bc9f2472583663322346c64705b61c94346485d856e07fc42e92da8af71de438b8c770a8615ea6b7c32f1aad200619f88009abb05cc8244d578582475c19343498b821812163cc470fc907361978239055a2eb475781cd058e0d226a1c1c7262d34ee2a390d29a5b3574a1f841f080a2f1a692c0e91e7d311e3a3871f0e66311a667cd57018206ea63cc0f318f132fe1808651061122a6454807899731894316903927d52fbe5fc8e71042e3afa2ffd1ad0bfd2f765f78cb9184a08545ee4cb9843e084c7474bef9d662fbc10b8e68995f170c6578595223e1802657cf410c01327e332860498f71dd45be494183ca077c4a04c7188764f4a632c5e914412ffe0ef89549733071c0534a1597fe301428d8b9884d7071c135478d9bd617f239cc11702b21ce43c6913290bf217c416434b9ebe3f44233429b866218d4246856d1aa208e491a857320ae407414d9167142a1ef4796834a85130a241f94b859e7a03622b1c6530ac52e0623a8f6896fb0ff484440119ffe1d4c274848300221b625bdc03d00f2517c06b8dda897312e47b04b5d827204ec00d80b51e912d665c08b5916ba08348d384e316fd2d765e384e316f92d665c282190426492259dc1990336470a0a4c14f2372052464f4abf995e2cec5ac8abf029a2dea5accb3b16b22d725c0cc6509c6350c7be8b809857302c2028c0c97eb1fc46158bf50286053c5c0821516fd2fd66aa8be3042a2fd2615cc2b0286053c5c743e180360f82635cfef23c2020a632d1a71c61293614b94071f4524066678bb3028234ea47fc1ab14091f9e3f38a4d0812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39d423b82531d0209ec61d800d17d21db46a78001007200ec06e86c5027633ac70d8e71030203dc1788d9920e2261c297804684a739e424f8e7508ee0a7c646800f1cf608dc5eb80e51bae039c7338007093602e42ac81b90002094c87d8e7084a7017c06e82528ab339e42ac849f875239cc11b829f191a039c05c83a107e610b446c43a9801e39ec11b8bd7053e32340728dd702a239e4003849b093e2dec35c8775170239dc1d490e4853f08dc5eb800f1cf602d436186031ce602c405c8007016e0a7c6eb8ff51cce08dc5eb800f1cf6126c73c80d115ee1ac435c82430e921dd4732903f1d021b962e78ca31ced180e05880b9000e02dc14f8dd71fea399c11b8bd70936180c57b82410492090c70d8e6500b634842c68bf28d873b8c0a786f48c0708dc5eb800f1cf63b8c0a78ceb016a401a14fc23717ae00dc0078e7b000e126c0dc86b90eea126c73c80cf016a05cc24b8ceb08ea2d6211bc0070457126c73c80cf016a038c0748c8d1bae08ac739817302da33ac6cc8a2d008e39dc28c8475046e316a115c29f045639d214fce7901d2375c0078e7b000e2b7c3b7876501c6323407487dd1bad003e0038e79019e003c73a806508ee0a7c64686e701d2375c4148e7310e639c4301843d1cfe2df43b8876f0eae1d9406c86c30b32146437246039cf203ac733849b10d63a0461d876f0c061af4572486b80ca39e423b88731ce221ac372487381d2375c0758e670112126c73c80cf04f2061434f486b808239e41cd849b0a3221ac6cc85311cee316c3b3874f217226341df486b81d205b46eb48298dce03ac733829f191a39e40078e7508ee126c06788291c362f5401f48298dce10e40758007093642e469a81c28fbf28b467546e7853e32340078e75000e02e405b80b117ae12746eb8ff517da375c73c84770936033c5ea80b1017202dc7fa8e670f6209041218e65036646ac37390ac893b32345eb849d0ece1f767b785190d8702d40b98ddd18550a7e00780070936033c07180e701ca2f5c733829f093e39cc02a86c317da01e410f80391cfe33ac21b84d1013a21aa361ce79001e156673a84770936033c87b449f81c62f5c73a849b019e00f403c86b90d6a1dd473c80e51bae039c733847700ca126c06794051cee06f46cc808b030200a46b08ca6853f375c4398bd6804731ec35c400f800e003c0118c8d01c601b607388d88047126c73c80cf0046399c07680eb17ae01b4a078169a80a39da036cdd70ee21ad4414830e8047001c007829d21c610cc46c400f8862438a003ce791cfa126c0038e75001e32340b48dd701d203b45eb8e67006e008c73b806d053e3c82011c0e917ae03b473380231cf211e424d80cf092e1dbc35e87b1048627220b4c08900ca39e424d8cc5004639e423c849b0ab22f5c0758e6704f209d47388e65189e1dc43b787570eca173c73b839f1ad2127c22784e91b3214646a7832102d1156673c84790936033c43a849d80de06a424d80b50939008e74080231cce03ac5eb80ed1bae126c73c80b50fbe1dc424ec6b50fb9008e04480651cf211e424d80cf04f630ec3b686c51c3206442ac400f800e39d473e800f1cee038c5eb8e791cfa12740118e72893b2e043b787651945008e73b808f01ca375c0738e6700ca39e424d802311f63992011c05501ce038c5f6825d1a4216349d5400f9cf211e424d80cf093a03946eb80e317ae019473c84790936033c3b68c2d001d001e73e8007004639dc3618c8d185b039c66746c39cfa39e423c849b18ae1afc36186b50eea30b473380ed01d6375c5eb80d11052052c6754c579cfa001c0118e7718ae2f5c0758ccf9cce09ec13a8ca793923a0262bcca71cce03b46eb8c57061d329e14f87b098af39e423c849b019e43dc414c06f093602d462b80d0804739e423c849b016a313c3b8876f0d6a1d940118e6701ce03b407588291919315e8038700804739e413c827b04ea39c47408e6518ae39cc0118bf304562f5a62bcc5b0a32146c7588d98989f126c73c80cf092d001e73c8e7d08f2001c64680e301ce03947338c2d17ae017c6eb8e7908f2126c067876d001f003c70c8c4f0e01003e02f87710eda1ad4007800100f130b624d936d1cf1001e73c8e7d08f2126c0678089000e353c03081910d3d001e73c8e7d08f2033c0038dd701d22f5c02f8c2d1c32313e83d8d9880db2f5c01b805f1cce022473c84790936033c05b8f21092e0904121876d17da399470c806d235636641908e70800f022473c8e7d08f230b43a4800f000e503c2258e76985b126c73c80cf1f75126e73c80b907f6126c73d8411080a39cc8628e74985733ac5acca2d1ced126e73c80b909362d6473f841318552d6624d83fb235e126c05c8e8116b230ae8958e7296b339e423d80cf082a2f5c07580e31cce32349bf8ae4893739e47368e75080e39fc0758e6701c6323473c8ae50d861dd423b80cf09352b9601f8f7b1c3528b60b68d9901f234e24e4c5cf1cc926362bb81c290e71c040a5906b19d520a65eb8dd70fbb0344380814b0de91eb60b68d988deb401c67545599b32109683d8d4e861f05cc675430d9bae2f5c380814b0dea33aa129c76d1aa505d6572868282df071c3ee40738a7a05d4888825322fa0c3488280a700e618cc869830f13920ccc8a78c4f291a315c15b81e50e32) (ReplayFast.packedGroup 6 0x41c73e847700223eea0ccc16b1bad033e73d801319d62f5c01c8007019e39e20c4c42b1ebd060e044801319d6001c00080f30322400c1398c91001905b6009830e82bb05cc646414f89d21092093c6051e82164208cc01319d6066c0d080291bad03ee219808281e3517c8378b80807b00f40dc404b885e10b473f804b243d03462308168813310bc86f404797ae001c023406d97ae001c35a804781a201b464640138236001c73c80131cf6011c47e80010822107c7398bd700b201fa023c0131cf639e407883cf1ce6011c73a809901f5011e003843517ae517c35c87751702011a07dc013079e39cc07883fb1cf639e425d8007023239d421a8bd728be03ec35b4119879e39cc1fd80131cf639e425d80070d821d6407dc7870a1103c6009843f01bb503c97740cf88f22fa204cc4df09c639f48358d4e802739e425d800109a239cc009901517ad004e0098007007a517c359874d1f3e0ef473a839d008d004e00083fd082a39d40098bd6800f001c73c400b8236046407e84d4800f002c7f780071bae00040d881971a9e06640d9800b17ae050467581b5204101b646c804b9fda2bf2005c06d0096353c0058e7317ae3b8c0a0870719d501b60058e73000204c2025c0071bae418c6758c8d20f600da020c0f71ecd002e000800b07f610540418bd6801732341d8804b008201b40038dd70016035404c824117aa446204cc0071bae3d0c1c58b2517ae422ca2381971b323b8c0b88ceb0e0a1a0a036c09708d501060258bd7191a399c036874f00962f5c7338c8d008201b635f87670ee21ec461d82431d021b9473240419cce2f5c0208089000e375c3ab8bf3043e2fb410c806d19d6015c04c80cf1cea418c02f8d4f1dc610c406e8713235e3a0206ec127146d033e6758f951f3d0266675805f006203c407b80f91a9e3b8c6cc81890e263a0445b8e75073611dc1f78f9f0d820efc324856923021f643d2406d800e375c0a781411cf6353c0368e750862419401883f480db0e6c1df85771bc64192025cc8d00da012c67580071bae05c40e08d98801711ec23c8e81208e39f2003c001000e2f5c0058d4f027e4054675406d80023d22005d07b001601566cc803f82d633aa01dcfef1919003e00080828017001c5eb80010f35001e03781a90e02001c646907b0f59001e03781a9029633ac7bb8700800302c405a80010c52002c6eb829f191a038c5eb800702960c3467580511885001e14f8c8d01c62f5c0738e67000e39f40058dd71cf2126c01d8e65001e09745f6403b80be023447d400f853e32340718bd700be039c73380071cfa002c6eb81871cf211e4000862d0c5218bc06780b7164a075411f8323063a3664738808b06ea06b2006c1731bad002e05c80b5016e3d540768c8d1cce003c675800b001a00de0b88d988017002c35f80b5016e02e47aa8c8d01d22f5c01b80cf0131002e0078ceb016a02dc05c8f55191a03a45eb800109361ad406881410016353a007c0b5016e02e47aa8c8d01d22f5c01b80ed000218a4317849b1cf202c459280fb001e00ec0e58987073223640f981ed0aee16341208e7322321d441df403b81d203b45f6400f81da03a402b8bec8017040483240078016323401d8dd7000e36640b58ceb00a23de40004007800e39cc24d803b045600fc5eb8b7b0d621d240008e79016a04140b29099001d002e0038e73093600ec115803f17ae2dec35887491bae000473c80b502da05746cc8e77020a059428c8c5a800f001c1158bd6800f00ec6eb8e79017202d4037803f00da353c0058e7b00aa39d41d083f3085a001c35c877501ba39dc0ae8461191905760b987de81bb39e423a8c4e80ab138c353402982d63662005c03b1bae01b46a7818300de00fc02f80011cf2033c7e28e7508ee127407380551cce057435a8d611cca0754014808f011639dc6cc8105001500a6037803b1bae3f1473a849d01ce399c02f806d1a9e060c73c8477007e01540ae86b501ba39c401482951d010576037800117da001c0e5919481bb01bc01d8dd71f8a39d424e80e71cce39e423b803f00be126c06e86b117da001c21b858d038642e2036c001020241a201fc03b000218b431480b5164a3ec4380403b800218b431480b9016a2c940748bd7007639cc01f8fb11a9e3b8c0a090ad19d61344288850f086e2da201fc03b1ce602c405c80b71fea399c05a8f55191a03a45eb849b01a21acc35e80010c5218bc05b80b1164a2bdc01f82410486003470d8e651b32072c02d90c9047e05c480e83cd24f633aa01dc0b1017202dc7fa8e67016a3d5464680e917ae0004314862f0936033c592803b1b3201b457b8171048209246758e1b01f6015c4c390c9073215dc44b406d8076366405a80b701723d546468e79011203a45eb805f01623fd473380010c5a18a424d8b251f62353c0a0818919d61c4c740815d1ce209e403682492176386a036ce7900be000431480b50c5a2c947d88d4f006e202462c8e75008f503c73b403b816a02dc05c8f55191a39e40588ff51cce03a45eb800d0f621aec3a48f6f037a003e28c800e801b000431686290c5e02dc592824104860032007cc5b1ced00361918e64800f2f5c24d80d100da3232000c3a91ce6003c73d823717ae0a7c64680e51bae054473c80e71cce017c003849b019e02d40588b25093e)) (q (ReplayFast.packedGroup 6 0x98c3694015801a39dc73a8d4f005235a41fd839f08fa008c0098ceb01e601940078dd7011e001c00093c3025e1b6407a946102fe0b5c73e8d991ce21b2c70d804308961d9c00a81bf1cca404481283210aae059a014c00d1cee0e7c23e82630ea9008e5eb8e6d002633ac01c800d1cee39d423e80071cf2036c87c400f82da3234011800f00be4542007c00f1cf2037c0068e7708fe061c04790b102da323401b8e73004600ec01490c71d0209ec1408e6711363992014c02302da323473a802923e639b2014c00d005239da01dce7901be003473b87711e9d00de011816d191a39e40068e77000e03c48a84023801e39e406f800d1cee11fc0098ceb000e0fec0118e75006e39cc022839d01e2125c5eb877108661d3c67e8e7a806f008c73a816d00963232011c3fb001a39dc1cf800f1cf2037c23f84970ee2008c3ab8f7480531d5c6b48023801e004c01b400f801a39dc00784751cf1003e0078e7d004600f4740803b1ce206140078e7b1cfa003473b808f002633ac000802917ae00e406b803f04fe04647104029807a3a0401d8e711cfa004c675800100aa0124023802904fd01260078e7b1cfa004c675806100ca353c73a80991ce612f404240479cfa00f47408493007639c40c2800d1cee023c0098ceb00021b34352816d191a0244024816b0142366412081a1019a0a3c1528e66807f017c023403d807e003c73e803d0047008c73c403d807639c41438185001e39ec0068e77011e004c675803d17ae017c01c80d7008f3f8c0dc403d807a39cc01d8e71050e39f404c8e7500ca39e40068e77011e037ca16877501a100f601d8e71050e06140078e7b001a39dc047801319d612f401e8bd7008e01846a78173191a01b4042c00d1cee0e740098ceb008a0ef43a58749089e14640b592771b31011e0068e77011e003c73d803b1ce20614143803d17ae004c675804702ba01b61fd91f2808f003c73d803b1ce2011c02ac0df1cf1011e0068e77011e0614143839d002633ac25e80450d921d3c1de403d80be106406b8fe3007900ee0078e7b002633ac0038e7900761a745eb403b801e39ec73c80df1cfa004c6758023007639d40238e73014a3452023c00f1cf639e40008e7d02da32340488f291d02008c06f803b1cea003473b839f00aa39fc21d804680ab01548c8404782da011a02ac757014500ee0068e77091e2b2473983a1085e0fca011ce7b07f610442028e7321be39d2007ce7d001e008c01d816d1cda011e8f98c8c807739f473c800f1cea001c0098ceb00762f5c01c80d700f21ae43ba800d1cee11f424c403b8076008c0008084807f004c0ae8cea8077003473b800f1cea11f41cf80231ce600ec3b78e7901be501201dc74d0eca004c6758045001a39dc22783bf0a3215dc0e1855a8047008c1fd800d1cee003c73a839f08fa01940098ceb000e000421c84371cf22f5c73f80df007201e4010806d0d621d4c1f785991e5239c40c28ffd1cca00a671081a10051008e739800f1cea001c73c80df007610f45eb802328bd00ee739800d1cee39e406f8e751cfe00ec6cc81a116fa1dc43b787570eca036462d85990a324d4a01dc013007d003e0068e77000e3f147398e7901be003c1fd843317ae331ca2f4011a12e156a007c48f07e6004c5f8850e801b004c675800d1bae0574007800d1bae39e40678e73008e3664045818100aa00ec0088097000209cc06681a71ce20a1c13f85cf1d0101561fe847700ca1e5a023c0110002025c070803b9cf2033c73983fd08ee00346eb80df002633ac73e849702d61dc46cc8757029e1b02008ce79019e39cc1fe8477001a375c06f801319d6001c24584511cfa125c0b5876d1b32004493b8d4e806f053c02a400d9cf20034007d40f1ce9003600380cf1ce600345eb945f0d721dd406d80cf16fa39ca006c03b002633ac01b800d001e353c0838e7d0322004c67580f300c202240678e73000e000473c80d5030611e473a84891ebe32441fd8433086209cc7f1804683070ff423b86d909d21b6c3ae90ea819f00340098ceb000e118464681891cea39e406a817302e2375c6cc8f4717ae39b445486b1001e353c0088182801f03fc832400d801a3234067819b1cfa003c6cc8e7b002633ac00384611cf239cc20884bd037a14242708d4f1e9a06620dec01319d61e147ff8bab02d606f2067c19b019e39f20decd4f1f9a375a0cdc00d191a06f4231800f1b32004c6758001164a05ac6eb819b0e6906f60068c8d08c239cc0008e790142004c6758e7b097a011420880070092014c5eb8e1b28be1acc3a681e50781041600d82c922ce0282007c00d191a025c000800f1cfa122c070c5310342033484c8167005e006c08280a126ee08c41988f29051a0f5c75740a58e9e028e3b88ade801f00346468e791cf611e40098ceb08c239cc02284bd0822003c24b87710eae1d3c5c483bd1cea0e6424483f8801f39e473d800d191a112406784611ce610440098ceb008a402423c8157000e029405180df01c2375c7338f4d04b23fb46a78e651c3613840df8551095605ea006c01319d600340098ceb006e003c0678183820e39f2007c00f091239ec0098ceb1cf205c46cc8f4d1a9e060c7a88e7c8307035423c84e1030506b60008d36801f003c1fd8e75002633ac0038e7901aa05c46cc8f4d1a9e) (ReplayFast.packedGroup 6 0x44b425784b726b2024c80484b5012a039c072809b006a073ca37800f06e205ac66b4097a19a188489681610126151c31980951a8e039c04d8605047a036c01a40938a8e0cc4049809711f21a0c01280f104e209a404e8e210c0103c604b854706621a0c3ff809301e2097486640f1804a188c1988f9304da3cac04e8f290c01036e1e185c8812f024c19885470a62114404b86830662188c01293df240e0cac7c8809d01b5025e049845508a214c404b8331005e006c164832927be0cac7c88f71013a09c42a387ff1bc5024e2a38093091903860dd8d0c81b70cc4136827108e208d483c40d9a106463206bd03126a210a2068c32f1fbd033e028928c815f07fc00040a599c633d41078b7281474f347f8900c80bb153450c40458c7a1e8c2d1403f80ba302201dc03f0076276c483805510ee282201fc03f008601142e08a62807f00ec4ed805514120cec534803f008500ee021803b12a60cc40228a630ffe17042b690f508be02aa04cd2ad243901560228a6300f2238c021404580f2011402a80450086371404c4045808a010c9638078808b011450480a300f2079402186510076254c42b913d13b60cdc81387170e823ef48e640a3808a0266504803b12a6079403c807314d202644ed82c1112624a48b3833714b2055c8168a5081333ea48fd822902ae05643678a58808b079402180791f6600ec4a9833305fe0ab441f804504d22de48ea4079920e01e45284091868a31aa042cf231bd209a203cca6513420adc32593c90252220416f406d8c4a4e02023c301000101165328043008a0e4c1cb833705fe241c4d0864b27920adc44082da808b011402380558086012e17f80498ca232da023ca470085011653289a11b96192c9e48907213a000415b8045146216d403b8223242a2f9c37c8f5b0e4244dc5f1404593424f246e589070002427402180450cca294485981291ab2353410f8b7e808b010c6e58907213a011453185c52166046c5fa40458086372c483909d0aee378c09a91a10b8e2fd2021ca67007a2684320803b12a6011453186350086276c0239471248219640ed87c10e5a450c5048f6d0a8e29640ac894d0629011e2d490f507a24b4a022ca67007a029a021c03d1342299c02181db28e216cc5324043807609bc4a9403d94ce00f4504804313b601142ef80470bda29a2023c33b16a90116533803d1412010c4ed804514d2011c5318a650c7a0baa023c65322ca112445882290ada18d401d8953110a01cc5008b51246a296479981590c620c542508382808b010c4ed81c7008a298c7cc88b0808b071c021944f13b5010e01d8953038e221442b8239112629a419b902f16aa1f2c2ef87470bae0ddc14e8e33013a1ba201eca67007a276c68c8157068e00ec4a98333036a3fcc48381a9008601145344043838e01cc97e902e807b299c0e3855314d240bc3e087172052043c483403b80e600ec53185dd03c200f4533826b014d00f601d803d1412090402189a1031a276c5328a0b19364bd2021c03b14c6010c51885bb03c2177496d871b0f3a461c53240438076298c2ee804714d219bc01e8a0900e6171c40380af134100ee01e8a090086238c4d0803b14c9010e0238a69007a28245338043038e40bc3e087171416093c4ed40438086299a023c03d14120904442834d0bda276c02392af14ca299c31e85b303be1fbc03392c2808f00f4504855313420904532912725e901163298d56807f37149b4403d808a00fc4d0803d13b60ce433980731e75011601e803f13421774531804714ce1704a268a690c8e181414e8044808f1774531803d007e268432082a3008b26844ed83390e560ddc114873f203622c47988a690bbe4e9a01ec03d14ce00fc021c9a11f7e299201ec049007a011c151803f13420dcc1209055289a15b49e48e6f14d24f5c7f8833d06de3a0a01ec03d008a010a024ca630bba0114039867b03c200fc8bb89a0808f0a8c01f89a1048216a42e08a6314ca4f240f086ff25e90116319866f0ce229a452c864f106900fe0238049007e00f601e8a310b6a299201fc907008a276c8228a690cde0a8c039803e8093011c02289db208a29a433781df054601cc02487630cf61bec3a0871f044e412416a814b120d01262ee803d2592298a023c04513b64114534804513b6011c2ee8a630092299c0e38b5b062e4e7a024c0470bba298c53381c7008a276c16b824100e6177c8b288b11402112411e8a59144a29a431d902f0f821f2c3c5874705460ddc1bd83430a4214740b586192465011e53381c7008a276c0399209208a29a2022c241008a0a8c15c931f03be1c6c843879d14d251342e092f514c9011653381c714ca18f432c87c10e2e282a021c0730546241c01fd0a5117900f62ee8ebb14c500ee528864d10ba04a4483403988ee2e1201bc42d1fa100a620f8e348047077c468400f972636441098d92801b2f7c165935a800f2a642e681f11a190006003800117ae003c1fd801319d600e473c80db00f21ae43ba800d02d1003e73c800d1cee003c739800117ae001c078400f9fa2003a000c00f035a000473d8e79001a39dc0098ceb1ce601141ce8411097a0ef43a5874919450006007800101f5003e0078dd7002a065c00081b0802b39d40078dd70002353c00a84e90abe39f200ace75001a39dc1cf847d002a))) (q (q (ReplayFast.packedGroup 6 0x2c3c7d3438b8cde26d454982b70bba3e9a1c1c53d09aa01ca1bdcfb3136a0ce433586390c4a3d1454981e5210a4a043f08715202622bc54d896d039a01e419f90dd04521b42055c3390cda16a47d983b1015617044da8a9312da0adc0f392a881570ccc33586251e8a3ecc869883f036a117c055899c8027004c1a3ce43041e301219cc347067217321a3c66b02160d1a1b8d11f1a4a0e5a19cc3391f663784057436f852e37a41c743658cda3d147d981ff00023c8c14b8dcb0412081c6f480b7018e032c00e802f00660e548538ea71e7e15841fc813d251e47dc5e54339821619ac31390db06710d1e31390da86733ecc194c10f11b50c8e6e583f5055a38a45c58c3309d2308218ec1df12c10c56814807880cf20140334149a09a0334840869682870c5c0a4831502863e0218bcb631aee08644dc43158292492a188d0010c090c3e46781ab127d0c365f68665108d0bc633d90910e3e51b2175d02700f10b7e40f816b20510b6e2fa84ac85970adc80f887c8593199c65f866c85531834152c1c70cb10a7e3208f8f0f864ac41888658852b159c98581e50b5e3282149c57703ca07bc72a428f822e0a160f282d5045a130c38e42818f320794419427f8c4a1fa213dc56d21d109e62e08caa84ef43f4476426b8b82162c65593ff04c744bc820425382821f3a11fc625047d090e0078292836320740d8423f8c3e314211bcf2f146d08d60e3902e846319542e493fe8457378c0b240fb81f64512110d481053507c64db81ff1531072e6e1803a81234ffc2e08091136e2a640ff8305039507b62c6846514e5075603985010075024632a82ad06660c149ff81b521da170c14b81cb01221ffc0ea89b5147e247c32085070f9107565de85c30caa07fc4cd850700ee35b428b84cf021e2d920e5c1b5052e00020e0c2ad248d06f617f860e83730d6444941ad86621ef20d0c60123fa0d947b84199a27a4b448e641899d222f020aac5ed20361ffc8b2845f239a46b49f240c580d60b94608407993ea0554062807911d505560aa81a113ee278c0cc88eb035a06220d0c9f50c7a01d40d081db09d606b60f289f28343071c32c87c10e2e05548fc803a82ab01d40aa89f718fa06844f99263254627d20d0c07502aa27dc0e383d513ea076c31e8b6682ab194489d4075835a27dc0d08d3d13a627d42d8863d0cae1efc3c087c70f4e1d7c37e87c10ef20554039803b10a221544f1884107d221bc7c184f107660ee4079819100ea06e41118427044e09dc0fd8479074506e6079885110aa01dc63c86d30d420aec937407587d207fc2d382230442169413d848700ea15ac7fb415582aa274c2da89f482ab068401d811702aa274c0de81b911d60aa403b8b748373076c0dc89f70b8205520dfcd0b0cca348a0dec1a1023506e60d080730076055469e91d30c1506860aa81ad0342076c83b41a1835a27dc4e985bd034227d431e86570f821c5c63e82d4836315248a941ad833205520d0c155034206644fb41a193a613ec4f1415582aa23aa0c2c1e5210905564e989f302aa27dc28385b7030a19744e5418582aa27dc4e9850713e6029c2db818512720ccc2a989f9205e1f043bc8dc30341061636b87c10cae18f44fa415593a605540c241a1807601cc1db892a82ab27cc0f288eb00ee05540cdc10f210905564f981ad13ea23ac0f28fb309e60bfc36e810f05aa055438d81a90f3a20fc6fd8938830b274c4f989cb03ca23ac03b81ab021e421436e815509fa278a0c0c1e505461b5c8ae40c5818a27dc2d9898303fe0c0ca38800103ca41544f940c593ee16cc4c180c5227224e2062c9f7130607fc32085b30d5a3bd49a04079930607fc325939113c604a416f87231d2601e4475898313ea06c44f9818513c604a40ff85af033606840c080c52332501c6ac419b93c627d44c189d307d2066a0c2c5c7030906c64fa89830b823a944e989eb13c60fa4a2587da835b260c0f280a713ee27d40c28181248e371414e82ad13f243644e541a19d4a27cc4c1913b0b8e27d432781ff0b5e230c1b48e83187e35aa0cdc4fd0252179476b81c51fa23b2a0ccc5c111d6278c0cc8ea50d2606220ccc9f511d6278c4e982a9138e358a0c4c03b00e604420c2c9d30b6a260c0ff939103ca23ac03b90350445060696c8938800b346c0028cac82ff2b2c67d416d8a162484060891d173213cc48992590f821e2c0b680c1123a18dc2a492ef089211640bf86d7119d05fe48d89130a824c249ce92970d0505b6489863f018224743158565123e16ac27986570f8205fc0ed816d11ea1f2c3a3862d079e10a408586d710ca233c8a488ea82ff1e642c083b10852042c842416d814e059c2a9816c818315b4060416d924630f44754169891e212a005c4f321ae340c1ec858909ba0f7c0054167849e029a0b0d0b321060e4a0afc6270c5e12cc4e1415da8ca17341f49452829f2ec409f8b86826b003c19a412f8ade165208cc20923964bb2083c159162503ee2ff88b0812716646c5400f8126003c18b81ee801f0c5c007409b841e391a007c00f013503d60f281df12ed03c69a1832c8047079401140e5841a086455840db84262c1204dc54708b2450436783eb07e217642eb897b02be18ac142853301363632007c459001d025e2a1860a801f43342a380931a8e025c2a386830636) (ReplayFast.packedGroup 6 0x123403c833b10ee200a1c5cfd900f10e2675c8df306ea3a8a1bec6511aad039e07380a286f737046cf859f1b79038e04380cd011602345b68da301c6039c1718b9686e3317c2cf940f18cd0d3e2a182db0dda3e3c3bd8117237d0b6e0458089187106f63978fd882fb0b6c459889f111e021c045808f011a05f40c680791fb2494439881df0f1e208485781bd117105f6401889f0a82022c044817d10710c8e2fd839485b722cc16d87fd10410b6e00584f303be0b6c045808900e600ec08b8c3925821bb216dc08b011a151495d925100f10b2e1f28768841b0d3c4ea420386ae0ab44ca41699b0224020b0c883178a105461a415d86fa32e2074d45b199103668af892081373a8475b83751be100fe04d803e812b33441e793d2810b2b743414013886a0712006cfeb211a4a3426b400b801600342e38faf05624a7c51a8491003e3d24222400da48e002e00683710596002c7d98795010a004c04a8ce106521734a3283e903fe39441bd8e22812b077c4658d01043208345b890bd19e5004e1b8800d05961e5404280951f66004c6f4887107020e1c86985fb0a8e3e8c2ad80d8812b004c438838d070e3ecc33392430c4a37a472f8095157e506c69d80d8812b23f42dd85b5249a2492042c0131f6607bc8978345027202141c68abf11fa17041b240859f9e07bc1fa8fb31b960d1489781390b8203a2006c37105963ecc199928f001a02140e0809505b60fd46e582ad02c203a65ee87f117ea057204ac5c1001a4a3c3fe86330596004c33084b903820dc404284ad25ce07cc029838300163ecc6f18139095a4b9c3ca87fd01d2372c04a855b0646029647e94651aaa2dc204ac1a3038502161998fb31fde42741a2909b01564d542e280950ccd00360068fef14e5003619991db0ffa0dc41658fb30c660034a0d855b1eba3dbc2af8085055a002c1c9873b02d2414a042d1c10405003619980131f6600348bd86610b8a1e54052808501b3002c0098fb3153e0e34674939d1962131455f83e900ee048c2f38c20814b002c0098fb301b2470c8b88a4d07021cea006c00b00263ecc31980a50c9e036499191c3256e0e0452685f7001a1cea052c00b1f660e2c1c481e51baa0294a038ea9040d0e2e8f78329121e19bc1c58a3b0b990e2e2548c608713002c6718ce1273a13e402a437182360b2e165852d06e23a2402b8d0286e30b2c296800b1f6640c42a488e506de12c43e9838906e24a3c44681df12623e844a4437185961f4c47285490c660dc47b680228713002c0098fb3071a32547b5820b07e61cea1b8c8fd0a5a15241b7837109663f4c7f38d2d07073d7c2354371802615241b7800b1f6640c431987931fa243f4103873a8597484c2a484dd09ae4c842d4928f07b20ec47d9801326a212848ba88e506de370c1c48abf00f223a401190270e361e74165891d147611a446942cb91c211a4463427f80e63dcc01d41d1a09a3e8a0a1ce511c9a0ff472b40d18b5e1cda04ac3330c4a2d748d9909b012a0e4c1e3902527d9002e005827f001603440e081ee81a3002c0a185c7248e03ac06841439f66004c00581d106e20b2c1c6838311ca050a1c1d18f2062202a1b8d4071f5d07460058fb304fe074479182071b9608246f4801d016e42d4050427f8b8a09fc33341d183a23fb4165d247001507467f7800b03a2050c09580510bc1050e0098fb30236050c46e8917122a240c0ff81e5022e33520a1cabf071a050a0e8cfef1f6618cc09c813b003600c405a80c901420fe4199816117221102074c2ad03dd002e0098fb3146e29e41c588dd0c9607fc07482cb03a2002c0e28fd117c1002e7d980130716237453c864b03fe03a416581d1146e002c1c191eb06e1074619b88dd149a3c8c0e889191b420e3a005c38b1f662374074887d0e361e7453c81ff0762347448a905527a628dc1cc800b16c21034677400b8236134c005439999e60f6408d40e994f23ecc1c588dd03fe28dc0858117120603a41cc83f51fa248021cccfb30026237451b83af149a3c8c0e882971232368422d838f867e01e2074d3d323e6020c0e284d9016a03a45248a608717043c51b807714f216d40098fb3071e0e640fb83f50a5a081c1c5852d023628dc1c18be7241e2eec6818ffa873301dc2da863316ea19844d381ff16c20824a0b8c95157d0e3e51b93d3010647ac05b820906e20e2e0ff89a686e333c4679841119d90dbe9e991eb09b9050e0a18a9e863b079418e43658f563f4420e43399fde430c13840d19e92007c51a40ab84e201344c8407d852e08246f48f048027034433586270cda3d147d985c70b8202ac3ca84d909aa45fc03e87d303ee1a042ad83f506de004c74c84c4815702ac33685c10b8e034419c8f4503ca0d9471b8d0d1c8245fc30843659a1a47ac8d840ab8cda17047d989b30cda171c06880ab0cd6189c7d981ff06ca00043ca836f0d021352068c66d0b820dc42e38a3d1fa23ecc7a280d101560e2c19981b5107e3e4c0e6899c871707bc1c5891526de25821c5c1ef07d226940118e3c86e302ac2b383b1067219b42d4822c81a3447c69283711e7e03441ca407d90e201f21c1cd6717b610642068e8486f70fd41fb8033084501f626c84d500fa473a055c66d0b8219ac31380ab07060ce47a28fb306f609040f7838b137e2a8407a82b70bba)) (q (ReplayFast.packedGroup 6 0x22b431e86590b5209ea022c63f113900260be872d0e1202240468fd9001201144098ac1071e15b4128916a808b00240be872d008a076c045838f07b24f92045c17d00120794022c72d1fb2039c25d878b0e2e1e64045808f05aa0b3c958810b0c2e18643068827037a071c1c785811e6e0ec433c81210a46213a004c1cb02fa002402283d903dd01160be8717026600240ed82d502160b3c30c81cb0e1202240468f8b008a4eec40d40458f16022c047914c801305f42a481cb0e2e00241ed93e5250602a422c878b0e12022c0478089011a0112054c5490e2e0f6c941878b0e12022c0478089011a11bc0288f8b008b0114560914d10350116045808f229a228a004c17d12ae021c38b817d01ce08ac2a481cb0e5a3f643e387a70f161e64045808f011203fc30b8619056e011411e894500121d8400b826f0762071c05480e300060b342c08c8718ba228c2e783210a4a322c1a18c8281c715240438045047a005c045808f0212118465e82cd1b290026043822b008a08f401a8945056e022c047810b01f20b54a0480e32042028480490011fc202e40048ba1043236aa004c0f701f218dc073808b0b9e1744230916b272e09bc2b181c7281e22b40c1800903b22e9c10c8dac8013183430b80090b49060e099808b05d20bbc6c38daf06ea369a004c00901160dec6978d9b172a36746c28145030507662cf8da9173d038e043823d006a03e431b813306e6039c32a808b011231a463185cf0ba20c1c6379397115a0ba41b84045856e185c04381d904fa038c5b680f9202e00d48b5804504dd09f6043808b011e02346d285d901f2405a071c08708a611849f2826f008a00d407c80a11fc20cb405b80e284df09f407341d9856e185c2a480e7010e1d840ec826f08c2005c022827d814e20f2137c08f011a38ac1668cf883b302240468c81059a000a022c0e7038e021c01781d90aea14140fc88ad0bbe011207fc0e702fa1efc79887c70f4e1e2c3968717010e0b44085876101fe18ac25989450a0a08f40ec85df03f209bc0e388ad0c7a4604455834e84df04cc07380a7107a49f445588be81ff05f438b813301ce0b4408587610a92072c1b9865509b609bc07f8461061204cc045808f1b6a47dc190889b071103fe045808901fe318c084c31b1b8503fe043823d006a1c5c09980e705a2042c115863706e6195407f810918d217441f1830681ff021c11e80350e2e08ac18d832101fe0e6c13e91f4873704cc1b980e70caa0c1a13ec717059e1e2c396865303ca0d3a137c17d0a921c5c168810b09b60f3c0e587bf04de02340448c8f02660dcc82880e684df039c043808b011e02342308b311b4a176474e91f70aca405c6f288ad235203fc31e8e9b2012356c3518beb09ce1a9a115c62f056a0b440858bf104fa40720e5c13302fa1f2c3a38717010e08e42b985e30662021c24681b10472076c16782b522ce25f411541b184de076c16a810b036105f6396813306e6039c043817d05b63f64424848d0396221c2b6829b0f76071c0ea886c8397039c16d80a7038e05f43e5874710fe1e2c38b80e70116023c0e581db059e4c5430c86790a45072e0738133039645a4053438b83b61c240998089011a4eea189c7090266022404693bb10290c46384813301120c4c16d8d31102905f6375808b011205f43848133011202349de42438e2e1bac12181cb25b6411418843138f161cb4099808b011e023444391331146090c00788bf062621621a7c1330116023c04688bf2742216400788a3215e2252099c13304f3039c64e88ac8267219c3e08279069e1cb41c5848507361cb43848089011a04ca1c5c72d073e0e8c1c582db8dd60b6a1d1c16701cd0e7e007838e8737484c1c7434f869e1f021ccd2b110790d3e3c5872d069e072c1cc838f9fb221620e5c78b0e5a022c047838f1fb2072a1cccdc30e5a1c24044808d066604ce5608132871f1cb41c5cfd910910d3e0738167065e022c04788a32266370c443427984f20e443e0863523da0cbc38b86eb01ce19541a6856d1b860c4495881db0b2a4514232845f0ba643846349025065e17ec90243118116022461c882e84f309e403c425190261e2c38b87090116023c044808d03b6094416786790c32148c53a8459109d09e63e0872d1fb10936396838a839744cc42741bd836221220becc39102905ee08d8637284904ce07381671fb2204a073c0e702fa219a073c0e702f62082073c1df0546039c044808d049a06f40d581330fd906f638687452091039e0ef80e682c31abc37840e7837a05ec0f788b3011e022404688ad01ce320464391cb18fe173c645859f0b36321464485c71ebd039e0bd81ef116619440be808f011a40240e581611c56472c70f80e7179105860bd900902c1072e459817b02fa44ec7cb85c7062206cc279834f10861fe20b0c089011a11847af81610fee28f4087869a837b06f4459829d069106f6459808b01120234126870b0e1e3e3c37782d51872042c13c803a82670adc044808d0546077c099417b837a227c0be88670116023c044888f095205ec0d58802837b0e3c0de808b011201e419883990e3a1bbc61c81ca87330e6443e438f871e22e40de88b30c6601e441c8331229e4c6c29492a0837b06f41ccc10f10050e4e11c916726ee14ac19b88110bad0e3e0be8867010e) (q (ReplayFast.packedGroup 6 0x26dc54c92c307f6216c31c868514762174338867312de038c2468078817b04cc05e424d849a0244128425f8ce248c212ac0c908d90946003824d8aa6029c7fc8cb526f6195c123c7c10e2e3d4a121c7c10e2e08eea3782ea83db1a5c7f49052826b18d409a41e98b6616f44a54135826a3e92036cebb03d209ac03641e980da0556287800a80db0d242e088c50b8201b4328866709e607a417683491fe2443c003863522f2426c8978fcf026e0bf419b85fd0bbe15b487a82ab03da18c41d889c500e612840aa823b00761ddc25f423ba81a243c9124155944217a411d406d8b820554036858e82ab17041e883d902a907a60f48243014a189475d92c484873aec0528091059243a4287420d8c92480a0f6d48106a107a605282e107b2165c2a481e883d709544c440a583d602942c681ed04aa09740fec0e10c0107b605285890c6a175487085fb0d06118c13641eb814a163434081e984ce11c20dac2af28c502969f280a50b8617040da87ff03fa17ec12b8eaa836b1a0422f93cf04e1029631a93e508ca097c3414091855a18049ff8091232602742e7881914e5024631a83330d0602445cd93ff0b8607ac6c18243055a1804471820d00fe07b40da8ff303d232548508f5b21464b0c39e80a484870ab449b40a58236029211dc5cd0236489211bc073023d0556180934c823f079c0584093856e27fa022c4f324860c0c0f88000800f15b480d8007008a0d34049859520be46ac97c835481270f640034045800e0f64003901b0ada165482f92f902aa152411d880d05664732003c56d000e024c2ca4007823e17b4957901b06ba01140038f2300b2417c2b684eb228a0c0c9618caf275d047e1a68109239a34fc00e802f023e001a049c75b000f01142f6901b0ada001c1a680930b2a46ac5008354812717b4957804527fa001c1a681090b864b0c2b68caf20360d74791863518a6473422f90fd275d01162f692af0a1a170ca26400786ba17b4957830320363c8c00093fd281e001c54c80930b864b0c02240078bda4abc80d856d000e4b0c91f85c30aa9001e80d835d1e464ff4a0785ed0caa0c0c0008ed31dce167c0034155a03605548d583550669040e2ad86550a1a01cc51b84c5148634ac08187fa846b2834152400980122b32115c0091f0d0496004812483b3002469441d1801242c20e5c0090d3d06f600486a0833707940cd87c1046d060e8a2860682b30364187887b20cd05261ed89448187030c102405d80ba28a2095c11719960b4a05dc159198102c62ee86d4805315dc0c181ef03ca00a434280b103064f6c7f893cd01c616ec32780bb0256052407581888257193c0958665029203ac696412b87f604ac14940bb8d0a038c1fd91708053060c34281e50052038c05d857703de02c41fd9171037a16b40e584fd00ee060450741cb91e6244415183e91c6106f634280e307f6060ca2681e5005202ec8b8857703de02c471681cb037a39420e5c1830aee1a14a2681ef03ca38b407183fb005202ec8b880b10cca38f40dec3e90546283a05dc18312c902568f58094805302ec05881830d0a038c2bb8a1b12ce079c0f78181054638e40148e2c81771a142dd80e28163060c34280e307f6193c2bb81ef03ca16ec05880bb016a032459d83571b123e8c87181d107f617ec72a812b9cb621c42048bd08163060c49780b10396032c2f993390522075a058c12b037a02e405890330d0a060c0f2857703de002c07183fb22e22bcc342818901c507460058c9f0729072e123949903a106f632781830aee07bc005892f149a04ac5b486f316f220ec3e28bec825704ac9b541838c26193c45081830bda44f40d392b68333246c0d58a1683071a1407191bd0be617f405c899523fe1f542479339030611ac79f87f30d0a038c1fd85771b860f844e281650fcd060e1fd863323e62e440d181338cca1fd2055d1f3015504ae00586651bb1048600591a481ff0b5433c81330e35038e54680e30256070c6e28a911b8a079407f8a1d0242194c82289f1204e1c5c3a081988243074c09040ff9b8a079454c86130aa60d344b492cf01fd04ce3ce808a825728e475d8a8a82432a6418180af1361038e51c80e314962a1c2a980a6821317b407d40e3821204840e180e3150e029c1b18dc31bfa2d4c8e640e39ff204ac4f689ef0c7a0794071412b85723fe4099812b03ca1a3c52e417d82562542099ca5b0257045c63a41098242195482281d3014e0c0c0844121949628e2084c9af015e2a3a07fd2b10c29038e32c87c10e2e409c07189d881cf0d4c17f80e681f33dcc4d640e9920a267c13f8a4e81cf193c34c89930ae24792071c11705aa08bc80740e18b9e11aa054c51101c1023e774859d1da90236a0e862b0bb1022e2d792a481130c2408d81b301b203a2043c16d0255011674a8ed2801300243e082788013022400480e7049a021c42b8235008a0a92043c08703b60224126813306e60bec1b0408781160234044871702660dcc07380870536029c1cc408d80121c5c0738f270549022e00480e701161cb438b8fd90119022e04582a48113002404480e3011e0c44189838b048602a2071c08905b6077c40a40a981ce474c27580a9196621e2054d02f01cd023e004871701ce4ac416782a9101d0236958882681171c5c79340898012039c410887b114e) (ReplayFast.packedGroup 6 0x83c5914025811601d403486350c6618dc01281ef01622abc4ba89430157144c55c408b80d2022c7af867d0156523a045c069008e18cc31b808b168a107c2868b46811701a402386330c6e102405640758c6a09040f7808b00ea01a463940ad881a144c5a540ab977e119a03ac069008e02ac5a68acf23e62d2455e8bbf00e902ae03486330305022e0558241011601a431a86330c6e01cc9618aa51636092c81b8974815701a4636408b80d218d4319860680d301a433e9092810b13fc54a40698c3a188c0348085022a0e341c2808b05ea0bdc14580ad026d0216076908f035d01a60558069025618dc08d861d0c4618cc042810d06120e0417e907b026202c4556816b155502c633e80b0826318cc31b8aa701d648340dd8ae0825718dc08d8633010a0434173812b1242516c5698aa715a203ac906814715c104ae04281f90b520a7411a87c70dfa0892086c67d156a02c60758fef026211c2042c633060a022a034c637023602ac2d4829d0c6a18cc08681f900d2021446491ef03ca02c2042c633124207e414e867d0c6a19fc31b8085060a02c40f284ff012e2422034c637023619f433f863300d22b4c0428145060a0b9c56840698c6a18cc31b88c90282052c0348af8821b043431b8633124209bc08d86350c3a19fc28881bb167e2b8446491ef121e0c241c08c3d064e01e2086c637023618cc28881bb1602052c57040ab821a02ac4f0410d8c6e043431983fb0cfa19fc847811502560c141c081c7046a2c0c3e386fd023605d40b2819d02d62bd20b2c633060a0b5c14e861d0c462bc417e825303f20892095cb41038e022a08ac0c9018e1874311838d070a37e417b808a821b18cc31a8637004a07bc4ba811b28b62b52055c2b101da03ac05a8633053a18d431b830917862d04055892104de071c2dc821d11c2249c86c88f6815718cc1848af91786052c055900717ed02ae0558aea816324848258234811719f431a867f0c6618dc08d808a81572ad40a28af8811b25d456a408b9192021203ac415168501a61738ae680af2f3c6e781451a95011e51f8177148601d4058804700da0ccc156928f0156015c6f18b9b039a076c034808b13a2409c2a487150ff64684390880113320bfc77f817f0001022e03a87fd016101a603a80b1008e01b45cd81cd00ae076c03a800b09e64a3c03c8549057204ac02a404780ae011c50240578162015c502807500da002c9478333055a2eb405591cb0619015e02b807500da28f405881e506e623f40d988ff1b9a1e546e1810f0662091403c405780ea01b451e85af03ca01d41b988fd036623fc6e886651b8d011e03a806d06e6378c256805702ca0b5c0ff8dcb008d015e0ed807500da28f432180b101160b7434082610662099c12d8a3707ea015c42280690a9a12a408a8717021a023208ac7e128cd02362b387990f1615ec84287b51a3a147408a82bb073a08aa02bc33b00ad01a604689d080af076c2b386430f5e0ae44168fab02ae1c6438a85df03523cc40348d791f5a015c2728790811b11640464165933601d40368a3d0ace190c058807500da076c6f180750c66370c7d28a3900760b74252811705aa1c543518069056a01e48b3889306b60592058c08b05ba066c51e81e50b5e02c44a4419b80da01d20bbc07500da070a07dc567067e0afc32181ff0b5e200434687230e4e1b8c3d384e50b49022e33c807501f601b451e8177011607943d0871f11ce0b520bbc07500da28f415c81038cf2022c0f28b8c81f703ec29e80750c66453c007894681f701d40368a3d1bf61e8438f81e114160b54473807500da28f46fd87a10e221d1c29e8075257605dc2a0800f140501d65208075147a066c47e4075948203ec11a87c10e2e040c0ef82d50212290411a87c10e2e282c03a800f13a501d652082350f821c5c5058075148208d43e087cb0e8e1e2c1c88a39195228148248a37098a05ac28f41039292290407d82350f821c5c2b680a50b22076c17580a501f615b452082350f821c5c2c881db059e0ad416a810b021206c4198800f2586040a07dc56d148204244cd829104fe45ac0ed80fb06e60adc14f92b10e861c5438f89490e421f2c11083c9205503ee520856d04fe45ac0ed82910212266c320829f28e21f8c2d481e90122088450383c9102203ea13fc29113360a5413f81db228a02944a4427f948209fc04893a310c10a5614881091336290414f8a430fc649f44a485df0442029407d4291852229044cd86410b52441a148ca410522266c149c56d0b22076c96188608523266c2b6916b03b643a42d4947084ff250c43042218122088213ecafb0bbe311c68942798096143a137c03b021209bc13c811713664a9c5494279a08a01e411a87c10e2e4fe2137c0a7046a1f0438b904500764fe403c426b8bee1ca2099c5131dc9011601d86530266029c02280730c7209ac252913484d704241358a8684a3189431493770d22451a099c133021317b40038d51000e029408441338c9e2a54099864f153209444cb826b8c4a0e9a128ca3b0cea0a52099c64f0ca626da022c64f2586194c022824d014e13fc2e181090442001a022c64f258604cc54a85c30ca6512c0038091008904ce01d864f14f6128c32989b7153215dc09984e109c628ec0ff81e51bc22c1c5948b2f095a4392099c64f0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x136c0438309125a2e0c37b406781420f3c2a4846708ae37f47f7806701f318ac1d28bdf0ba9019e0128dfd204201441e7854927e2119c22b80e31fde03e42e590590c62019c91f8159197e028a07ccd790baa03dc184823e80cf019c0f740ed8a92009469940a39b8e2ebc10c8de68143028405180250a920f3c26d8bd308ce173c1278f39125a484430040a38a920f3c26d8bd308ce173c9f880ed002e28ac051860081db00940e78a2e814300941e7854908ce17442e793f11bfa115c07180ed0c62400402880a123963fbc8308fe9197e2fb2076cdfd079e15247f784c91e4903a698294872295039600987150e3e3e6c3e5851d046a1132071c62f1e6601442144099895e3edc04c88a5285e058a06dd007026e12cc26d40ad9046224c11c81b91e5235fa055c1e517fd01a6765804680ab151c0094027804e015413786550ada01a404880a50442163c1818369015a315475f91d91dad01a60348055008e16a40ea4069804a009c87a856d00aa011c3d48c5500d2181409380ab04ed01a6137933b21ea0ec409a865b00261f043bc8d7d00750156013806900aa15b48b58fcf1af6163432a85490d56011c18285151db101a613d802680ab009c052827a804f029c02a8027136501560238069014e516402a40b384be004a034c0a7252601a47c680a701b6004c949824d01661efc3c0891d152e2b1453b40699bde01a206dc0a7049a4a4c05987c10e2e036c8148def001e261206dc4af0a8a042c85b84d68167455c4de40b1814e01564d98fc100a902b602385b5008e16f454c40999176067c29a405f8fea011a016c3b7008d00a6012914e8027246c009819900522a3402f802d015a01b40878245150e01e416081e505aa1c7438b86ef0e820de4824833712ca481c04c815702f100a602f806d005100b602f806d005a00a60148a86805b26b40098199151a02b4936939d005902b60098a1680bf004c50b8a8b045e004c05680b3008e036c54681090bda2a1c058808d0b6e08d48fe80790f820cdc38b872d00bd036e54580ad0166011c11780db0cb613ec53740db951602b406d856d22d6076c05980470f821efc3e5920b0e2e1e043a38079059e06c430b861912ca29bc54484fb169e3ee43438f9c81b702cc0238a87016221ec2db823512ca1f043e5920b0f321d1c03c823905820cc494e832b25ba45245448f2d03b6159c1af842881670fec06080e3150e02c443d823512ca482c03c823905820cc494e832b25ba0f3c7968428815b00ec7e38a6e8133009491040138132004c5458235049a2a3405689651a862a1c3e08717038e292c0238a0b03aa484c03c40ad815a004c5458091150e0934546939d021e4422056c09900262a2c1268a8d038e4e3c5ad40138026002c13c80988027026440382ff00162a8c03680e71236156c023810f015a375403b81e5002647ac3e98bc0815b011c68784cf09a247ac4d18ec9180a100c76a401396ca004c6388aec8133026454580ad0163029c54340ad815a026454540ad849a02445258a8d013215b4056921307b231dc87890cb130102b602387a922ae1f043bc80ad0b5202c415b947103be05f2058d275133d02b602387a921ea0a4c1d880b3133d02ae87a845f2755026604c8047001613cc53789ad1236043c44581290e3a1b7c8b740998382002c28583fb01c613cc0748c61013229bc25189ad09de246a04cc6850cde01cc9cf939d01f22574717806d14e10236822808b804e01a605389b2804f0b5c0538027143d01362ba802f003a3aa42828334804f0134a26804d04de19547fc8cbb0216172401285490d0651346fe8027239a18ac9eb8b5280bf0b7c81d404d85ae029c02680690f821c5c02f40698c82430432c405f9116249a026c33d00be0a7402692b506d5017e19e86410d5201362d485fd0bbe16a419e86410131009602f86350cfe009402681ef224a07248d94025804a01a4319863728b5009631b811b004a19fc045827100d218d4319808c81173fbc02f40698c6618dc288863700d201d608b803a80d32f6431b826f0c6a18cc570808522122732030c411008d017e012805f0c6618dc0dd851115722cac1098b3680bf01a404583fb00c2152c012867f0c0a18042d482990bbe37848e5826900ea2abc58c8b0b162e46ec5848b0d00be11dc13a82e705c62ba4588818f039501d631a86330c6e25d41378b5b01e901a601286010c6a2f7c59e84ad00d1018601280ab00c201d43198ac7166e2cfc577830505ce084c59540ab80ea18cc31b85111571022e03a80250c0218cc31b91af0156011c31986370a262b0a030c075004a180430285a90c6a01846f18299011602b4319863714aa00948d08117154e2b6c1098ad8815b18d431b80ad012e294a056c1230bbe18dc13780ad1a82025c52b40ad8c3a188c19b82fd014d022e01286010c6a01842568bdf0532022c55d8b3904262cb2045c4e9004a2ccc55b8213164d018603a80250c02177c31a867f0c6618dc030806923962cf4134808b12ea09bc07a89cf09d22ccc10c8ab681172c742748b1680c3009430286330c6a172403080750c0219fc03491cb167a09a40458437015a2abc58c8b1d16162c2458b8b15166a064423c8d610eae1b02056c6350639022e012860880eb18cc31b81ba80d301a407280db155d01a60128ab31616) (ReplayFast.packedGroup 6 0x334c89e81a723a217b4a2680a50d02235c33b91cd16a2370c7b7855d221e43bc22982550bae18b412c846b223e033c2e38088819f011c06787e683333bf405341918ca60944053418f9be21994704409d813a009a0bfc365008d04a60528eae814f04a433b80a70c9e05fa094c0a70c9e002c0c7913b008e064409486688323029c327818f1eb220ec33b819103320d5c2ae8cd2833707bc023876b18e2377c01181888333002c332864f1f4617ac191419180161994327913b22e2011c03680b926be483410187f503de13343b581890046028c6ef418f814e51342e38154830b07bc590946f16be085c66a40bd817a068a0bfce172202334a053cde1014e014c070c30302fe0002053c179000e17b40f78177014e189402285d3002a3d7c30385c91caa389c2cf8e62814f47442f68cd3227a069c8e6828d233e09ac0f6409d8b5e05e2048d28b00a6022202dc331036a0bec053836080a7014c1568091261d014e02d809d00a608cc19982ad21aa0ce400a811b02ce0c5a02dc2ad00a60974070805b03f90386029825d0122111a029c33300ae2e6c156809104da09a402984631bc61b1a04ec2ad0c0202448c9809d01c20f4c2234183867621dc0be4027804e2a520bfc02703e10226013808882fb009c4904179804e2a620bbc02712e905d601387cc82df009c519416d804e27da0b3c02728b5059601389de82c7009c9834161804e4c120afc0271351057601389e682b3009c53d4145804e288a09ac02712b104ce013896e825f009c4bc412b804e26da06ec0271509036e0138a9c8163009c53640ad804e24f204bc0271265022e0138962810b16b4023405d879604ba01ec4af0025009e013856d0f76009c04b80a5004e025c04880470b7a009c13d87a90caa04ca013c655004e04d4137402780ba009c045803d0caa02140584027804e022e02e808b1b06025a045c05d046a1f043bc8717049e00f404589dd23de40a2045c03d0fa24fe44f2405d8116071c01e805d015a287c11a920b00f102b601e89fd15021fac493405d807a2a5c045809711260cdc19882c1047208d43e587470f7e3cc401e8a7f16aa05bc2ef8ea91d5e0a741bb8a1300ba0e4c02b4097815a07bc06d809703be00f432a811b23de0b5466c871f060a1f2c11a409781b602b401e897312aa16cc04b84f712c1036e056803d002a036c3e0871701ba04ac49d9029204e043c011412b802a19542e48607008e152401e921318960c2410088d081bb02b40f7801501b61f0438b86550b92181c01e81df1416391416a80dd24260c2206ec10b17e200540238f1d13f639541f489e4815b03740ef80ad046a1f0438b82d5021615b432a8a4b008e04ac1ec8d8f19a104ae0e381d481bb03742b687bb008e042498187c10f7e1e2c7988781028a0f647c2812a828b195448692750075009e00a80268287153418e40dd838e02b6525802681533e2c009408d86620b0400782392536459a01ec08d015219540468309007a15244ab8c4b07ea011c28a8e98814f208c11c81b9015a15cc8d480dc811b00f40468577046100f600a80a7046a1f040c28655007902a60538655015200f608b803c8153046c32a8309015104d62f6801515f502360f2808d02ce029c11a87c10e2e0baa098c533002502ce4528012811b15dc04680a7048608d2046c577011a003c05981350026029c11a87c104be00549808047014e08d433c814311aa04c44664143846a1f04087818482631efc3c08f310f821e2c98e854d02620a1c7e140b3801e029c11a87c10bba02ca09ac0a7046a1f040e3800f0dae004c05382350f821de49c488cb0f6e44244ad412b92e2485c009812b1f862d6c14392ff12be04c625484ed1f720b2c984412b80264dd44b8412987f619949b3864f188219940368605070e21c402b84cd238d049e27a8046822b0b1c7d6410d82c24f7207ecec91d86146c6d840f9828603e472583ff1c9d03e620284111c9103b603681ee81d32e7428d8c1481cb068c220804681c706f43aa40dd88a617bc24a40db846a009a012c02505110366012892c80f7009403d40d7804a1c0a067c0250bb503060129128814700941bf40a1804a434204fc02516ad02660129396810f00947e44067804a4432028c0252215005e0128630802b23945258017002a029c65a937b048e196a00ac017079e035c06e83051bc207c400a4017804a0f3c2a4805127e237f44ab80e31fde3c9406e84430b5205b428584f3013e119c0528067128a005c1e281f30216033c07b8087061206cc3818aff0ca60284228800f0f66026406393e8814303a42ad8853089a37546248824810f44fc2e78bac80cf01446fe8fef079e152479280dd0886142c04f802f2512360c01280a50b523fbc2a483090366057c49681f900ae3aa413285df0146419c632857901b1015e012868280a30f3c7c28549079e014405084db0c5612846fe8fef010e019c12784670892030445580e901ca08ea028c0251bfa3fbc050808700ce152402880571af2175407e80f702ba180202bc0251bfa3fbc1e7854927e2119c22b8051281e11042e580e3074a18c4329855b0c72110c2d4816d09e64084050808700ce093c7f0928901b644bc060946f00ae11343f78078810f0f3c2a4846708ae2f4c07c91e280cf009405083cf0a9237f47f780ed00ce)) (q (ReplayFast.packedGroup 6 0x41e0f683190382080207dc1c1038e3be2056c1d717fa075c0568ed681bb079408840998132271206dc00f0002171c75f81f9042208545f78e3b21363a7a067d39b124503365fc8ebd038606d475b8fd11d6902ee03b8bfc81632fe471d82191d3d02b60de8ed0814b394c72e81cb1cb1024e2e3800e81233c2c78d81c3185d014e036800e806b00d4007801d007a18ac313800b036619ac0bd8121157e0b947bf800f001606cc55f907b000e014c508808b80f2313453e4053830201e408780ba806b0524072400f80a6003c01a83d90405014e0498035002a1a14192816302f2033c007803500a6005488183091da9009e7af8088801f02440ac8133006a001c05281630ce2003c00a808b004e17743dc8f8f25d21e0c0f3811f05e20b3c0c88d5e8123001c04880b1015a036c19d80788163014c0a240ad800e024405280db02b23d2c03c40a5800e036c01a80a5251600f40078549004e19bc0568034814b001c06d807900a6029419d8144814b2a0c01a80a502ae207c39987e51f5a152c02e40ad8b0604ca04ec82b021a152c2a681570165022e003808b006a00543378174811702740588035002a003c013811f015a022a058c091006a005405880cd01ba014c01a801502f205b413e8a1081bb001c01a801502e903360038035002a05d40668035002a014c19d80ad1421033601a8015012202c60ae80ad82da05e2052c035007a152407c812a812f152401e80f90022017607c808880a7014c02e8263012d017602e803507aa41da04bc03500ba1d8401a805d012e16342e1851519a1025e02e8cab0069022601e813080bb009c0bc85af02f20174044803500a6001c01385dd242604bc045809701f602b2044c05d006a014c00a8179004e159c0bb857f0f421c7c0f785c902f2271c72a816d2562057a02ec05303de05dc0bc80270ace093c02e85c90c0e22d472a817d02da022c08785dd25f5017600a80348087031c7da40358236059c03980350a2206ec571804322b2056201ac007006a009c2ee813300ba024403c405d80a6024401a80270cea05e404480dd00ba02c2044c08903062842044c035004e19d402e816510be3d2c1d8820280bb0ae4251890b27f100d6525850d2586001c04480a500ba0fd401a80cd02f2033e0b68158806b15b407c85d9047a0154a4080570636080c1ee8034819b058c1928f10814b00ec0448a4b258615b4052815d020e056c07c83b114ea1652052c6790946059c26091df062902262b680a51496163c04889eb0b224b0c28681790762076c0d48f1302de05b40444035819e04ac066803482832f046a2814119b108ae0cd907b102d03f60f080fd038228520c9c00b0cca3fbc89091eb010615f404080b5072e006c0c98816844f070c7034225a2aa2ecc0e58bb08443078450a81c71daa36cc28d8ece83af075c0dc81cd1801075e0eb8c068427084c5fd81c71d81084e0e781c117f9080e02a80f908cd08066df8f1f0a363c620ffcb6f1a4e06e468d4171992636dc0b88d0a83fb079411341f59852146c61740f383122ff202ecfcf00b9033e06780f3025507860f08eda817f032405c80bf138107c671e8bc1038e38fa0f6cc3718322e920f4c1e91c0e38440dc8bb283d307a40e381cd177107a65d881bd1c15053e0de81cd029d04fe6b2813f1be9078676f851b1b6d04c605e813083b300f405e84d683af071c770416382c6036a09ac05501f204d20eac3fb07d9011e1f2804683a70f9c02341cf87fa011a0e6c407008d072e20280468393100c02341c78812011a0e1c40d008d070620a8046837b108402341b9881e011a0dac419008d06c6205804680ef01dc02341a98b6a011a0d3c5bb008d068e209804683431004023419f8836011a0cec503008d06661ff80468323105c0234189883e011a0c0c4fd008d05b61f4804682c3146479a40138a6a004a09ac537002504ae29c8012821314ec00940f988b2004a079c45d00250386295801281ab155c00940cf896a004a066c4b7002502f62a28012814f19143c4403987fa035401c400f801e058403983d91f09003e0b0800f004e01cc0b0867902da005402385bb03ca25fc2c24093800e036a044c15d05724b0c62240459c5a38f466c8d451b8e390c24180f309d20762003c007014e003c04480bd019e28844b68089000e02f40228337019a01b40678093289a16a40708665149a00040f7818101f2486a049c9bb12e6024c51340f9a89a03343278045017a02242fd91b72339033e2f680ce81e3011c0f793d328de0622070c0cd0c9e001c05e91a4819f0334036808928de0334327944d0b8e3104066864f0d2a51342e3808900da07bc0038a4d1ec61994023944d1ede033a066c045000e02f414b80e0808b42a402280bd000e5134066864f0cca4692067c0f91e7e34b2066c0bd000e0c0a022c0cd000e029c04481090bda44f40e98d9701e23e8c3138625008a1a0411e85d303ea122c2ae81a502ee0b6409540cd8bda44f43129004817b001c1a680a6800f022400383630ca651342d485ed23a241142a9913d19a6075c19a81a70892122c02b80cd0a7a117c2938013239a370c07580cf0b8e011c45a80bc819f19c40bc802702ee159c7b285dd015a1ce409a40898332022402b819119a647442f691cd0342095c24590f2811306642a990450322) (ReplayFast.packedGroup 6 0x16340604185809649ec1fa4183802e396c0438e56801f063c007404d844a003a022c045001d000e001804c82fb000c7e541798006408a0bbc003061d05d60018cbe82e3000c632416f8006446a0b3c1b7001d059665b800e82c7000c0d6415f8006263a0aec00308e5056e00188f082b3000c833415580064e4a0a9c00311dd00660018018829b000c4a0414b800650320a4cf45001d051e00193cc828b000c9e8414380064ed20a0c003250904fe0019386826744ec00741319f5e003a097d2f3001d048e0018fb682433e5c007410f8cda003a083c667001d03f6330800e81ef194400740f58a16003a076c00310c5039e001836c8187000c1b440af8006287a055c00306cd028e00181ae8143000c47b409f800623d2043c665001d01b6335800e8093003c00280490ca244ec08d4021810e030a002c00f013e171c001800f0146028404f80170076128c0368073060232fc7cb84f309821dfc38f831501560cc41be8003001e028403680a300e6027c00b8cbf1f2e13cc01d84a3098202ac30282af0efe1c7c18a83011a4e008480c835901463d5c2fe8491000902ae0f7946f19bd028e0078d2700da29dc2d78a788143003c5e9809f801e027c69381bf0142028c68d81c318e22dba051cfd10143003c04f8d27037e345c0da819916de346c8f98382813f028404f8cff0146345c0cf887116dd028e2d480a107421e32050c5a91a3607fc0d881a11a463f9468b409f813e345c0cf81c516dd027e86392b2811b000c180406380062842024c0030602005e0078003009238fc031806d002a079483380168093003c0018063000e01b465b85c7245a07bc31480490662416c0f5860480fb004c095848b117501a60078003058a00bc328820505f24eb49cc40498006012400c8a5e80c7018c76e807d00d23b4203ec07d038a300203ec0631dba06d47e88ec480d3070c0cc8c0127a63b12031c50f000606cc00180631da201246fa891302da3192031c00f1ebe0124871917113563b7a024c00300d2012403e8c0102a2052c84a8edd1a16010407b805f20d23d7c83d900703c20324059927b07e50126007807d18020124031407d80de37d403e8edd028e05346b2900b1a1501f6007807d00de142c046813f0236342a046cfef201641ec0b8407d80de47ac04080831a16006c05a8137027d01be00181b280c7000c0318069836637d2031c06f029642548188d0a804f437c013405ba5be003a028c00f00da2a5c0d38003124601442a48a7d189601dc54d834b281a06cc0b68bb080a3003c0368a9700e600ec016828e809715247e88a4480734f4c8f580a8804b048400740178006046c8f787248017000c0468de300b5000e007800b002e13cc00180250b7e00ea012c00f000601b402880628007003c01282ad00da012c04f82ff236a426c034800b08663fbc00b811b00ea51bc0018cdf19aa337403e859d0071027e04f8025001e012c17f8de8813f005c012803b001e012c00b811b0016199403682ad022e0612012c00f004a012a03ec00f009607bc00b811b0016199458f8ce523de08dc4654063801e012c17f800b09e624c45bb806280a3003c02580510015018e00b80aa8097003c00b800b0a1e012c00b80630b9a0ca403e80ae80c7003c00b811b01ea0284031804b01d9018e0078017023603f4684800b01ea02840738007024613a468790b9109a018c21e843921864ffc04f80a281db003c0058017023603d403e800101da039c25184f300e613043bf86e1194a054c8988139041e0ccc8978cd881fb003c0058017023603d4050843308622d944038d11043e085c67d8de9000103d600780e701da128c00584f3002e01cc260877f0e3e0c540c6883111bd03b600b803a81cf003c00b811b01ce03d448180ed27fe171c05040ed801e039c00b80f50236253c0ef80ed19b103d60738017021e240a073c117001e01a400b811b00da171c9ff81ef063a3362050c0e7014101a6034800e81cf4f4c04180811a0e342c05c801f039e0fcc68440ad805a0a12051d46f19b1028603b8b64813f003c2c9866880e30c94067834680d3005c0aa40518cca4ffa00bc00f002e01441c382e080a3003c00b8025993e002a00bc00f00160094266850b1fa2005c8f98d831112118405a92bb000e42e488b82210111005e6c18017001e0094005850b27a63f44056800f004a002c28593d31fa201b40f784cd09a2131c32f822b014201445f64017801e002c285802527a6201c01b801700da07bc01181f0802f003c4038025006e002c07386510a164f4c26684d1098e01b41158c9500f6005c0518070802f003c42681ef0ca2005c04f87d720ca03d40594025801e002c28580250326003c03480a9004a002c332850b000e0c9402f8f5f07ee0fd40648031284603f2034c00f0016142c01281f707ea199402f4025801e002c2858899001e002c28580250cc601a207ac141246e050c07a4025801e002c2858dc30d02201c1978025020e03247af848f0112445c0744025804a041e07d810702223c0a083c107023f067c0d08c1e81f703ec0de81a3039a304a07dc0fb183a073c61241119e1a07246184107982e085c10e821f1d0e392c7ed8eac81d3041c08680e90222067c0fa8ba282233bec28d8db881d306f40d180e8821b04340de81a318350436617819f1e01))) (q (q (ReplayFast.packedGroup 6 0x2c8ad80310bbe014c01a81ef008601dc5e6804d03be50c2026c5df006a014c0f7803100ee2f341608045009a0c72022c03300ce18040a383f28087002c02981ef22b600c4342830b116a011419d814d00863942022c8b50bbe00d402281450c010116018802a8017177c8ad804f001601146268062808b00d4027809300620112005c5df22b600d402780930062002c022c04500ee0132022c3f7090202fa01ac09310e21802005c00b005b014c53b400b8bbe456c0278093006216a401685d3293e451c7af800b008a275c2a4836f006900b62ef915b009e024c01885a90c5600b42eb82390017159c0058055045a275c08590da805b18ac02780930062174402b800b80a60ec401687930016275a02bc0310b52015402b854909ae042c666405781263aa42d489d7066201dc14081290df60a740fe405582263332027c09300a6015403c82c122ce00a411c804f02ae15242eb89030f2a11240708915005a14fa02ac09300a600c402a85d50bae18ac2b28057122a217c1d8802d0f26240a02bc2b900ae0cec7a580f880af11240508103014e03e202ac053013e08a47d481e51239013e160889322ce08e4014833702ae175c29e902d01c101360b68181184101265dd859f178d01162b3802d022608b2021c16d00c501062ef8130807f0b5c00c4001818a000201bc2e7000100ce07e80008063021c000402f81ee0062010c0990121007e00f81cd037a2daa00fcb75038e347a00ec1cd037230ba00dc00f023900660468000802f005c08d81df00e6014c037824103de2b5c66192e102b1005e0ad85cd00a647bc2d788370ace05cc6a440138002039404380fb0091000600380008007018c0d589128003006407b81650032006c001850f01ee004c000802f00660b0c1fa911500be131c03d4013803600842bb80cb07ee017c2f882a701e1000600b8019003600842bb80f7040a004c0f9801d05f2059c160817d00020fdc109401d8032004c001850f003600842bb907b003a00c4080806907ea459c078805e803b41ec09b9069019202cc1fb805f20860882009c0030a1e006c00f83f507b6017a000c003004215dc3b5801901b2000400d80f70156377c0b3807102460504009401b803203dc0418081016e02d400e801b040a04dc88a80e705e50086029801901ee059448e80030a1e006407b8021064a010c01e80bd00f64794091807d063e41ec06b40218006143c549802114ee05b404c808900723d7c05d402194ee01dc0b68c05038a3b5200cc003006e0064859903101ea00842e68171199100860038003006e00648c7941b210604ec09c8031007e00bc063820b01b603241fc80930002023c02090b3206203d4010814b199101062a68134807f00dc00c813b027200bc063820b016a42cc8419031231e001c06d815d020a205a01bc019006e00640018b5d002e463ca0d935104260104859803f08c2205a009c055002500fe1108108806f0fd41fb8031019204f200cc003007e03d4037801923e647ac0418081007202d400d9423102d0066001803f01ea00640fb84d107ea017a00cc053000e00fc0378ddf006e076c0f7928b00f2006406187af1a0a05ac6f64037800600fc022800100de377c029800701ea2fb457e80710bf602a405e802700ae066c19880c3006d0116001806f1bbe014c00384f301de0a5c6f48209280e372c0588273008605bca2481e5008900fe029803f00de046c03a8cc902e205642d780931a2100fe28780028043243c194833d02b5000e02d8017009e00840018891019900de00091c9007e054a010c07f23e6000c0a4810f00da005c06980f70396033479f80371a4a02dc85c813f1daa008404d8209009a11e40c38001050603b40e840cd8396018403680f702923b041fb815f01d101fe079810e809f03340bf400380a6016c087806d01ee01fc30091af280e005c76980cd039e3b1c79f804f000607cc64b407f821e016c00b80cd01d6224403f8ec7003e073c5d440f3819a005a077c207041200cc85f40e78582039a066c0ef019a00dc0798ed281df03bc030818917f503be76381c1180503a60e58ec10922123c7668050819b072c0e38c0281570be417982c102a9013675b81cb1d7900ae026802b0312072c605404d981a3bb40e18ef08057303c0e38eee800700740408002804337dc0e58df08007008411e801d005600bc80b8003017200cc1f9806f0bb2039423080ee800702e401983f301ca03a40bf802b0a9217ec0018056804302e401983f30042014c43480e480430074019802b009a3ccc07b80b907e601bc05a802f000e050c2b080e5012204dc17e8021007a132c55f80ce814b014c0f78007019e008c052404d80de001c05a80b7015600bc09e808d019a062c00c400f8b5201340c481c7001d03a60298868812302440748c23039630ca074c189038e3c4204cc54d00a1016672b81c31c9d0126088818c800b012400280e900b247ac0c280e480b300141d88017009205d407481070b5247ac04c804b00a601642b28dc30ee604741168158823b2ecc1138e0c80b3005c0ba800500b205ea074c017000a0124043811f21c60fd47af91eb0062007c1d683a10756023408e83f7025e0224064816101d1047e00b91eb010e0444839818c8223047c088418d982e3c0c0dc8ef2813317e42c380988183) (ReplayFast.packedGroup 5 0x4f4c6ff401180de00147088e0b0396073c70a8fe51c09003e042805302b1003600a80090172020a004c015001200144e3400980de00140f48009000e0c940298015000a000c0b88159013205b40428f148013017403780050012123c06a8493001a07a4001814b02e205b40058f171e1e06f4613400d800a03d45354009800e025a002c033026601bc007800d000e42e40118031000a0022007c031009500360008019058200cc006852d001e05e40518c95032e27a2007c00d0216006400280310b520004009801b0762132c0298159025e1594116400d800a00c42a4800103b2004400e819520f6003455f800e803b000400c801106b6031c1608033003e065c00e401f8062152426e800100320b04008835b240e41fc4448005003e00dc405401f800200641ad80c7058200cc00ec11905f90046018854909ae12cc0ec8007000a000409b80a3157e0c94007c0290149002600d80210005001601880948003001c00a801901ee000405e803d007201bc03c8051000a041c007801309a200242a5801d003e244c008809e803b41ec0d2933702550046322807906760452004c0f7020e00e400984d103d20b5c059801d02ae41ec0c3801f1226027c2a7833b013a47ec5f294370542086410d8009171d003e01e80bd1ebe0044044400580de014400c8079000200e401e80bd01ee00c40ec84d5021603040138005001e037c011812320d600ac19d834100c6027c03b8181111a2e2c61081dd03c6011c0e98124804702f401e8031211a008c0ec400180de000404c80cf0116018a000c035064a383c00080251c0600c403081c10a920dbc5da4001806a0c9470793d300022edc01881891c25000600c93d300a201e407b810709a2010404c80cf00c60cec00081a7005901069e983251fa20076020801d1e1606f461140419e3e30dc0e38f14806b0c94001809900824f4c01a8fd102e205b40d48f14806b000c19280310a9200d2020c025006215241b7803593460082012c0251e3e3c0408681a1038a3c2a012c025034604340e681c51ded009678381c1039e30dc0e28f148023123c7af801080474a34059401f8046007c0b4402383d236040a7806a8017002c8ad803300620092005d15b0b52177c00580430082014c01a81ef008a0134011804f00922f1c0fc816d0332088c37d82811229013e0f7803103120162026c5df22b6002c0208043008a014c0f78181063a01340a881c300de3722026d15b0016010c020805303020c742ef804503de00d40248aa90c01010e8ad80930016456c01885df0086014c01a802303de2f340268e51008b22d41608044809b16a40e381828087)) (q (ReplayFast.packedGroup 3 0x333400182d5076a0eec38a871d0e3e1df400789190126159c251820d0c36130415a84f3024203dc3128935131623040b1400f8fc21e94321800b0d121684009800f09464612009c2bd094e1a8a006c011005e0024006401183ca03fa006c1e5001a34741d882d50e3a1df43db8202801f1f843d2800b0d1216842d1848300ca07ec07181d4801b1e7c3d0877d0e3e49c2004c4f302420672002c0010075000e0d380ac800300540048871001200541a291f3001a0fdc00280010022000c0b8800f02da395464c8eb3049204b40bb4011802a00341fb800900de00440098e07036206847068fe51c01004e03781a3039a) (q (ReplayFast.packedGroup 2 0xc54b40098002014c01d81170a86000c00587170ef220c41688619098213cc00680f70011003602989b28017002c32187e10d160cec006800f003100260048121024e2452007c337112601e2006c003001a014c4b5400d8002005a001c005022e00fc006800703ca034400885af03ca42142b386750bba) (ReplayFast.packedGroup 1 0x314f2247c0298a93000a037400080728007001c0018053015d001e004800700a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30816 : (runProg 6 (evenMask 217) (s30816,get4 s30816 0) p30816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h112 h115 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30816 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4022 u48 48) u76 76) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5586,Z943,Z943⟩,⟨Z1821,(R (R Z6843 u28 28) u104 104),Z1821,Z1821⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z7463 u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4562 u48 48) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5806 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z6947,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3209 126),(R Z7596 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4844 u76 76) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6334,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2256,Z7124,Z2256,Z2256⟩,⟨Z3519,(R Z7809 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),Z5423,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z6753,Z1637,Z1637⟩,⟨(R Z2584 u58 58),Z7290,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4227 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5633 u48 48) u112 112) u115 115),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1837,Z6865,Z1837,Z1837⟩,⟨(R u121 Z2952 121),(R Z7496 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4624 u48 48) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u20 Z1187 20),(R Z5856 u115 115),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2083,Z7041,Z2083,Z2083⟩,⟨Z3319,(R Z7690 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z4887 u48 48) u76 76) u112 112),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1487,Z6398,Z1487,Z1487⟩,⟨Z2319,Z7157,Z2319,Z2319⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R (R Z5466 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z6773,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z7332,Z2634,Z2634⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4352 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R Z5691 u48 48) u112 112),Z1076,Z1076⟩,⟨(R Z1866 u104 104),Z6888,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7527 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4692,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z6031,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2159 u58 58),Z7064,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3378,(R Z7741 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z548,Z5241,Z548,Z548⟩,⟨Z1568,(R Z6562 u28 28),Z1568,Z1568⟩,⟨(R u62 (R u14 Z2358 14) 62),Z7202,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3615⟩,⟨⟨(R u1 Z823 1),Z5508,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1738 u38 38),(R Z6796 u28 28),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u120 Z2703 120),Z7396,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4422,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,Z5767,Z1113,Z1113⟩,⟨(R u102 Z1957 102),Z6920,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3106,Z7565,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z344 7),(R Z4807 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,Z6154,Z1369,Z1369⟩,⟨Z2196,Z7091,Z2196,Z2196⟩,⟨Z3439,(R (R Z7761 u28 28) u104 104),Z3439,Z3439⟩⟩,⟨⟨Z644,(R Z5279 u107 107),Z644,Z644⟩,⟨Z1595,Z6735,Z1595,Z1595⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z7249 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3658⟩,⟨⟨(R u20 Z877 20),Z5550,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1762,(R Z6813 u104 104),Z1762,Z1762⟩,⟨Z2842,Z7421,Z2842,Z2842⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4030 u76 76) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5610 u48 48) u112 112),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1825,(R Z6847 u28 28),Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z7470,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4570 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5818 u48 48) u112 112) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6957,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3232 u64 64),Z7608,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z436,(R Z4862 u76 76),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6354,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2264 u48 48),(R Z7130 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3528,(R Z7823 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),Z5429,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,(R Z6759 u104 104),Z1644,Z1644⟩,⟨Z2590,Z7299,Z2590,Z2590⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5642,Z1023,Z1023⟩,⟨Z1844,(R Z6869 u104 104),Z1844,Z1844⟩,⟨(R u121 Z2957 121),Z7501,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4652 u48 48) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1217 120),Z5962,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2095 57),Z7045,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3333,(R Z7695 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z503,Z5208,Z503,Z503⟩,⟨(R Z1497 u125 125),Z6423,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2325,(R Z7166 u104 104),Z2325,Z2325⟩,Z3579⟩,⟨⟨Z758,(R Z5479 u107 107),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6779,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z7346,Z2666,Z2666⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4383,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z5700 u115 115),Z1088,Z1088⟩,⟨Z1871,Z6892,Z1871,Z1871⟩,⟨(R u57 Z3032 57),Z7539,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4772 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z6070,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,(R Z7072 u28 28),Z2166,Z2166⟩,⟨Z3385,(R Z7745 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z555,(R (R Z5251 u48 48) u112 112),Z555,Z555⟩,⟨Z1581,Z6646,Z1581,Z1581⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7211,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3620⟩,⟨⟨(R u65 Z843 65),Z5513,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1743 102),Z6800,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2716 u84 84) u115 115),Z7404,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4448,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z5773 u48 48) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6926,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z3119 u128 128),Z7581,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4818 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,Z6178,Z1376,Z1376⟩,⟨Z2207,Z7096,Z2207,Z2207⟩,⟨Z3451,(R Z7766 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z651,Z5290,Z651,Z651⟩,⟨Z1601,Z6740,Z1601,Z1601⟩,⟨(R u57 Z2521 57),(R Z7254 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3668⟩,⟨⟨Z897,(R Z5558 u107 107),Z897,Z897⟩,⟨Z1773,Z6817,Z1773,Z1773⟩,⟨(R Z2850 u56 56),Z7437,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4196,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z974 20),(R (R (R Z5618 u48 48) u107 107) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1829,Z6854,Z1829,Z1829⟩,⟨(R u57 Z2943 57),(R Z7481 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z5826,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z6982 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3255,(R Z7623 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4868 u76 76) u107 107),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1470 u30 30),Z6366,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7135 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3534,Z7827,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R Z5434 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1655 u128 128),Z6764,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2608 u118 118),Z7307,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4332,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R (R Z5665 u48 48) u112 112),Z1051,Z1051⟩,⟨Z1852,(R Z6876 u104 104),Z1852,Z1852⟩,⟨(R (R u121 Z2964 121) u125 125),Z7515,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4666 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),Z5978,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2117 121),Z7051,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z7714,Z3351,Z3351⟩⟩,⟨⟨Z518,Z5216,Z518,Z518⟩,⟨(R u126 Z1535 126),Z6471,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z7178 u28 28),Z2336,Z2336⟩,Z3595⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5486,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1712,Z6786,Z1712,Z1712⟩,⟨Z2674,(R Z7354 u28 28),Z2674,Z2674⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4393 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5754 u48 48) u107 107) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1899 102),(R Z6896 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z3048 121),Z7548,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4778 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6102,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2177,Z7078,Z2177,Z2177⟩,⟨Z3422,(R (R Z7749 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z564,Z5269,Z564,Z564⟩,⟨Z1585,Z6714,Z1585,Z1585⟩,⟨(R Z2423 u48 48),Z7220,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3641⟩,⟨⟨(R u65 Z851 65),Z5524,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1750 102),Z6804,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u117 Z2764 117),Z7409,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4484,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1128 u118 118),(R Z5790 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6932,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z387,(R Z4828 u76 76),Z387,Z387⟩,⟨Z1386,Z6226,Z1386,Z1386⟩,⟨Z2213,(R Z7102 u104 104),Z2213,Z2213⟩,⟨Z3469,(R Z7787 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5297 u48 48) u112 112),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1605,Z6744,Z1605,Z1605⟩,⟨(R u121 Z2542 121),Z7270,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩,⟨⟨(R Z913 u84 84),Z5564,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1790,Z6833,Z1790,Z1790⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7446 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4220 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z982 20),Z5626,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1833,Z6859,Z1833,Z1833⟩,⟨(R u57 Z2947 57),Z7490,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4604 u107 107) u115 115),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1174 71),(R (R (R Z5845 u48 48) u112 112) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2053 u38 38) u56 56),Z7020,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7648 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4875 u76 76) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1478,(R Z6382 u104 104),Z1478,Z1478⟩,⟨Z2295,Z7152,Z2295,Z2295⟩,⟨Z3566,(R Z7835 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z739 71),Z5446,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z6769 u28 28),Z1659,Z1659⟩,⟨Z2619,(R Z7322 u28 28),Z2619,Z2619⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4343 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1058 117),(R (R Z5680 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1859,Z6884,Z1859,Z1859⟩,⟨Z3018,Z7520,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4671 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6014,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2131 u107 107),Z7060,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3359,(R Z7735 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5228 u48 48) u112 112),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1554,Z6522,Z1554,Z1554⟩,⟨(R Z2346 u125 125),Z7195,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3611⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R (R Z5493 u48 48) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1727,Z6791,Z1727,Z1727⟩,⟨(R u20 Z2681 20),(R Z7372 u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4399,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5761 u48 48) u112 112),Z1105,Z1105⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6900,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7558 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4800 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z6118,Z1358,Z1358⟩,⟨Z2186,(R Z7085 u28 28),Z2186,Z2186⟩,⟨Z3428,(R Z7753 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z609 14),Z5275,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1590,Z6731,Z1590,Z1590⟩,⟨Z2443,Z7225,Z2443,Z2443⟩,Z3647⟩,⟨⟨Z859,Z5543,Z859,Z859⟩,⟨(R u102 Z1755 102),Z6809,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7416,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3877⟩⟩,⟨⟨⟨Z163,Z4511,Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5797 u48 48) u107 107) u112 112) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6939,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3191 62),(R (R Z7592 u28 28) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4837 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R Z6310 u28 28),Z1391,Z1391⟩,⟨Z2246,Z7112,Z2246,Z2246⟩,⟨Z3508,Z7801,Z3508,Z3508⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5312,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6748,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z7284 u104 104),Z2576,Z2576⟩,Z3708⟩,⟨⟨Z917,(R (R Z5571 u48 48) u112 112),Z917,Z917⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6839 u28 28),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u117 Z2866 117),(R Z7450 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩,(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4023 u48 48) u76 76) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5590,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,(R Z6844 u28 28),Z1822,Z1822⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z7465,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4563 u48 48) u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5809 u107 107) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z6950,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7603,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4859 u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6342,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2257,Z7126,Z2257,Z2257⟩,⟨Z3521,(R Z7810 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5424 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z6754 u28 28),Z1638,Z1638⟩,⟨(R Z2585 u58 58),Z7293,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4232,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5636 u48 48) u112 112),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1838,Z6866,Z1838,Z1838⟩,⟨(R u121 Z2953 121),Z7497,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4627,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z1193 20),(R Z5868 u115 115),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2086 57),Z7042,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,(R Z7691 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R (R Z4888 u48 48) u76 76) u112 112),Z493,Z493⟩,⟨Z1490,Z6406,Z1490,Z1490⟩,⟨Z2320,(R Z7163 u104 104),Z2320,Z2320⟩,Z3574⟩,⟨⟨(R u71 Z748 71),(R Z5468 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z6774 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7333 u28 28),Z2635,Z2635⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R (R Z5692 u48 48) u112 112),Z1079,Z1079⟩,⟨(R Z1867 u104 104),Z6889,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z3029 57),(R Z7528 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4704 u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z6038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u58 58),Z7068,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3380,(R Z7742 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z550,Z5248,Z550,Z550⟩,⟨Z1574,Z6622,Z1574,Z1574⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7204,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3616⟩,⟨⟨(R u1 Z825 1),Z5509,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1739 102),Z6797,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u120 Z2704 120),Z7398,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4441 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z5768 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u102 Z1959 102),(R Z6922 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3107,Z7566,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z361 71),(R Z4812 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,Z6155,Z1372,Z1372⟩,⟨Z2198,Z7092,Z2198,Z2198⟩,⟨Z3443,(R Z7763 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z646 u78 78),(R Z5283 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1597,Z6737,Z1597,Z1597⟩,⟨(R Z2453 u107 107),(R Z7250 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3661⟩,⟨⟨(R u26 (R u20 Z878 20) 26),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1765,Z6814,Z1765,Z1765⟩,⟨Z2843,Z7427,Z2843,Z2843⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4032 u76 76) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u115 115),Z5615,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1826,Z6849,Z1826,Z1826⟩,⟨(R u57 Z2940 57),Z7472,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5821 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z6958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3233 u64 64),(R Z7613 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4863 u76 76) u115 115),Z440,Z440⟩,⟨Z1447,Z6358,Z1447,Z1447⟩,⟨Z2282,(R (R Z7132 u28 28) u104 104),Z2282,Z2282⟩,⟨Z3530,(R Z7824 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),Z5430,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,Z6760,Z1646,Z1646⟩,⟨Z2596,Z7300,Z2596,Z2596⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R Z5646 u115 115),Z1044,Z1044⟩,⟨Z1846,Z6872,Z1846,Z1846⟩,⟨(R u121 Z2961 121),Z7506,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4654 u48 48) u112 112) u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,Z5966,Z1222,Z1222⟩,⟨(R u57 Z2100 57),Z7046,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3337,Z7705,Z3337,Z3337⟩⟩,⟨⟨Z514,Z5212,Z514,Z514⟩,⟨(R Z1498 u125 125),Z6434,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2330,Z7167,Z2330,Z2330⟩,Z3589⟩,⟨⟨(R u14 Z770 14),(R Z5480 u107 107),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1700 65),Z6780,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z7347,Z2668,Z2668⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z5701 u115 115),Z1095,Z1095⟩,⟨(R (R Z1894 u38 38) u53 53),Z6893,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z3033 57),(R Z7541 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4774 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),(R Z6082 u104 104),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2171,Z7074,Z2171,Z2171⟩,⟨Z3386,(R Z7746 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z557,(R Z5253 u115 115),Z557,Z557⟩,⟨Z1582,(R Z6674 u104 104),Z1582,Z1582⟩,⟨Z2401,Z7212,Z2401,Z2401⟩,Z3632⟩,⟨⟨(R u65 Z845 65),(R (R Z5514 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1744 102),(R Z6801 u104 104),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u117 Z2757 117),(R Z7406 u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4452 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5781 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6927 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z3120 u128 128),(R Z7583 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4819 u48 48) u76 76) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1377,(R Z6194 u28 28),Z1377,Z1377⟩,⟨Z2209,(R Z7097 u28 28),Z2209,Z2209⟩,⟨Z3452,(R Z7768 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5292 u48 48) u112 112),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1602,Z6741,Z1602,Z1602⟩,⟨(R u57 Z2522 57),Z7263,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3670⟩,⟨⟨Z909,(R (R Z5559 u48 48) u112 112),Z909,Z909⟩,⟨Z1779,Z6823,Z1779,Z1779⟩,⟨(R Z2851 u53 53),Z7442,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z976 20),(R Z5619 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1830,Z6856,Z1830,Z1830⟩,⟨(R u57 Z2944 57),Z7483,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4598 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5838 u48 48) u112 112) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R (R Z6996 u28 28) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3257,(R Z7625 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1471 u30 30),Z6367,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7143,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3550,Z7828,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5436 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1656 u128 128),Z6765,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2610,Z7309,Z2610,Z2610⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4334 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z5670,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1853,Z6878,Z1853,Z1853⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7516,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4667 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),Z5986,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2119 121),Z7054,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,Z7716,Z3352,Z3352⟩⟩,⟨⟨Z519,Z5220,Z519,Z519⟩,⟨(R u126 Z1541 126),Z6506,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z7188,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3596⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z5488 u48 48) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1714,(R Z6788 u104 104),Z1714,Z1714⟩,⟨(R u20 Z2675 20),(R Z7355 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4394 u48 48) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z5755 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6897,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z3057 121),Z7549,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4779 u76 76) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6110,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2180,Z7080,Z2180,Z2180⟩,⟨Z3424,(R Z7750 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5270 u48 48) u112 112),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1586,Z6715,Z1586,Z1586⟩,⟨(R Z2426 u48 48),(R Z7222 u104 104),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3642⟩,⟨⟨(R u65 Z853 65),(R (R Z5525 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1751 102),Z6806,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7410,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4486 u48 48) u112 112),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1129,(R (R Z5791 u107 107) u115 115),Z1129,Z1129⟩,⟨Z1977,Z6933,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4830 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z6254 u28 28),Z1388,Z1388⟩,⟨Z2242,Z7103,Z2242,Z2242⟩,⟨Z3501,(R Z7798 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u14 Z663 14),(R Z5298 u115 115),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1606,Z6745,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7274,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3694⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5566 u48 48) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),(R Z6834 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2859 120),(R Z7447 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4223,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z983 20),(R Z5627 u115 115),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1834,Z6860,Z1834,Z1834⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7491 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4614 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1175 71),(R (R (R Z5846 u48 48) u112 112) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z7037,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7667,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4876 u48 48) u76 76) u112 112),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1481,Z6386,Z1481,Z1481⟩,⟨Z2310,(R Z7153 u104 104),Z2310,Z2310⟩,⟨Z3568,(R Z7843 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5447 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z6770,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z7324,Z2620,Z2620⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4344 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1064 117),Z5686,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1860,Z6885,Z1860,Z1860⟩,⟨(R u57 Z3019 57),(R Z7522 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4676 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6018,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2136,Z7061,Z2136,Z2136⟩,⟨Z3372,(R (R Z7736 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5229,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1557,(R Z6534 u28 28),Z1557,Z1557⟩,⟨(R Z2347 u125 125),(R Z7197 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3612⟩,⟨⟨Z811,(R Z5494 u115 115),Z811,Z811⟩,⟨Z1732,Z6793,Z1732,Z1732⟩,⟨(R u20 Z2682 20),Z7375,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4400,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z5762,Z1107,Z1107⟩,⟨(R u117 Z1911 117),(R Z6912 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7559 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4803 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),Z6126,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2187,Z7086,Z2187,Z2187⟩,⟨Z3430,(R (R Z7754 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z612,Z5276,Z612,Z612⟩,⟨Z1591,Z6732,Z1591,Z1591⟩,⟨(R (R Z2448 u107 107) u112 112),Z7232,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3649⟩,⟨⟨Z864,(R (R Z5544 u48 48) u112 112),Z864,Z864⟩,⟨(R u102 Z1756 102),Z6810,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7418 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4512,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z6941 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7593 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4839 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z6318,Z1392,Z1392⟩,⟨Z2250,(R Z7118 u28 28),Z2250,Z2250⟩,⟨Z3509,(R Z7803 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5419,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6749,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2579,(R Z7285 u104 104),Z2579,Z2579⟩,Z3710⟩,⟨⟨(R u20 Z921 20),(R Z5572 u115 115),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1818,(R Z6840 u28 28),Z1818,Z1818⟩,⟨(R u120 Z2911 120),Z7454,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4024 u48 48) u76 76) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5591 u48 48) u112 112),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1823,(R Z6845 u28 28),Z1823,Z1823⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7466,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4564 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5816 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),Z6952,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3211,Z7605,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R Z4860 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6350,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2258,(R Z7128 u28 28),Z2258,Z2258⟩,⟨Z3524,Z7813,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),Z5425,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z6756,Z1640,Z1640⟩,⟨(R Z2586 u58 58),Z7294,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4236 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5637 u48 48) u112 112),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1842,Z6867,Z1842,Z1842⟩,⟨(R u121 Z2955 121),Z7498,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4650 u48 48) u112 112),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1206 u56 56),Z5939,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2089 57),(R Z7043 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R (R Z7692 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z497,(R (R Z4889 u76 76) u115 115),Z497,Z497⟩,⟨(R Z1495 u125 125),(R Z6410 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2321,(R Z7164 u104 104),Z2321,Z2321⟩,Z3575⟩,⟨⟨(R u71 Z749 71),Z5472,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2637,Z7337,Z2637,Z2637⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4373,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,Z5696,Z1082,Z1082⟩,⟨(R Z1869 u104 104),Z6890,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z3030 57),(R Z7529 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4708 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z6042,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u58 58),Z7069,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3382,(R (R Z7743 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z551,(R Z5249 u107 107),Z551,Z551⟩,⟨Z1579,(R Z6634 u104 104),Z1579,Z1579⟩,⟨(R u126 Z2380 126),(R Z7205 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3617⟩,⟨⟨(R u1 Z827 1),Z5511,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1740,Z6798,Z1740,Z1740⟩,⟨Z2706,Z7400,Z2706,Z2706⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4442 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1116,(R (R (R Z5769 u48 48) u112 112) u115 115),Z1116,Z1116⟩,⟨(R u102 Z1968 102),Z6924,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3117,(R Z7568 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z362 71),(R Z4813 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1373,Z6162,Z1373,Z1373⟩,⟨Z2200,Z7093,Z2200,Z2200⟩,⟨Z3447,(R Z7764 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5285 u48 48) u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1598,(R Z6738 u28 28),Z1598,Z1598⟩,⟨Z2507,(R (R Z7252 u28 28) u104 104),Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5553 u107 107),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1767,Z6815,Z1767,Z1767⟩,⟨(R (R Z2848 u53 53) u56 56),Z7428,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4042 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z971 20),Z5616,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1827,(R Z6851 u104 104),Z1827,Z1827⟩,⟨(R u57 Z2941 57),(R Z7479 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5822 u48 48) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z6961 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3234 u64 64),Z7614,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4866 u76 76),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1461,(R Z6362 u28 28),Z1461,Z1461⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7133 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3531,(R Z7825 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),Z5431,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,Z6761,Z1649,Z1649⟩,⟨Z2602,(R Z7302 u104 104),Z2602,Z2602⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4330,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u53 53),Z5652,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1847,(R Z6874 u104 104),Z1847,Z1847⟩,⟨(R u121 Z2962 121),(R Z7512 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4655 u48 48) u112 112) u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),Z5970,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2102 57),(R Z7048 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3339,(R Z7707 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z515,(R Z5213 u107 107),Z515,Z515⟩,⟨(R Z1499 u125 125),Z6438,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2332,Z7168,Z2332,Z2332⟩,Z3591⟩,⟨⟨(R Z783 u48 48),(R (R Z5481 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u65 Z1701 65),Z6782,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,Z7352,Z2669,Z2669⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4388 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1097 u30 30),Z5707,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6894,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u57 Z3034 57),Z7542,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4775 u76 76) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u26 Z1296 26),Z6090,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2173,Z7075,Z2173,Z2173⟩,⟨Z3388,(R Z7747 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z559,Z5257,Z559,Z559⟩,⟨Z1583,(R Z6682 u104 104),Z1583,Z1583⟩,⟨Z2413,Z7216,Z2413,Z2413⟩,Z3633⟩,⟨⟨(R u65 Z847 65),(R Z5516 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z6802,Z1746,Z1746⟩,⟨(R u117 Z2758 117),Z7407,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4475,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u118 118),Z5788,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6928,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R Z3123 u128 128),Z7584,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4821 u76 76) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z6202,Z1384,Z1384⟩,⟨Z2210,Z7099,Z2210,Z2210⟩,⟨Z3454,(R Z7777 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5293 u48 48) u112 112) u115 115),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1603,Z6742,Z1603,Z1603⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7267 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3689⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5560,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1787,(R Z6829 u28 28),Z1787,Z1787⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7444 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z977 20),(R Z5624 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1831,Z6857,Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z7484,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4599 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5841 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2024 u104 104),(R Z6997 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7627,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R Z4870 u76 76) u107 107),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R Z1472 u30 30),Z6370,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7145,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3563,Z7830,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z733 71),(R Z5438 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1657 u128 128),Z6766,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2611 u118 118),Z7314,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4336 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,Z5671,Z1054,Z1054⟩,⟨Z1854,Z6879,Z1854,Z1854⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7517 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4668 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5990 u28 28),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z7055,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,(R Z7733 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z540 u76 76),Z5221,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6514 u104 104),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R Z2344 u125 125),Z7189,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3608⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R (R Z5489 u48 48) u112 112) u115 115),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1720,Z6789,Z1720,Z1720⟩,⟨(R u20 Z2676 20),(R Z7356 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4395 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,(R Z5759 u107 107),Z1103,Z1103⟩,⟨(R u102 Z1902 102),Z6898,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3071,Z7550,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R Z4783 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6114,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2183,Z7082,Z2183,Z2183⟩,⟨Z3425,(R Z7751 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z572 u28 28),Z5271,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1588,Z6716,Z1588,Z1588⟩,⟨Z2427,Z7223,Z2427,Z2427⟩,Z3644⟩,⟨⟨(R u65 Z854 65),Z5531,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1752,Z6807,Z1752,Z1752⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7412,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4490,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1132 7),(R Z5794 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z6936 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3181 62),(R Z7590 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4831 u48 48) u76 76) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z6286,Z1389,Z1389⟩,⟨Z2244,Z7104,Z2244,Z2244⟩,⟨Z3503,Z7799,Z3503,Z3503⟩⟩,⟨⟨(R u14 Z665 14),Z5301,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1614,Z6746,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7276,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3696⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5567 u48 48) u112 112) u115 115),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6835,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u120 Z2860 120),(R (R Z7448 u28 28) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4224,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z986 20),Z5630,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1835,Z6861,Z1835,Z1835⟩,⟨(R u121 Z2949 121),Z7494,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4619 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1182,(R (R Z5852 u48 48) u112 112),Z1182,Z1182⟩,⟨(R (R Z2055 u48 48) u56 56),Z7038,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3317,(R Z7673 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4883 u48 48) u76 76) u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1484,Z6390,Z1484,Z1484⟩,⟨Z2316,Z7154,Z2316,Z2316⟩,⟨Z3569,(R Z7844 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),Z5453,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z6771,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z7327 u104 104),Z2623,Z2623⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4347,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1067 117),(R (R Z5687 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1864,Z6886,Z1864,Z1864⟩,⟨(R u57 Z3020 57),(R Z7524 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4688,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6022,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2151,Z7062,Z2151,Z2151⟩,⟨Z3373,(R Z7737 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z545 u107 107),Z5233,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1560,(R (R Z6550 u28 28) u104 104),Z1560,Z1560⟩,⟨Z2348,Z7198,Z2348,Z2348⟩,Z3613⟩,⟨⟨(R u1 Z814 1),Z5498,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1734 u38 38),Z6794,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u20 Z2686 20),Z7380,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3854⟩⟩,⟨⟨⟨Z88,(R Z4404 u115 115),Z88,Z88⟩,⟨Z1108,(R Z5763 u115 115),Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z6918,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7561,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4804 u76 76) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R Z6130 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2188,Z7088,Z2188,Z2188⟩,⟨Z3433,(R (R Z7759 u28 28) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z625,(R Z5277 u107 107),Z625,Z625⟩,⟨Z1592,Z6733,Z1592,Z1592⟩,⟨(R (R Z2449 u107 107) u112 112),Z7244,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3651⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5545,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u102 Z1757 102),Z6811,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 Z2790 62),Z7419,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3880⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4556 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R (R (R Z5801 u48 48) u107 107) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6942,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),(R Z7594 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4842 u48 48) u76 76) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z6322,Z1393,Z1393⟩,⟨Z2251,Z7121,Z2251,Z2251⟩,⟨Z3512,Z7806,Z3512,Z3512⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5421,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1634,Z6750,Z1634,Z1634⟩,⟨(R Z2581 u58 58),Z7287,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3713⟩,⟨⟨(R u20 Z924 20),Z5576,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1819,(R Z6841 u28 28),Z1819,Z1819⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z7459,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4026 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z967 u84 84) u115 115),Z5597,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1824,(R Z6846 u28 28),Z1824,Z1824⟩,⟨(R u57 Z2938 57),(R Z7469 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z194,Z4567,Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R Z5817 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z6953,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3231,(R Z7607 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6351,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2262,(R Z7129 u28 28),Z2262,Z2262⟩,⟨Z3525,Z7815,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z714 7),(R Z5426 u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z6757,Z1643,Z1643⟩,⟨Z2589,(R Z7297 u28 28),Z2589,Z2589⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4315,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z5638 u115 115),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1843,Z6868,Z1843,Z1843⟩,⟨(R u121 Z2956 121),Z7499,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4651 u48 48) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1212 120),Z5958,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2093 57),Z7044,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,(R Z7693 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z500,(R Z4893 u76 76),Z500,Z500⟩,⟨(R Z1496 u125 125),Z6422,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,(R Z7165 u104 104),Z2323,Z2323⟩,Z3577⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6778,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2638,(R Z7343 u28 28),Z2638,Z2638⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4376,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1086,Z5697,Z1086,Z1086⟩,⟨(R Z1870 u104 104),(R Z6891 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3031 57),(R Z7530 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4769 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z6062 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z7071,Z2164,Z2164⟩,⟨Z3384,(R Z7744 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z553,Z5250,Z553,Z553⟩,⟨Z1580,Z6638,Z1580,Z1580⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7210 u104 104),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3619⟩,⟨⟨(R u65 Z840 65),(R Z5512 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1741,Z6799,Z1741,Z1741⟩,⟨(R u120 Z2709 120),(R Z7401 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4443 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,(R (R Z5772 u48 48) u112 112),Z1119,Z1119⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6925,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z3118 u128 128),(R Z7578 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4814 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z6174,Z1375,Z1375⟩,⟨Z2204,Z7094,Z2204,Z2204⟩,⟨Z3449,(R Z7765 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z649 u78 78),(R Z5287 u115 115),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1600,Z6739,Z1600,Z1600⟩,⟨(R u57 Z2509 57),(R Z7253 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u26 Z882 26),(R Z5557 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1770,Z6816,Z1770,Z1770⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7434 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4195,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),(R Z5617 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1828,Z6852,Z1828,Z1828⟩,⟨(R u57 Z2942 57),(R Z7480 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5823 u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R Z6972 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3254,Z7616,Z3254,Z3254⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4867 u76 76),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1469 u30 30),(R Z6363 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7134 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3533,(R Z7826 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),Z5433,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u128 128),Z6762,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2607 u118 118),Z7303,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u53 53),Z5664,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1848,(R Z6875 u104 104),Z1848,Z1848⟩,⟨(R u121 Z2963 121),Z7513,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4656 u48 48) u112 112) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),Z5974,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2115 121),Z7049,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,Z7708,Z3341,Z3341⟩⟩,⟨⟨Z517,(R (R Z5215 u48 48) u112 112),Z517,Z517⟩,⟨(R u126 Z1530 126),Z6439,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z7175,Z2334,Z2334⟩,Z3593⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5482,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),(R Z6783 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u20 Z2670 20),(R Z7353 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4391,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1098 u30 30),(R Z5753 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1897 u53 53),Z6895,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3045 121),(R Z7547 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,(R (R (R Z4777 u48 48) u76 76) u112 112),Z334,Z334⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6094,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2175,(R Z7077 u104 104),Z2175,Z2175⟩,⟨Z3390,(R Z7748 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z561,(R Z5268 u107 107),Z561,Z561⟩,⟨Z1584,Z6713,Z1584,Z1584⟩,⟨Z2418,(R Z7217 u28 28),Z2418,Z2418⟩,Z3635⟩,⟨⟨(R u65 Z849 65),Z5519,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1749 102),Z6803,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u117 Z2761 117),Z7408,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4478 u107 107),Z141,Z141⟩,⟨(R Z1127 u118 118),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6931,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7586,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4825 u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1385,Z6218,Z1385,Z1385⟩,⟨Z2212,Z7100,Z2212,Z2212⟩,⟨Z3456,Z7778,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z5296 u48 48) u112 112),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1604,(R Z6743 u104 104),Z1604,Z1604⟩,⟨(R u121 Z2541 121),Z7268,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5561 u115 115),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1788,Z6832,Z1788,Z1788⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7445 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),(R (R Z5625 u48 48) u112 112),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1832,(R Z6858 u104 104),Z1832,Z1832⟩,⟨(R u57 Z2946 57),Z7486,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4602 u107 107) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5842 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z7017 u104 104),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7628,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R (R Z4871 u76 76) u107 107) u115 115),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1475,Z6374,Z1475,Z1475⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7147 u104 104),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3564,Z7832,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z736 71),Z5441,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1658 u128 128),Z6767,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2612 u118 118),Z7320,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4342 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1858,Z6881,Z1858,Z1858⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7518,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4670 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6002,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2128 121),(R Z7058 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z7734 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5225,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,Z6518,Z1553,Z1553⟩,⟨(R Z2345 u125 125),(R Z7192 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3610⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5492 u48 48) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1726,Z6790,Z1726,Z1726⟩,⟨Z2680,(R (R Z7357 u28 28) u104 104),Z2680,Z2680⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4396 u48 48) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R Z5760 u107 107),Z1104,Z1104⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6899,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7557 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4799 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z6115,Z1341,Z1341⟩,⟨Z2185,Z7084,Z2185,Z2185⟩,⟨Z3427,(R Z7752 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z5272 u115 115),Z599,Z599⟩,⟨Z1589,Z6718,Z1589,Z1589⟩,⟨Z2441,Z7224,Z2441,Z2441⟩,Z3645⟩,⟨⟨(R u65 Z856 65),(R Z5542 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,(R Z6808 u28 28),Z1754,Z1754⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7413 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3876⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4494 u115 115),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1135 7),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6938,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3182 62),(R Z7591 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4832 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z6294,Z1390,Z1390⟩,⟨Z2245,Z7105,Z2245,Z2245⟩,⟨Z3505,Z7800,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z667 14),Z5302,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6747,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z7283 u104 104),Z2560,Z2560⟩,Z3707⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5570 u48 48) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6837,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u117 Z2865 117),(R Z7449 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4003 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4226 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z989 20),(R (R Z5632 u48 48) u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1836,(R Z6864 u104 104),Z1836,Z1836⟩,⟨(R u121 Z2951 121),Z7495,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4623 u48 48) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u20 Z1183 20),(R Z5855 u115 115),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z7040,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨Z3318,(R Z7688 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R (R Z4884 u48 48) u76 76) u112 112) u115 115),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1485,Z6395,Z1485,Z1485⟩,⟨Z2318,Z7156,Z2318,Z2318⟩,⟨Z3570,(R Z7846 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),Z5465,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z6772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7329,Z2632,Z2632⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4350 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R (R (R Z5688 u48 48) u112 112) u115 115),Z1070,Z1070⟩,⟨(R Z1865 u104 104),Z6887,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z3021 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4691,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z6030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u58 58),(R Z7063 u104 104),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3375,(R Z7739 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z547,(R (R Z5240 u48 48) u112 112),Z547,Z547⟩,⟨Z1566,(R Z6554 u28 28),Z1566,Z1566⟩,⟨(R u62 Z2354 62),Z7200,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3614⟩,⟨⟨(R u1 Z817 1),(R Z5502 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1735 u38 38),Z6795,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2687 u56 56),(R Z7390 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4420,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,Z5766,Z1110,Z1110⟩,⟨(R u102 Z1955 102),Z6919,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3105,Z7562,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),Z6138,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2194,(R Z7090 u104 104),Z2194,Z2194⟩,⟨Z3437,(R (R Z7760 u28 28) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z641,(R (R (R Z5278 u48 48) u107 107) u112 112),Z641,Z641⟩,⟨Z1594,Z6734,Z1594,Z1594⟩,⟨(R (R Z2450 u107 107) u112 112),Z7246,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3656⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5549,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1758,Z6812,Z1758,Z1758⟩,⟨Z2825,Z7420,Z2825,Z2825⟩,Z3881⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4559,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5802 u107 107) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z6946,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3206 126),(R Z7595 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4843 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R Z6330 u104 104),Z1427,Z1427⟩,⟨Z2252,(R Z7123 u104 104),Z2252,Z2252⟩,⟨Z3515,(R Z7808 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z705,(R Z5422 u107 107),Z705,Z705⟩,⟨Z1635,Z6751,Z1635,Z1635⟩,⟨(R Z2582 u58 58),Z7288,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3715⟩,⟨⟨(R u20 Z926 20),(R Z5580 u115 115),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1820,(R Z6842 u28 28),Z1820,Z1820⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7461,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R Z4020 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30816 ok30816)
