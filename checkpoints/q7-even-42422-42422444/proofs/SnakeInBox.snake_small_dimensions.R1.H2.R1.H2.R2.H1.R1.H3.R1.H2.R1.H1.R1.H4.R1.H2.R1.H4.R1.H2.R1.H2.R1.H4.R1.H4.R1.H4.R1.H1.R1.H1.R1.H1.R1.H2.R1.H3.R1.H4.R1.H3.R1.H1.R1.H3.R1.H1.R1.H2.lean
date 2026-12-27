import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s21438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963377180726) (lf 57349) (lf 57349)) (node (lf 1581231) (lf 1130507971215212582) (lf 1581231) (lf 1581231)) (node (lf 17114587355) (lf 891817185730150462) (lf 17114587355) (lf 17114587355)) (lf 3490145)) (node (node (lf 109960357789828) (lf 119859653066816) (lf 109960357789828) (lf 109960357789828)) (node (lf 105565935550638) (lf 16442392656) (lf 105565935550638) (lf 105565935550638)) (lf 1007735) (lf 1026920779659116598)) (node (node (lf 12282175639) (lf 139653412798566) (lf 12282175639) (lf 12282175639)) (node (lf 13490512069) (lf 7453250294686092181516) (lf 13490512069) (lf 13490512069)) (lf 2089087) (lf 123154631311456)) (node (node (lf 3020234789) (lf 1103464382010146836) (lf 3020234789) (lf 3020234789)) (node (lf 1794259) (lf 101165405175834) (lf 1794259) (lf 1794259)) (lf 3195179) (lf 15435874344))) (node (node (node (lf 1335431) (lf 8412697182392592056374) (lf 1335431) (lf 1335431)) (node (lf 34638307680295) (lf 1130514568553513002) (lf 34638307680295) (lf 34638307680295)) (lf 1876069) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 1144019866924957760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4765294659) (lf 6124994647185017716744) (lf 4765294659) (lf 4765294659)) (lf 2023603) (lf 139647305891898)) (node (node (lf 12416393365) (lf 1117015860944126048) (lf 12416393365) (lf 12416393365)) (node (lf 120410282221763) (lf 7453160227091591118868) (lf 120410282221763) (lf 120410282221763)) (lf 3252619) (lf 105563317338136)) (node (node (lf 127005875364007) (lf 1130488178931875862) (lf 127005875364007) (lf 127005875364007)) (node (lf 66526426767385) (lf 909828290805055524) (lf 66526426767385) (lf 66526426767385)) (lf 3424567) (lf 100067101294636))) (node (node (node (lf 2483200005) (lf 13422362682) (lf 2483200005) (lf 2483200005)) (node (lf 106115288719513) (lf 16443179096) (lf 106115288719513) (lf 106115288719513)) (lf 1108012517094375590) (lf 3539325)) (node (node (lf 113261375733894) (lf 125358016593996) (lf 113261375733894) (lf 113261375733894)) (node (lf 1026932878649893058) (lf 855785093397463048) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7986798647) (lf 1008916276754251848)) (node (node (lf 1812111373) (lf 1130511267736879112) (lf 1812111373) (lf 1812111373)) (node (lf 121509793849485) (lf 7453340371076686266388) (lf 121509793849485) (lf 121509793849485)) (lf 3195149) (lf 94561892663336)) (node (node (lf 95668988559498) (lf 138001058578458) (lf 95668988559498) (lf 95668988559498)) (node (lf 104576584825608357357895706) (lf 909828290939273254) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3547567) (lf 8412634126500250615852))) (node (node (node (lf 319495) (lf 16643981370) (lf 319495) (lf 319495)) (node (lf 35738356244535) (lf 134703328460868) (lf 35738356244535) (lf 35738356244535)) (lf 61030076801099) (lf 1138728)) (node (node (lf 172051) (lf 125358956118106) (lf 172051) (lf 172051)) (node (lf 13893181639) (lf 7453151215494289850380) (lf 13893181639) (lf 13893181639)) (lf 2056315) (lf 15301959780)) (node (node (lf 1335331) (lf 1103473177566429196) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 7453250300183650320406) (lf 7449731143) (lf 7449731143)) (lf 3408153) (lf 136347495383080)) (node (node (lf 846771849111306380) (lf 1130507971080994852) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101305051) (lf 909820589123387434) (lf 15101305051) (lf 15101305051)) (lf 3342673) (lf 9150611975841031946284)))) (node (node (node (node (lf 548869) (lf 8412634131997808754742) (lf 548869) (lf 548869)) (node (lf 450611) (lf 134701315129382) (lf 450611) (lf 450611)) (node (lf 53332690018385) (lf 104459510874174) (lf 53332690018385) (lf 53332690018385)) (lf 3457381)) (node (node (lf 106507) (lf 12885770304) (lf 106507) (lf 106507)) (node (lf 139650796011694) (lf 138003608223832) (lf 139650796011694) (lf 139650796011694)) (lf 1007715) (lf 105562176487482)) (node (node (lf 13745439023113) (lf 8412724223781565628506) (lf 13745439023113) (lf 13745439023113)) (node (lf 110514207752328) (lf 909828289194442764) (lf 110514207752328) (lf 110514207752328)) (lf 14093884496544902529118) (lf 1144040757645852683)) (node (node (lf 6778363941) (lf 1103473178103300116) (lf 6778363941) (lf 6778363941)) (node (lf 14967005383) (lf 7453376403172240179226) (lf 14967005383) (lf 14967005383)) (lf 3326251) (lf 1008926169741606952))) (node (node (node (lf 1597579) (lf 9371927874227233570870) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578646) (lf 138000118513706) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1603340847750348836) (lf 3449251)) (node (node (lf 918828891447050372) (lf 123158724870216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 5570617411) (lf 828747002958528520) (lf 5570617411) (lf 5570617411)) (lf 1859795) (lf 12886007872)) (node (node (lf 1269787) (lf 1144050653250650218) (lf 1269787) (lf 1269787)) (node (lf 981896882577490058) (lf 693635712381304852) (lf 981896882577490058) (lf 981896882577490058)) (lf 3326211) (lf 9371810764144247308312)) (node (node (lf 1035927981531652230) (lf 138001058545686) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1794139) (lf 7453367401470543560740) (lf 1794139) (lf 1794139)) (lf 3440955) (lf 918828887084318764))) (node (node (node (lf 10000343173) (lf 1117002666804314170) (lf 10000343173) (lf 10000343173)) (node (lf 105565532897432) (lf 1130511271360757822) (lf 105565532897432) (lf 105565532897432)) (lf 2040039) (lf 3441023)) (node (node (lf 1204243) (lf 139651667968076) (lf 1204243) (lf 1204243)) (node (lf 1026932878448541828) (lf 101164197281800) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114783975) (lf 1144024265575612488)) (node (node (lf 2080595991) (lf 134699301863432) (lf 2080595991) (lf 2080595991)) (node (lf 120960038027404) (lf 891794095449096212) (lf 120960038027404) (lf 120960038027404)) (lf 3162383) (lf 981879282806915112)) (node (node (lf 59926403915789) (lf 1130514567479771162) (lf 59926403915789) (lf 59926403915789)) (node (lf 9224371956933029675210) (lf 101166210727974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211591) (lf 123156845821996))) (node (node (node (lf 1368199) (lf 1035947767908483130) (lf 1368199) (lf 1368199)) (node (lf 69823350956087) (lf 1130514570432561222) (lf 69823350956087) (lf 69823350956087)) (lf 109412288167125515646877738) (lf 136348502523944)) (node (node (lf 83572884127876) (lf 139652607492186) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486430125394151096454) (lf 6272586616372495335436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1007675) (lf 1138794)) (node (node (lf 3422904355) (lf 1130507969470382092) (lf 3422904355) (lf 3422904355)) (node (lf 14966972615) (lf 909809593470238742) (lf 14966972615) (lf 14966972615)) (lf 3440925) (lf 1026926274868150312)) (node (node (lf 7449468971) (lf 1103492970386636836) (lf 7449468971) (lf 7449468971)) (node (lf 1826911) (lf 104465953390654) (lf 1826911) (lf 1826911)) (lf 3211609) (lf 12214288438)))) (node (node (node (node (lf 548899) (lf 119858981978166) (lf 548899) (lf 548899)) (node (lf 12282388643) (lf 1130525563401519142) (lf 12282388643) (lf 12282388643)) (node (lf 15101321437) (lf 107758045757508) (lf 15101321437) (lf 15101321437)) (lf 3391851)) (node (node (lf 1155211) (lf 8412697187890150195264) (lf 1155211) (lf 1155211)) (node (lf 2621505) (lf 630578719991365640) (lf 2621505) (lf 2621505)) (lf 13651140118577370775602) (lf 1138746)) (node (node (lf 1261056275853246472) (lf 1026940568922259546) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 58829979639883) (lf 855760900920426508) (lf 58829979639883) (lf 58829979639883)) (lf 140204310257855) (lf 7527046284777389129752)) (node (node (lf 1026915284114751620) (lf 1103486372243030036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 122059885166742) (lf 909811794506760218) (lf 122059885166742) (lf 122059885166742)) (lf 3375413) (lf 1144034160575987752))) (node (node (node (lf 7158066364012550996100) (lf 9371981917422762115126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107859607) (lf 138001461477438) (lf 101717107859607) (lf 101717107859607)) (lf 61029808136231) (lf 3187075)) (node (node (lf 647185) (lf 139651399532616) (lf 647185) (lf 647185)) (node (lf 13624713411) (lf 828752500516749320) (lf 13624713411) (lf 13624713411)) (lf 2040053) (lf 1026926277217255488)) (node (node (lf 6107389979) (lf 1130488177992351752) (lf 6107389979) (lf 6107389979)) (node (lf 51132727140427) (lf 7453250299084138692628) (lf 51132727140427) (lf 51132727140427)) (lf 3383707) (lf 123155503644696)) (node (node (lf 1400875) (lf 137998776270870) (lf 1400875) (lf 1400875)) (node (lf 51133398278171) (lf 909817290051633188) (lf 51133398278171) (lf 51133398278171)) (lf 3244351) (lf 94565114003500))) (node (node (node (lf 11074117765) (lf 112157300195386) (lf 11074117765) (lf 11074117765)) (node (lf 34638576050203) (lf 134702925807678) (lf 34638576050203) (lf 34638576050203)) (lf 1876169) (lf 1138695)) (node (node (lf 1812127763) (lf 9371927886321861476428) (lf 1812127763) (lf 1812127763)) (node (lf 56630151028807) (lf 882780299661443080) (lf 56630151028807) (lf 56630151028807)) (lf 2023607) (lf 1008918476045942860)) (node (node (lf 6375596055) (lf 1130525561388253192) (lf 6375596055) (lf 6375596055)) (node (lf 5436465227) (lf 81371243151380) (lf 5436465227) (lf 5436465227)) (lf 3293455) (lf 12214255656)) (node (node (lf 12684992683) (lf 137999044771866) (lf 12684992683) (lf 12684992683)) (node (lf 9224371956382669815962) (lf 909818389563260966) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342663) (lf 136350985551916))) (node (node (node (lf 40134926082057) (lf 1144039658134208570) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638576148511) (lf 138001997561926) (lf 34638576148511) (lf 34638576148511)) (lf 7315693645) (lf 1026915282100977708)) (node (node (lf 10201768068) (lf 136354475212896) (lf 10201768068) (lf 10201768068)) (node (lf 40136939708425) (lf 6125057699778824273932) (lf 40136939708425) (lf 40136939708425)) (lf 893021) (lf 17046790270)) (node (node (lf 11476983971) (lf 1103492968776024076) (lf 11476983971) (lf 11476983971)) (node (lf 101553310987325458780586000) (lf 7453223280784909303834) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3162407) (lf 1144019866924613672)) (node (node (lf 1433771) (lf 1103503965503078436) (lf 1433771) (lf 1433771)) (node (lf 12913288357382577569822) (lf 111063023091786) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3440987) (lf 100062672142390)))) (node (node (node (node (lf 1204357) (lf 12214681654) (lf 1204357) (lf 1204357)) (node (lf 20669939748) (lf 1130507971483648042) (lf 20669939748) (lf 20669939748)) (lf 7181492323) (lf 3482023)) (node (node (lf 1155085) (lf 9150593972437638709312) (lf 1155085) (lf 1155085)) (node (lf 12953559225) (lf 7305577260705321746440) (lf 12953559225) (lf 12953559225)) (lf 2007219) (lf 126453166161978)) (node (node (lf 10268893321) (lf 9371981937213971415130) (lf 10268893321) (lf 10268893321)) (node (lf 99740291233317385855918090) (lf 909804097925365772) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3162371) (lf 100065759117336)) (node (node (lf 56628540153895) (lf 1103492969312894996) (lf 56628540153895) (lf 56628540153895)) (node (lf 1108007568218308758) (lf 7453232293481722200100) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3506485) (lf 136347495776296))) (node (node (node (lf 2483101701) (lf 12885426234) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925142) (lf 134703731900490) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15504007367) (lf 3416479)) (node (node (lf 1695883) (lf 1117002666804592712) (lf 1695883) (lf 1695883)) (node (lf 55530505183301) (lf 7453232278088559411208) (lf 55530505183301) (lf 55530505183301)) (lf 8121147495) (lf 1144019867797536832)) (node (node (lf 119857170497674) (lf 134702523547656) (lf 119857170497674) (lf 119857170497674)) (node (lf 59928551710733) (lf 101165002522644) (lf 59928551710733) (lf 59928551710733)) (lf 3260681) (lf 136349643374616)) (node (node (lf 90068884532267570048622602) (lf 1130493676758532122) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232909840411) (lf 7453250308979743342630) (lf 52232909840411) (lf 52232909840411)) (lf 3408193) (lf 109962706092076))) (node (node (node (lf 13221798021) (lf 15033172026) (lf 13221798021) (lf 13221798021)) (node (lf 11585104749883086422042) (lf 1103490773510832196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 61030211084331) (lf 9328607272)) (node (node (lf 14161191059) (lf 9150611993433217990732) (lf 14161191059) (lf 14161191059)) (node (lf 12027736542807803314182) (lf 909801898902110216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 206716307161176) (lf 14630871130)) (node (node (lf 1835160) (lf 1130485979237498892) (lf 1835160) (lf 1835160)) (node (lf 5302214727) (lf 7453223278585886048278) (lf 5302214727) (lf 5302214727)) (lf 3227927) (lf 475176)) (node (node (lf 12684992677) (lf 1103475378200330276) (lf 12684992677) (lf 12684992677)) (node (lf 761947) (lf 909828291207708714) (lf 761947) (lf 761947)) (lf 3293515) (lf 8486484153190006341676))) (node (node (node (lf 79791760605869320014209030) (lf 1144050653250650170) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96114251522628260181950494) (lf 138002265931850) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 69826438324303) (lf 900819990092513334)) (node (node (lf 10256632912558071889926) (lf 136354743648356) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 48933703852101) (lf 828753600296828940) (lf 48933703852101) (lf 48933703852101)) (lf 2007261) (lf 1144034161180262490)) (node (node (lf 15235113123) (lf 134699570364428) (lf 15235113123) (lf 15235113123)) (node (lf 1728595) (lf 7453250302382673575962) (lf 1728595) (lf 1728595)) (lf 3309863) (lf 1026932871938015272)) (node (node (lf 12819226795) (lf 1130496976098770982) (lf 12819226795) (lf 12819226795)) (node (lf 15101321423) (lf 122058139484248) (lf 15101321423) (lf 15101321423)) (lf 3277151) (lf 8043645207327418089526))))) (node (node (node (node (node (lf 90117) (lf 112162400469046) (lf 90117) (lf 90117)) (node (lf 1581229) (lf 1103489671985922086) (lf 1581229) (lf 1581229)) (node (lf 17114587343) (lf 909831583702794302) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 900803497552822404) (lf 123158187999296) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 139650863194294) (lf 138003608223824) (lf 139650863194294) (lf 139650863194294)) (lf 974947) (lf 100064887128118)) (node (node (lf 12282159251) (lf 16643981418) (lf 12282159251) (lf 12282159251)) (node (lf 110514274869385) (lf 765688907835981836) (lf 110514274869385) (lf 110514274869385)) (lf 69826975227999) (lf 1117015861950873696)) (node (node (lf 55528357437477) (lf 1103466581033435156) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 101165405241370) (lf 1728707) (lf 1728707)) (lf 3244331) (lf 868392))) (node (node (node (lf 1597575) (lf 8486484158687564480566) (lf 1597575) (lf 1597575)) (node (lf 34638307581975) (lf 134701583564842) (lf 34638307581975) (lf 34638307581975)) (lf 1603340847750594628) (lf 3375481)) (node (node (lf 112711552835717) (lf 9372062987713613070400) (lf 112711552835717) (lf 112711552835717)) (node (lf 5033730115) (lf 7453160220494521352200) (lf 5033730115) (lf 5033730115)) (lf 2056419) (lf 900825487650652224)) (node (node (lf 101715094446217) (lf 1144037459111002208) (lf 101715094446217) (lf 101715094446217)) (node (lf 8043708269824413548682) (lf 675621313871790100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3260675) (lf 8043645190834743672856)) (node (node (lf 819750800901554310) (lf 1130494776001740822) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1549291054346862616) (lf 101166076330020) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3522871) (lf 8043600165833586163756))) (node (node (node (lf 4630683653) (lf 981894675969933370) (lf 4630683653) (lf 4630683653)) (node (lf 136902151184567) (lf 134705074077790) (lf 136902151184567) (lf 136902151184567)) (lf 1892581) (lf 3359103)) (node (node (lf 1140957193) (lf 126457528238156) (lf 1140957193) (lf 1140957193)) (node (lf 918844288368394372) (lf 891813890416492552) (lf 918844288368394372) (lf 918844288368394372)) (lf 17114800375) (lf 1026930675263766600)) (node (node (lf 6241345557) (lf 1103490769484300296) (lf 6241345557) (lf 6241345557)) (node (lf 121509793800333) (lf 855765298966937620) (lf 121509793800333) (lf 121509793800333)) (lf 3244301) (lf 864785690750451752)) (node (node (lf 1417261) (lf 1130507970409906202) (lf 1417261) (lf 1417261)) (node (lf 104576584816600607743361050) (lf 101166210482214) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178821) (lf 918828889097732140))) (node (node (node (lf 581639) (lf 17046683706) (lf 581639) (lf 581639)) (node (lf 35738356244527) (lf 138001863344196) (lf 35738356244527) (lf 35738356244527)) (lf 61030076801067) (lf 123154362794024)) (node (node (lf 204821) (lf 126458467762266) (lf 204821) (lf 204821)) (node (lf 127007486189767) (lf 666609716033650700) (lf 127007486189767) (lf 127007486189767)) (lf 1040507) (lf 15436144742)) (node (node (lf 2617548835) (lf 1130494775330652172) (lf 2617548835) (lf 2617548835)) (node (lf 7449862223) (lf 909828289865531414) (lf 7449862223) (lf 7449862223)) (lf 3195163) (lf 139646432919592)) (node (node (lf 1433647) (lf 1103489671851704356) (lf 1433647) (lf 1433647)) (node (lf 14832853197) (lf 93464394596394) (lf 14832853197) (lf 14832853197)) (lf 3277139) (lf 9371972904725949218860)))) (node (node (node (node (lf 548875) (lf 8486421108292781178934) (lf 548875) (lf 548875)) (node (lf 483379) (lf 137999850012710) (lf 483379) (lf 483379)) (node (lf 12986944728738600517712) (lf 891820483728162884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539301)) (node (node (lf 221195) (lf 136352327729216) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 16845226072) (lf 1581121) (lf 1581121)) (lf 1007667) (lf 105562444922938)) (node (node (lf 48929945346069) (lf 8486511200076538052698) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663051) (lf 101164465717260) (lf 1663051) (lf 1663051)) (lf 14093884496544902529086) (lf 1144050654123114616)) (node (node (lf 88255274378863047984037892) (lf 1103475377126588436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16577716423) (lf 909811792493494298) (lf 16577716423) (lf 16577716423)) (lf 3440941) (lf 1026940568519524392))) (node (node (node (lf 1335443) (lf 1026920777712959542) (lf 1335443) (lf 1335443)) (node (lf 11437512780695877238806) (lf 1130525563669954602) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15369543845) (lf 3473785)) (node (node (lf 112161729912970) (lf 125357748158536) (lf 112161729912970) (lf 112161729912970)) (node (lf 5570650179) (lf 7305604282303086018568) (lf 5570650179) (lf 5570650179)) (lf 1859763) (lf 12885426187)) (node (node (lf 3959676955) (lf 1130480481410842632) (lf 3959676955) (lf 3959676955)) (node (lf 981897982089117834) (lf 828752501322055700) (lf 981897982089117834) (lf 981897982089117834)) (lf 3350935) (lf 109961363914776)) (node (node (lf 22542605918217) (lf 1130507970141470742) (lf 22542605918217) (lf 22542605918217)) (node (lf 52233044189259) (lf 7453376408669798318116) (lf 52233044189259) (lf 52233044189259)) (lf 3506491) (lf 11543199788))) (node (node (node (lf 11074084997) (lf 1144024264971190330) (lf 11074084997) (lf 11074084997)) (node (lf 136352328261814) (lf 1130512370872401982) (lf 136352328261814) (lf 136352328261814)) (lf 1892553) (lf 3506559)) (node (node (lf 1543675923) (lf 8412697194487219961932) (lf 1543675923) (lf 1543675923)) (node (lf 1026932878649892996) (lf 7453340364479616499720) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 2089207) (lf 13690830859)) (node (node (lf 4228112411) (lf 137997836746760) (lf 4228112411) (lf 4228112411)) (node (lf 990904631520952460) (lf 891794095985967124) (lf 990904631520952460) (lf 990904631520952460)) (lf 3211535) (lf 1026915279751708712)) (node (node (lf 1351139264859291684) (lf 134700509823002) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 9224371956933029675162) (lf 7453340380972290916390) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227975) (lf 125355869110316))) (node (node (node (lf 1630343) (lf 119853881704506) (lf 1630343) (lf 1630343)) (node (lf 69823350956079) (lf 134703462613062) (lf 69823350956079) (lf 69823350956079)) (lf 7315742821) (lf 819749699509993516)) (node (node (lf 10201768082) (lf 125359358771296) (lf 10201768082) (lf 10201768082)) (node (lf 1646665) (lf 828747003226963980) (lf 1646665) (lf 1646665)) (lf 2089211) (lf 16644104312)) (node (node (lf 6644129827) (lf 1103489670241091596) (lf 6644129827) (lf 6644129827)) (node (lf 122059683872966) (lf 909809594007109654) (lf 122059683872966) (lf 122059683872966)) (lf 3490077) (lf 1035933474257109032)) (node (node (lf 4228243495) (lf 1130514568150859812) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701915) (lf 104465953570878) (lf 69825498701915) (lf 69825498701915)) (lf 3277145) (lf 981884780365168694)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157516910646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388627) (lf 134701315375142) (lf 12282388627) (lf 12282388627)) (node (lf 15101313244) (lf 909835983762571334) (lf 15101313244) (lf 15101313244)) (lf 3211631)) (node (node (lf 1269899) (lf 8486484164185122619456) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 630578720528236552) (lf 12953575609) (lf 12953575609)) (lf 2023669) (lf 119856096297018)) (node (node (lf 10268893333) (lf 9150612001129799385178) (lf 10268893333) (lf 10268893333)) (node (lf 58829979607107) (lf 7453367388276404027404) (lf 58829979607107) (lf 58829979607107)) (lf 140204511772894) (lf 94568200896536)) (node (node (lf 125355399856260) (lf 1130507970007253012) (lf 125355399856260) (lf 125355399856260)) (node (lf 135254830104726) (lf 84668301574170) (lf 135254830104726) (lf 135254830104726)) (lf 3391797) (lf 1117015860944044072))) (node (node (node (lf 1089541) (lf 1116992771199942710) (lf 1089541) (lf 1089541)) (node (lf 135802102669463) (lf 134703329247300) (lf 135802102669463) (lf 135802102669463)) (lf 13208400242012121219142) (lf 3219847)) (node (node (lf 385055) (lf 9150566955237920948296) (lf 385055) (lf 385055)) (node (lf 13624729795) (lf 738665111585325064) (lf 13624729795) (lf 13624729795)) (lf 2007269) (lf 1035933476472012864)) (node (node (lf 50031738740763) (lf 1130493675550572552) (lf 50031738740763) (lf 50031738740763)) (node (lf 59928820162635) (lf 855785094202769428) (lf 59928820162635) (lf 59928820162635)) (lf 3178761) (lf 125354526933016)) (node (node (lf 58827831877675) (lf 134700241453078) (lf 58827831877675) (lf 58827831877675)) (node (lf 51133398212635) (lf 909817292064899108) (lf 51133398212635) (lf 51133398212635)) (lf 3277119) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 1117004865827602490) (lf 13221601413) (lf 13221601413)) (node (lf 32439015923739) (lf 138001460691006) (lf 32439015923739) (lf 32439015923739)) (lf 2040009) (lf 83572212318232)) (node (node (lf 10134659219) (lf 8412724216084984234060) (lf 10134659219) (lf 10134659219)) (node (lf 56630151012419) (lf 891787498916200456) (lf 56630151012419) (lf 56630151012419)) (lf 2039929) (lf 112159515033676)) (node (node (lf 6375858207) (lf 134699302109192) (lf 6375858207) (lf 6375858207)) (node (lf 5436465223) (lf 7453178242589612261398) (lf 5436465223) (lf 5436465223)) (lf 3326223) (lf 981884780365135912)) (node (node (lf 11611234445) (lf 1130525562596212762) (lf 11611234445) (lf 11611234445)) (node (lf 1810525) (lf 909818390100131878) (lf 1810525) (lf 1810525)) (lf 3162443) (lf 139649520484396))) (node (node (node (lf 79790579942186610048679940) (lf 126450951569466) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 69823216705591) (lf 1130525565549002822) (lf 69823216705591) (lf 69823216705591)) (lf 7315693613) (lf 100059450884103)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (node (lf 48933703852103) (lf 828752500785184780) (lf 48933703852103) (lf 48933703852103)) (lf 208915397443676) (lf 1008926172627337306)) (node (node (lf 12013854883) (lf 1130514566540247052) (lf 12013854883) (lf 12013854883)) (node (lf 12396576851988690042896) (lf 828753601236353050) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211559) (lf 13422362664)) (node (node (lf 1433767) (lf 1130525563267301412) (lf 1433767) (lf 1433767)) (node (lf 15101321435) (lf 999910180299456586) (lf 15101321435) (lf 15101321435)) (lf 3490139) (lf 1116992771199549494)))) (node (node (node (node (lf 1335429) (lf 136351656640566) (lf 1335429) (lf 1335429)) (node (lf 20669939732) (lf 1103489672254357546) (lf 20669939732) (lf 20669939732)) (lf 15504023779) (lf 3359091)) (node (node (lf 24740152582149) (lf 1026926275271098432) (lf 24740152582149) (lf 24740152582149)) (node (lf 1581245) (lf 7453151213295266594824) (lf 1581245) (lf 1581245)) (lf 2056439) (lf 7114014727)) (node (node (lf 12416393367) (lf 1117012562409242714) (lf 12416393367) (lf 12416393367)) (node (lf 99740291233317385788735498) (lf 76971720179724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3187075) (lf 819738702179123224)) (node (node (lf 88858040197222780681601030) (lf 1130514567077117972) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66526963769417) (lf 747687704002871332) (lf 66526963769417) (lf 66526963769417)) (lf 3522869) (lf 139646433312808))) (node (node (node (lf 4630585349) (lf 105560230330426) (lf 4630585349) (lf 4630585349)) (node (lf 9076626847213796245654) (lf 138002266783818) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007335) (lf 3441021)) (node (node (lf 1433735) (lf 9372062992111659581512) (lf 1433735) (lf 1433735)) (node (lf 11953832472922519257092) (lf 747672310303211528) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8121147447) (lf 13422362631)) (node (node (lf 14631002250) (lf 138001058430984) (lf 14631002250) (lf 14631002250)) (node (lf 44535388872717) (lf 101165002588180) (lf 44535388872717) (lf 44535388872717)) (lf 3293449) (lf 139648178307096)) (node (node (lf 90068884532267569981440010) (lf 1130494776270176282) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033349713947) (lf 855785095410728998) (lf 50033349713947) (lf 50033349713947)) (lf 3440961) (lf 9150485875051465343020))) (node (node (node (lf 1105927) (lf 15301640250) (lf 1105927) (lf 1105927)) (node (lf 12953559213) (lf 1130512371275055172) (lf 12953559213) (lf 12953559213)) (lf 59930565173323) (lf 105562176487464)) (node (node (lf 10403111059) (lf 9371981929517390020684) (lf 10403111059) (lf 10403111059)) (node (lf 12027736546106405347334) (lf 74772696924168) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 25233924184) (lf 15033491552)) (node (node (lf 15033958552) (lf 1130488178260787212) (lf 15033958552) (lf 15033958552)) (node (lf 6375989323) (lf 828753600967917590) (lf 6375989323) (lf 6375989323)) (lf 3277079) (lf 119852807700520)) (node (node (lf 11611185293) (lf 134702523777060) (lf 11611185293) (lf 11611185293)) (node (lf 6510321741) (lf 101166478983210) (lf 6510321741) (lf 6510321741)) (lf 3178833) (lf 9150566939844758159404))) (node (node (node (lf 110511187370117) (lf 109964048269376) (lf 110511187370117) (lf 110511187370117)) (node (lf 140200686117047) (lf 138002265997386) (lf 140200686117047) (lf 140200686117047)) (lf 69826438291535) (lf 12214919222)) (node (node (lf 10256632915856606773254) (lf 139653278580836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535120437257) (lf 7453232280287582666764) (lf 44535120437257) (lf 44535120437257)) (lf 2007229) (lf 1144034161448697946)) (node (node (lf 1351717) (lf 1130525561656688652) (lf 1351717) (lf 1351717)) (node (lf 6107586627) (lf 855785094605422618) (lf 6107586627) (lf 6107586627)) (lf 3408169) (lf 14630469672)) (node (node (lf 12819226791) (lf 134702523793446) (lf 12819226791) (lf 12819226791)) (node (lf 17114603743) (lf 12348932184) (lf 17114603743) (lf 17114603743)) (lf 3318163) (lf 864791191127326774))))) (node (node (node (node (node (lf 155653) (lf 8043699250522946633782) (lf 155653) (lf 155653)) (node (lf 12886327468) (lf 1130512369261789222) (lf 12886327468) (lf 12886327468)) (node (lf 1144037465621479630) (lf 8191264200311683235902) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3391845)) (node (node (lf 109961364447366) (lf 125357211287616) (lf 109961364447366) (lf 109961364447366)) (node (lf 139650863194286) (lf 16442572880) (lf 139650863194286) (lf 139650863194286)) (lf 974931) (lf 1116992772475125814)) (node (node (lf 819738705199775878) (lf 17046683754) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 13490512009) (lf 765688908372852748) (lf 13490512009) (lf 13490512009)) (lf 69826975227967) (lf 1117015862219309152)) (node (node (lf 2751766533) (lf 1130488178797658132) (lf 2751766533) (lf 2751766533)) (node (lf 1728659) (lf 7453340374375221149722) (lf 1728659) (lf 1728659)) (lf 3260715) (lf 16643981352))) (node (node (node (lf 1204363) (lf 981884781439172662) (lf 1204363) (lf 1204363)) (node (lf 65425170161703) (lf 138000118448170) (lf 65425170161703) (lf 65425170161703)) (lf 1603340847750594596) (lf 3408249)) (node (node (lf 94567463469188) (lf 112163608428616) (lf 94567463469188) (lf 94567463469188)) (node (lf 5570601027) (lf 675614716265152520) (lf 5570601027) (lf 5570601027)) (lf 2056403) (lf 918839886428602432)) (node (node (lf 12416393353) (lf 9371981942711529554020) (lf 12416393353) (lf 12416393353)) (node (lf 927853687049044106) (lf 828747003763834900) (lf 927853687049044106) (lf 927853687049044106)) (lf 3293443) (lf 8412580072309605793816)) (node (node (lf 1035923583015338118) (lf 1130496975025029142) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1549304248956297240) (lf 101166076510244) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3359035) (lf 8412535047308448284716))) (node (node (node (lf 4630814725) (lf 1035937872303685690) (lf 4630814725) (lf 4630814725)) (node (lf 136901614297241) (lf 138003608961118) (lf 136901614297241) (lf 136901614297241)) (lf 16711999717) (lf 3383707)) (node (node (lf 5435957261) (lf 13691076684) (lf 5435957261) (lf 5435957261)) (node (lf 8412634141899923931268) (lf 909828288926007304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2040055) (lf 1035937874518523976)) (node (node (lf 156136825372692) (lf 1130512367248523272) (lf 156136825372692) (lf 156136825372692)) (node (lf 120960038027460) (lf 7453367392674450538516) (lf 120960038027460) (lf 120960038027460)) (lf 3293453) (lf 918828887084204072)) (node (node (lf 24741897609229) (lf 1130511268944838682) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245066907) (lf 101166210547750) (lf 122610245066907) (lf 122610245066907)) (lf 3195205) (lf 9150503889449974857772))) (node (node (node (lf 1122439) (lf 1008926169741606970) (lf 1122439) (lf 1122439)) (node (lf 35738356244511) (lf 134703328641092) (lf 35738356244511) (lf 35738356244511)) (lf 61030076604459) (lf 125353386082344)) (node (node (lf 172037) (lf 14630600794) (lf 172037) (lf 172037)) (node (lf 15503794375) (lf 7453160222693544607756) (lf 15503794375) (lf 15503794375)) (lf 1007723) (lf 15436177510)) (node (node (lf 2885984291) (lf 1130496974353940492) (lf 2885984291) (lf 2885984291)) (node (lf 13893198023) (lf 7453340372176197894166) (lf 13893198023) (lf 13893198023)) (lf 3375389) (lf 12885426216)) (node (node (lf 3154468903) (lf 1103490771363348516) (lf 3154468903) (lf 3154468903)) (node (lf 15101305037) (lf 909831590682116158) (lf 15101305037) (lf 15101305037)) (lf 3342675) (lf 9371981911925203976236)))) (node (node (node (node (lf 286739) (lf 918834386655871030) (lf 286739) (lf 286739)) (node (lf 417811) (lf 134701315194918) (lf 417811) (lf 417811)) (node (lf 1585320401457348696) (lf 891820484265033796) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359079)) (node (node (lf 352267) (lf 139650862661696) (lf 352267) (lf 352267)) (node (lf 21475369022) (lf 138003608354910) (lf 21475369022) (lf 21475369022)) (lf 811059) (lf 112159514787898)) (node (node (lf 48929945346057) (lf 9150593986731289870426) (lf 48929945346057) (lf 48929945346057)) (node (lf 50032947060803) (lf 7453340366678639755276) (lf 50032947060803) (lf 50032947060803)) (lf 14093884496544902398014) (lf 864774695634141208)) (node (node (lf 94569074278532) (lf 1130496974890811412) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966907031) (lf 909811793030365210) (lf 14966907031) (lf 14966907031)) (lf 3457325) (lf 119853881704488))) (node (node (node (lf 1597587) (lf 9371972910223507357750) (lf 1597587) (lf 1597587)) (node (lf 105015777091751) (lf 138000118693930) (lf 105015777091751) (lf 105015777091751)) (lf 1099004218327990436) (lf 3506553)) (node (node (lf 253969) (lf 13422641224) (lf 253969) (lf 253969)) (node (lf 6644392003) (lf 7453178234893030866952) (lf 6644392003) (lf 6644392003)) (lf 1728691) (lf 12886040640)) (node (node (lf 6107160603) (lf 1103463281693196296) (lf 6107160603) (lf 6107160603)) (node (lf 1679437) (lf 828753600833699860) (lf 1679437) (lf 1679437)) (lf 3449251) (lf 112160387203096)) (node (node (lf 162730472685604) (lf 1130512368188047382) (lf 162730472685604) (lf 162730472685604)) (node (lf 52233044189211) (lf 891802891542118436) (lf 52233044189211) (lf 52233044189211)) (lf 3522875) (lf 981879282807029804))) (node (node (node (lf 13221568645) (lf 13690830906) (lf 13221568645) (lf 13221568645)) (node (lf 136352328261784) (lf 1130514569895690302) (lf 136352328261784) (lf 136352328261784)) (lf 16711999689) (lf 3539327)) (node (node (lf 1812111379) (lf 8486484170782192386124) (lf 1812111379) (lf 1812111379)) (node (lf 1630279) (lf 855758701897170952) (lf 1630279) (lf 1630279)) (lf 17114783927) (lf 13691347020)) (node (node (lf 6375596059) (lf 134699301928968) (lf 6375596059) (lf 6375596059)) (node (lf 120960037978252) (lf 909808493958610964) (lf 120960037978252) (lf 120960037978252)) (lf 3244303) (lf 1116987273641295912)) (node (node (lf 1351139264859291660) (lf 137999044706330) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 9224371956933029609626) (lf 891803991053746214) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260743) (lf 126455380754476))) (node (node (node (lf 1122313) (lf 1117012562409111610) (lf 1122313) (lf 1122313)) (node (lf 69823350956063) (lf 138001997496390) (lf 69823350956063) (lf 69823350956063)) (lf 7315742797) (lf 94567328596012)) (node (node (lf 83572884127876) (lf 126458870415456) (lf 83572884127876) (lf 83572884127876)) (node (lf 44535120453701) (lf 7453178237092054122508) (lf 44535120453701) (lf 44535120453701)) (lf 2056411) (lf 16644137080)) (node (node (lf 11208532131) (lf 1103490769752735756) (lf 11208532131) (lf 11208532131)) (node (lf 44535523156041) (lf 82469278318614) (lf 44535523156041) (lf 44535523156041)) (lf 3195173) (lf 105560230330408)) (node (node (lf 7449468967) (lf 134701180911652) (lf 7449468967) (lf 7449468967)) (node (lf 12913153249393756454942) (lf 108863999836230) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359067) (lf 1026920777309962294)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (node (lf 100067571941522) (lf 137999850258470) (lf 100067571941522) (lf 100067571941522)) (node (lf 6913040483) (lf 108857557385286) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 1400971) (lf 981890278997311552) (lf 1400971) (lf 1400971)) (node (lf 12953575609) (lf 6124985639985762959368) (lf 12953575609) (lf 12953575609)) (lf 2007267) (lf 123154362794042)) (node (node (lf 84122774184073) (lf 9371972930014716657754) (lf 84122774184073) (lf 84122774184073)) (node (lf 99739700883462732043010058) (lf 7453376395475658784780) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140204511772862) (lf 774702705905336344)) (node (node (lf 125355869642884) (lf 1103489670777962516) (lf 125355869642884) (lf 125355869642884)) (node (lf 135254024700054) (lf 84669778034714) (lf 135254024700054) (lf 135254024700054)) (lf 3424565) (lf 1144039658134208552))) (node (node (node (lf 872488965) (lf 1144014369366818870) (lf 872488965) (lf 872488965)) (node (lf 7010591510958326464662) (lf 134703463465030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13208400242012121219110) (lf 3375485)) (node (node (lf 81605370723245044590002182) (lf 9150593976835685220424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235375299) (lf 828753600028393480) (lf 15235375299) (lf 15235375299)) (lf 2023543) (lf 1116998269764829248)) (node (node (lf 85232590957989897410068490) (lf 1130494775062216712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 44535388921869) (lf 882806691967041556) (lf 44535388921869) (lf 44535388921869)) (lf 3211529) (lf 126454038577176)) (node (node (lf 90067113590792198824411146) (lf 1130525562327777302) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232909905995) (lf 90165859713060) (lf 52232909905995) (lf 52232909905995)) (lf 3350935) (lf 8043645201829859950636))) (node (node (node (lf 11074183301) (lf 1144026463994478650) (lf 11074183301) (lf 11074183301)) (node (lf 11585104751532957909034) (lf 1130525565012131902) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 136354878750920) (lf 10201653272)) (node (node (lf 10403094675) (lf 9150593979034708475980) (lf 10403094675) (lf 10403094675)) (node (lf 12027628456416746422278) (lf 909801896888844296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 206716307161176) (lf 1117004867103031372)) (node (node (lf 15101075609) (lf 137997836992520) (lf 15101075609) (lf 15101075609)) (node (lf 6376005711) (lf 693636811892932630) (lf 6376005711) (lf 6376005711)) (lf 3162391) (lf 1026920777309929512)) (node (node (lf 95119232770189) (lf 137999044952090) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510321755) (lf 909818391576526886) (lf 6510321755) (lf 6510321755)) (lf 3195211) (lf 8265123224305089069100))) (node (node (node (lf 79791760533807327459983364) (lf 1144040757645852730) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 69823216705567) (lf 138001997742150) (lf 69823216705567) (lf 69823216705567)) (lf 7315497005) (lf 100064886734902)) (node (node (lf 84022336846697872777953286) (lf 126459138850916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 44535120453641) (lf 738667310071709708) (lf 44535120453641) (lf 44535120453641)) (lf 2056413) (lf 119856096428122)) (node (node (lf 15235080355) (lf 134699570298892) (lf 15235080355) (lf 15235080355)) (node (lf 12396644407632502292496) (lf 7453232287984164061210) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3227943) (lf 13690830888)) (node (node (lf 1564847) (lf 134701181157412) (lf 1564847) (lf 1564847)) (node (lf 123710025195727) (lf 111063023337546) (lf 123710025195727) (lf 123710025195727)) (lf 3539291) (lf 1144014369366425654)))) (node (node (node (node (lf 1597573) (lf 139650191573046) (lf 1597573) (lf 1597573)) (node (lf 20669825044) (lf 1130511270018580522) (lf 20669825044) (lf 20669825044)) (lf 15369789635) (lf 3391859)) (node (node (lf 3020038157) (lf 9150611986836148224064) (lf 3020038157) (lf 3020038157)) (node (lf 1581241) (lf 666607517010395144) (lf 1581241) (lf 1581241)) (lf 2023651) (lf 9329000506)) (node (node (lf 101715094462601) (lf 1144034160576118874) (lf 101715094462601) (lf 101715094462601)) (node (lf 113813212455107) (lf 76973196640268) (lf 113813212455107) (lf 113813212455107)) (lf 3195139) (lf 10201022488)) (node (node (lf 88859811084653856798556166) (lf 134700107169812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53332287234073) (lf 7453250307880231714852) (lf 53332287234073) (lf 53332287234073)) (lf 3359031) (lf 1144050653250650152))) (node (node (node (lf 2483134469) (lf 1116998268757737530) (lf 2483134469) (lf 2483134469)) (node (lf 9076653869361651826838) (lf 16443179088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781959) (lf 3473789)) (node (node (lf 1695879) (lf 119860458373196) (lf 1695879) (lf 1695879)) (node (lf 11953940561512800755716) (lf 747672310840082440) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8523800679) (lf 13422878792)) (node (node (lf 119857170497674) (lf 1130507969201946632) (lf 119857170497674) (lf 119857170497674)) (node (lf 59928551661581) (lf 999900282278887444) (lf 59928551661581) (lf 59928551661581)) (lf 3326217) (lf 8412697165899917639704)) (node (node (lf 95669055742090) (lf 1130496975293464602) (lf 95669055742090) (lf 95669055742090)) (node (lf 104576584825608357357961290) (lf 882806693175001126) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3506497) (lf 112161729380396))) (node (node (node (lf 73735) (lf 15435874362) (lf 73735) (lf 73735)) (node (lf 12886450348) (lf 1103492972534120516) (lf 12886450348) (lf 12886450348)) (lf 59930565173291) (lf 109960223064104)) (node (node (lf 14161240211) (lf 9372062994310682837068) (lf 14161240211) (lf 14161240211)) (node (lf 12027736546106338197510) (lf 74774173384712) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16712130745) (lf 15033524320)) (node (node (lf 1835200) (lf 1103472078054785036) (lf 1835200) (lf 1835200)) (node (lf 7449731147) (lf 7453232285785140805654) (lf 7449731147) (lf 7449731147)) (lf 3293463) (lf 125351036928040)) (node (node (lf 12684992653) (lf 138001058660388) (lf 12684992653) (lf 12684992653)) (node (lf 794717) (lf 7453340383171314171946) (lf 794717) (lf 794717)) (lf 3211601) (lf 9150593961442522431532))) (node (node (node (lf 83572078723204) (lf 112163071557696) (lf 83572078723204) (lf 83572078723204)) (node (lf 140200686117039) (lf 1130525565817438282) (lf 140200686117039) (lf 140200686117039)) (lf 13503516619794991923246) (lf 12214951990)) (node (node (lf 100615582834835) (lf 15435907174) (lf 100615582834835) (lf 100615582834835)) (node (lf 48933166948361) (lf 747674509326467084) (lf 48933166948361) (lf 48933166948361)) (lf 1810621) (lf 1026943869403299936)) (node (node (lf 2751766563) (lf 134699570544652) (lf 2751766563) (lf 2751766563)) (node (lf 6107586579) (lf 891813891624452122) (lf 6107586579) (lf 6107586579)) (lf 3457321) (lf 15033172008)) (node (node (lf 12953444525) (lf 101166210834470) (lf 12953444525) (lf 12953444525)) (node (lf 140202833862863) (lf 882809986475393086) (lf 140202833862863) (lf 140202833862863)) (lf 3342687) (lf 9150449851752004452406))))) (node (node (node (node (node (lf 286725) (lf 8265060179407863906358) (lf 286725) (lf 286725)) (node (lf 1466419) (lf 1130514568285077542) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 909831585716060222) (lf 1843297) (lf 1843297)) (lf 3424613)) (node (node (lf 1138699) (lf 126456722931776) (lf 1138699) (lf 1138699)) (node (lf 1144019871287656622) (lf 16845226064) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 974899) (lf 1144014370239397942)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (node (lf 13490495625) (lf 855785093665898508) (lf 13490495625) (lf 13490495625)) (lf 69826438225983) (lf 1035953267681312868)) (node (node (lf 6778331173) (lf 1103472078591655956) (lf 6778331173) (lf 6778331173)) (node (lf 14698569923) (lf 855768597501820954) (lf 14698569923) (lf 14698569923)) (lf 3309867) (lf 17046683688))) (node (node (node (lf 1335435) (lf 9150566945342316298294) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503578662) (lf 134701583630378) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1603336999258325028) (lf 3424633)) (node (node (lf 112159649513604) (lf 119860189937736) (lf 112159649513604) (lf 112159649513604)) (node (lf 5033746499) (lf 675614716802023432) (lf 5033746499) (lf 5033746499)) (lf 2056371) (lf 12885426183)) (node (node (lf 828746454143238280) (lf 1144039658134257764) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 981897982156300426) (lf 7453178241490100633620) (lf 981897982156300426) (lf 981897982156300426)) (lf 3318163) (lf 864774698452910104)) (node (node (lf 1035927981061849222) (lf 134702523662358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12691900407449987383320) (lf 7453340379872779288612) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3391803) (lf 819749697295401004))) (node (node (node (lf 9463472261) (lf 109958276907066) (lf 9463472261) (lf 9463472261)) (node (lf 136902151184537) (lf 16845832302) (lf 136902151184537) (lf 136902151184537)) (lf 15504023753) (lf 3408255)) (node (node (lf 5435957257) (lf 136353133035596) (lf 5435957257) (lf 5435957257)) (node (lf 1026930679425286276) (lf 101164197216264) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16712130743) (lf 1117002667811340360)) (node (node (lf 156136825372684) (lf 1130514566271811592) (lf 156136825372684) (lf 156136825372684)) (node (lf 112713499443340) (lf 882786896194338836) (lf 112713499443340) (lf 112713499443340)) (lf 3326221) (lf 11543085096)) (node (node (lf 59926403964965) (lf 1130512368456482842) (lf 59926403964965) (lf 59926403964965)) (node (lf 122610245001371) (lf 999900283486847014) (lf 122610245001371) (lf 122610245001371)) (lf 3162439) (lf 119858310889516))) (node (node (node (lf 1237127) (lf 1026940568519524410) (lf 1237127) (lf 1237127)) (node (lf 69823350956091) (lf 138001863524420) (lf 69823350956091) (lf 69823350956091)) (lf 109412288176133265261609034) (lf 126452897726504)) (node (node (lf 83572884127876) (lf 136354072559706) (lf 83572884127876) (lf 83572884127876)) (node (lf 15503843527) (lf 675616915825278988) (lf 15503843527) (lf 15503843527)) (lf 1007707) (lf 1106026)) (node (node (lf 2886000675) (lf 134702523580428) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 855766398478565398) (lf 14966972619) (lf 14966972619)) (lf 3391773) (lf 981890277923356712)) (node (node (lf 4228243499) (lf 1130512369127571492) (lf 4228243499) (lf 4228243499)) (node (lf 123160135155916) (lf 104465953325118) (lf 123160135155916) (lf 123160135155916)) (lf 3178841) (lf 864791188308705334)))) (node (node (node (node (lf 548883) (lf 9371864823832450269238) (lf 548883) (lf 548883)) (node (lf 3959873587) (lf 137999850078246) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457348688) (lf 909834882237677636) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457383)) (node (node (lf 614411) (lf 8265123235300205346880) (lf 614411) (lf 614411)) (node (lf 21475369022) (lf 7453115184498247565320) (lf 21475369022) (lf 21475369022)) (lf 679987) (lf 1105978)) (node (node (lf 48929945329673) (lf 8486529214475047567450) (lf 48929945329673) (lf 48929945329673)) (node (lf 58829979623499) (lf 855760900383555596) (lf 58829979623499) (lf 58829979623499)) (lf 14093884496544365527102) (lf 10200875032)) (node (node (lf 125355869642914) (lf 134702523645972) (lf 125355869642914) (lf 125355869642914)) (node (lf 135254830104774) (lf 8191264180520473935898) (lf 135254830104774) (lf 135254830104774)) (lf 3522861) (lf 1117012562409111592))) (node (node (node (lf 1597603) (lf 1035927976967716918) (lf 1597603) (lf 1597603)) (node (lf 105015777091735) (lf 134702926594110) (lf 105015777091735) (lf 105015777091735)) (lf 1892455) (lf 3539321)) (node (node (lf 385041) (lf 136352864600136) (lf 385041) (lf 385041)) (node (lf 13356277955) (lf 693629115311538184) (lf 13356277955) (lf 13356277955)) (lf 9224480056518695862450) (lf 981890281211904064)) (node (node (lf 6107127827) (lf 1103464381204840456) (lf 6107127827) (lf 6107127827)) (node (lf 44535388921925) (lf 7453232284685629177876) (lf 44535388921925) (lf 44535388921925)) (lf 3547567) (lf 119856968712216)) (node (node (lf 1333088032240467976) (lf 1130514567211335702) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 51133398278219) (lf 891802892078989348) (lf 51133398278219) (lf 51133398278219)) (lf 3211583) (lf 1026915279751823404))) (node (node (node (lf 10000375941) (lf 1035940071326974010) (lf 10000375941) (lf 10000375941)) (node (lf 34638576115739) (lf 138001460625470) (lf 34638576115739) (lf 34638576115739)) (lf 2040037) (lf 9328607239)) (node (node (lf 5570207763) (lf 9150566957436944203852) (lf 5570207763) (lf 5570207763)) (node (lf 43435608825923) (lf 882780299124572168) (lf 43435608825923) (lf 43435608825923)) (lf 2023655) (lf 981896878281670732)) (node (node (lf 4228112407) (lf 137997836812296) (lf 4228112407) (lf 4228112407)) (node (lf 1695823) (lf 81369766690836) (lf 1695823) (lf 1695823)) (lf 3260687) (lf 1144008871808172072)) (node (node (lf 11611234469) (lf 134700509888538) (lf 11611234469) (lf 11611234469)) (node (lf 9224362949183415074970) (lf 891803991590617126) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293511) (lf 11543593004))) (node (node (node (lf 40134926016521) (lf 1144034160575987770) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638576148527) (lf 134703462678598) (lf 34638576148527) (lf 34638576148527)) (lf 7315742765) (lf 11543863340)) (node (node (lf 10000416900) (lf 15033253984) (lf 10000416900) (lf 10000416900)) (node (lf 48933166964805) (lf 693631314334793740) (lf 48933166964805) (lf 48933166964805)) (lf 1007725) (lf 17046757502)) (node (node (lf 11476967587) (lf 1130512367516958732) (lf 11476967587) (lf 11476967587)) (node (lf 53331750395977) (lf 828752501724708890) (lf 53331750395977) (lf 53331750395977)) (lf 3227941) (lf 1116998268757737512)) (node (node (lf 7449600047) (lf 134701180977188) (lf 7449600047) (lf 7449600047)) (node (lf 105785658228184424664121374) (lf 108863999901766) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391835) (lf 1035927976698921014)))) (node (node (node (node (lf 1138821) (lf 126456051843126) (lf 1138821) (lf 1138821)) (node (lf 3422855189) (lf 138001058709546) (lf 3422855189) (lf 3422855189)) (node (lf 7181475939) (lf 7382696016) (lf 7181475939) (lf 7181475939)) (lf 3309935)) (node (node (lf 1663115) (lf 9150566950839874437184) (lf 1663115) (lf 1663115)) (node (lf 1581247) (lf 828743704423596040) (lf 1581247) (lf 1581247)) (lf 2007251) (lf 125353654517818)) (node (node (lf 101715094462613) (lf 1035947768177016922) (lf 101715094462613) (lf 101715094462613)) (node (lf 99740291179273090748661770) (lf 909804095912099852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1148555360443547838) (lf 7084369463003828371480)) (node (node (lf 30239724216359) (lf 1130512368053829652) (lf 30239724216359) (lf 30239724216359)) (node (lf 135254830006422) (lf 828753601907441700) (lf 135254830006422) (lf 135254830006422)) (lf 3473717) (lf 1117019159478976552))) (node (node (node (lf 1409359877) (lf 9372062982216054931510) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925158) (lf 138001998348358) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13208400238163494748198) (lf 3391869)) (node (node (lf 1433739) (lf 9150620998433449492552) (lf 1433739) (lf 1433739)) (node (lf 1613893) (lf 7305658325498614562824) (lf 1613893) (lf 1613893)) (lf 8523817079) (lf 1116998270033264704)) (node (node (lf 10403070090) (lf 1130496974085505032) (lf 10403070090) (lf 10403070090)) (node (lf 42336231399437) (lf 909828289731313684) (lf 42336231399437) (lf 42336231399437)) (lf 3227913) (lf 10201415704)) (node (node (lf 90068884478223274941366282) (lf 137998776516630) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232909905947) (lf 828755801064947750) (lf 52232909905947) (lf 52232909905947)) (lf 3375425) (lf 8412580083304722071596))) (node (node (node (lf 13221666949) (lf 14630469690) (lf 13221666949) (lf 13221666949)) (node (lf 11585104751532957909018) (lf 138001460871230) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 61030211084363) (lf 9060171816)) (node (node (lf 12013707411) (lf 1026932872340865100) (lf 12013707411) (lf 12013707411)) (node (lf 98531217785703672605851654) (lf 909801897425715208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 25233924214) (lf 14630838362)) (node (node (lf 1573016) (lf 1103463281961631756) (lf 1573016) (lf 1573016)) (node (lf 7449747535) (lf 828752501456273430) (lf 7449747535) (lf 7449747535)) (lf 3211543) (lf 1116992771199516712)) (node (node (lf 103915460059277) (lf 1103473179177041956) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241869901) (lf 91265371340838) (lf 6241869901) (lf 6241869901)) (lf 3244363) (lf 8412697176895033917484))) (node (node (node (lf 79791760605864921497911300) (lf 139646433312826) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96111964126363120197550110) (lf 134703731048522) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 69826438324327) (lf 864791193341919286)) (node (node (lf 10256524826167014998022) (lf 15301689444) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 48933166964745) (lf 738667310608580620) (lf 48933166964745) (lf 48933166964745)) (lf 2056381) (lf 1117012563684425818)) (node (node (lf 12013887651) (lf 137998105182220) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632502259728) (lf 828755800259641370) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3260711) (lf 1008918473160097832)) (node (node (lf 11745452199) (lf 137999716040740) (lf 11745452199) (lf 11745452199)) (node (lf 140202833862875) (lf 12348751952) (lf 140202833862875) (lf 140202833862875)) (lf 3244383) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 8265123229802647207990) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 1130512369530224682) (lf 1499191) (lf 1499191)) (lf 15369789603) (lf 3424627)) (node (node (lf 5167751181) (lf 1116998268758081600) (lf 5167751181) (lf 5167751181)) (node (lf 1597507) (lf 666607517547266056) (lf 1597507) (lf 1597507)) (lf 2023635) (lf 136348502523962)) (node (node (lf 10268876937) (lf 9372063002007264231514) (lf 10268876937) (lf 10268876937)) (node (lf 120410416455883) (lf 6124994653782087483412) (lf 120410416455883) (lf 120410416455883)) (lf 3227907) (lf 83569997725720)) (node (node (lf 88859811120685952352403462) (lf 137998642298900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66526963769369) (lf 855785095276511268) (lf 66526963769369) (lf 66526963769369)) (lf 3408183) (lf 7527091331768779194412))) (node (node (node (lf 4630618117) (lf 1144019866924613690) (lf 4630618117) (lf 4630618117)) (node (lf 9076653868811560468630) (lf 16845832272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15503777959) (lf 3506557)) (node (node (lf 1695919) (lf 123158993305676) (lf 1695919) (lf 1695919)) (node (lf 125907840311491) (lf 7453250292487068925960) (lf 125907840311491) (lf 125907840311491)) (lf 8523800631) (lf 13422911560)) (node (node (lf 119857170497674) (lf 1103489669972656136) (lf 119857170497674) (lf 119857170497674)) (node (lf 112713566560397) (lf 101165002768404) (lf 112713566560397) (lf 112713566560397)) (lf 3178765) (lf 819749693805658152)) (node (node (lf 94569476931722) (lf 134702523695130) (lf 94569476931722) (lf 94569476931722)) (node (lf 104576584825608357357961242) (lf 891813892429758502) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522881) (lf 8043699245025388494892))) (node (node (node (lf 188423) (lf 868410) (lf 188423) (lf 188423)) (node (lf 1564735) (lf 134703328395332) (lf 1564735) (lf 1564735)) (lf 59930564976683) (lf 1105960)) (node (node (lf 1220629) (lf 123159932829786) (lf 1220629) (lf 1220629)) (node (lf 13490512067) (lf 7231790286609372577804) (lf 13490512067) (lf 13490512067)) (lf 136905708437688) (lf 15301927012)) (node (node (lf 15033958552) (lf 1130493675819008012) (lf 15033958552) (lf 15033958552)) (node (lf 6375989319) (lf 828755799991205910) (lf 6375989319) (lf 6375989319)) (lf 3326231) (lf 7114014760)) (node (node (lf 103915460010125) (lf 1103486373316771876) (lf 103915460010125) (lf 103915460010125)) (node (lf 761933) (lf 909820588586516522) (lf 761933) (lf 761933)) (lf 3244369) (lf 1026915280154820652))) (node (node (node (lf 900803497552822404) (lf 9150503900445091135552) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 140200551833775) (lf 138002266177610) (lf 140200551833775) (lf 140200551833775)) (lf 13503584176538181550126) (lf 981884783653765174)) (node (node (lf 10268893331) (lf 136354877866086) (lf 10268893331) (lf 10268893331)) (node (lf 48933703852041) (lf 828755799320117260) (lf 48933703852041) (lf 48933703852041)) (lf 137455329837244) (lf 1035951068658057312)) (node (node (lf 6778298403) (lf 137998105427980) (lf 6778298403) (lf 6778298403)) (node (lf 1522266157645053970) (lf 909828290133966874) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 3162411) (lf 15301640232)) (node (node (lf 1433773) (lf 138001058676774) (lf 1433773) (lf 1433773)) (node (lf 14967070927) (lf 7453376422963449479230) (lf 14967070927) (lf 14967070927)) (lf 3408225) (lf 9371810780636921724982))))))
set_option maxRecDepth 524288 in
private def p21438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c06f8d4d020e270408d8125134224c44e8805f006e334c4e1814f0aee155431885331aa201d46a9c0c71399354617f89cc998f02440ed8cc683ef189c2dd417182e207dc0e04d4f8c4a31fa6a6c0e30e6d08a6275885f0452206413989049a9707cc0d14d4789ae34fe27986250c7218da67dc5970afb18642be4caf894a0e3a653c0b5195e01d209ec09302791c6e105871b043520d6649821a8e37166c2e0862f18fd16960f98ca68453217c2d28d3f045233ec14a87fa8b4b28c469e8d3f04521fec275883509c2082c12b85a50c8a1644311821b18fe20cc123871b0216294a664ccc90b0517be21f81a88a1b18e42f742299a8e12fc10784e104ae16a42d686290b821684326822901e6352c2864d4789d6241269fc78309c213ac14582831a7a03cc6a3820f04ae16942d686450b821644311864d1906353469f8219030e113c4934d3f89c234fa6a6c4e109d624a46458d4b893612946a54d4789d620d414582831a7a03cc24d84a51a8e20cc14785bf0b82193464a8d4b87d20e4a6a4ccf90b05351e3c184e10416095c2d286450b2208640c3844f1055189e31486269a8b154405a4d3d938606544d54c418416086a450c28b114234f46204d439376270c253849b134208fc11188a10fe1350614989c0914313ac6a0826104e622826a0c4eb106a099c3fd4d3f9a6a32361468c8d0b4934f613487f09a77082c10c4d39949a0d7452b4d37812613b401b8993027b035409e4d35841e09cc12b46438c8a190c64a4d33937a11944e44d27823201f261ccc39126108be033822f020934760928d2699e7082c68e447b99e611ea2bbc0f501a2032c4c2447b80c2153c2bb80b508f6067a698c1b719ab02d466a85808aff18c42bf4d2f89da28846318a1e9a5b18842ba4d2b934a263449b8d29821203d2693c29502ad047608e807c9a4b188429b4d2380be03da690c465140d347e276835d06c2281c6318a0499e3017c6784d1d843205d412b4d1b8c8a169268cc4ed1a2f318c5364d158432324e64984d680ff012403f4d13940e10c453445418c661502688c4ed137627242188c63138d30be24884f3185e186a298c5310a193426536838d150533be319858099d3018468445d18a9218c429f4527812233a228dc0350a4e01dc0ce85330022146c2e382d68ae30d741b08a688a57174405a852b0aa5149e2b885790a36149c29985cf19dd343e2a680b48a4302d42a4854d0a36148429985cb19df33bc03b4d0d8c42172a685c06100c62812684c1670339341e2188d05854e0b72681c02b0381065604981949a03318c5394cff8ab203d267ec073000a03d267dccb7138133d667a80b499f318842ac4cf78ab218842a64cf58a9e33ce21e80f499e302d42a685210ab203ea677c00905ad33b6045808d137932b60488cac99d718c42aa4ce9808e0292666c05f1999339e083807c99cb02d4657ccaf0a65338e2758293045a0a0a65fccbf0ae133860a480f499bf07ec11d4cdd8c6215c266dc06500f9336631885c699af14842e582d499ab18cc2a54cd389d633460fa8ccf852e0a12666c0d1199702d42a68cc98a42156407b4cc780a20292662c0d30209330e2ad86150aed330607a80730aaa32fe318853298a7025c6294cbd8a4e15e265dc04700f932e632386118c721842658c579016a149c2a8419589da32c20c7c18f0036065265bc4ed0277024c09d4cb5812632c2659c167033532c606d813e995f18c42a44cad809e0292655c4ed06be0d6c654ca7518c629fa653c16d0345020e0328082994b12f428585318c8614c431ac63509e5328e2768ca1812604fa64fc2cd0729308625b8c20993b0da42094c7f896e135a2d1c4a509360e52297c52f0b4505d663f85a482e705cc0ba84ae99370f742064c99820208ea64bc1310289325625b8c8498e731cc2d24c938c4a324631c85928a5b14b43134c8f8bfe1032121c4c70962090c26f44d9896e1362646c5310b6d322e25f850c99130a3c1148c878b6e1676322859c990b138c2864c838976135a2cac5950a5b0a3c29685ba9903190c63fc6450b2131f610d8c5789e6315c2ca4c7b8412086a63cc2090332089a30fc61f092131de27584c30a2931d62f986030b5517b632285ec98e719143114c718a5a16841144c6f8ad231b6314859498d708040604c69897e09a41134c67803200b41614c6581ae039a191c2b30645318e04b836505660caa630c25b09fd316e62d839498bf01ac26782e880ff019408f807e80030024002800106a60bcc16a80f718bb173421ec6150ab510e61748439087a12ba62dc4cb080910a62148c5989e6181c62bc6290c750e46267839100d60d941744c55812e2544629c3670655314608c8156989f0f941a44c4d893a12a41c94c4b82320562624c065188f049403e4c458226034c0744c4387ca0d32620c4eb10ed30fe0328080987b0194183808098770dc42e386310bb50c8e04b836506450e5e1cb849f072130e64a383b912a130de0ac841109fd30d6279828d0c6e18e42dc4c3389760e7c26c4c3187ae139c187846d077b0ef427985ed185f191431a4c2d89ae1094615c6250c0b18e43024c29894a125c613c3e509fd309627383d7061e0f0a611c3d5077d308626b850b183f188c09cc6450c85037606e8138983b0e6c26d4c1b8976136260cc4870431) (ReplayFast.packedGroup 6 0x22c0a5805d016a153431085cb144227e46838a1f071a21da683c05d1a0d05c60b7825f094e126c5168a7f012a05c450a8dbd0ae20c441c6823f136e088c09887f09b7b28b404a8171142a097c6c4814b0116017405a854d0c42172c6de8a75071a0edc4db4dbd854e36e66dc8dbb85ee2a2a6dcc05d05a936de2a686210aea15243188533145a02540b88a1504be362402e89f703e206ac0b18d790382066c08380210056087c1118105136d2916111800690ef26941dbc0d1044633c20b7c16f10ee0edc23f8a4514a911fe6db808b029609442768c631b722a34539836103d2017405a85490c62153431085cb1b7601a42a786150b66152c31985810bb607cc541847f1b6610bc0d281a902c2087c0dd847704f111fe04b84ed053e11fa6ddca8d14e60d8402e8a1108620b6a1dbc16f151a13b443b8c6314e60d840458a2b076e334c52a814b1b750ede0b78a2b03e20eda6dcc4ed18c636e45394dbb89da318c539809703e227cc6dcc2f5150521de0b788771b6f031c5414da58882367e21888729ad707c46b5487782de29f443b8a5502de291627581f5148a0a1243bc16f151a0d74045805d029607bc05a854b0c66158c2c085d51b3e358443b8a2a9b3f05bc546835d0116052c02e81ef016a152c31985811422367c515846504a2059c0dd4d9f82de2a341ae808b029601740f780b5012a152c319851d0a9218c429f816f011601740f88d6b037a07044bd81c302c200d4186c3ad061a04ba657c0b50a9218c42ed854d0c42172c04b84ed05ea0dcc19682d5053e0ca251bca4b050a0a4c51b4a5789d617be50085ef05091a8610f82888bdf0a4c4ff455199a6295a0b7c49b09da05bc6318cae88ff0ca41968372876f030c0638a251ad625da1d6c0350141089608d8156844302d42a885fb0c2e11fa0b7c3b919560534045805d14f2031c0b781e3016a153c30a85b303e2288411081f5149908860f983b9044a29fa0b7c3b914f2031c53f83ad076e32ac0a6808b00ba17bc0b78a2103d202d42a5854f0c6618542c085b3044201a43508d8199a62932350ca7f09d6094428386a101810886275822108c736dc5264221940e059c0f4814d011613841288507036a06ec13c846f08c608820b7c05d012a05c40e08a07004200bc0b0816f03da27ac05a81ab007215246588631085e360468945ef877229e40638a7f19560534045805d09d602f41b582cd1b4a28840f480b50a9e18542d985ef1b3e36de1428293147517be1dc8a7f03d20534128850704f2087c2f78225829a07a41124da5817a02e41dc8a7f19560534045805d09d605c40e08a07005605840b781ed13d602d40d580390a92153431886210a6615d4039819b020e087c08282891b4a088c5264db59a4a160a6d6c35100ba0a9c6d64db380ba36b617a82d6948b0a4c522412f825e004a4f9c05d02e20704508816f03d636b44f94db180ba0bd416d4daf801e0b526d6c0b5035600e42a68d2500ed36ae12881349b5326ac4d78d910635369e6718a168aa7154c05a487787b2094427084eb08ca0eec6c8816990ee06e40dd83170a0a05a26d2c9b5077226ba6d1c9b706ba26ba6d0cd611b41366e6d181e71b35368e6b0853b1431147e310851e9b4334bc1ae8a2c9b3b14ec6ce4ca989da32a26cfc4ed1496295463183b91499367650c8d9b83d2295a1f8c50707e136660d48205043e0a2c13b4d7580ba02d42a786150b66153431085cb0a9618cc2c082f105420b5c21781a50352058410f81b51aea09da6cbc2291a66275218dc465063514ee0f3853a9b2b0fa46c9c2cd093612941cc416b9a4a177a0b4c16b02d211d46174d9183ce09440078011026a0c4c0dd452180ba14826c7c52b05b536366318a7c99ff188467f45718ae229d41ac8a7e9b17152405a4d899b1207b40f78a009b1328540f58a569a03340453e4d818a6636026c3c50707720fc2112c4ed09c213ac283825110de09e443b83b9076e0eb42318459140e08861128221185d3616232886a996332c40ce49dd942e06fc4ee4d8388ca28626c0c2e905d601da30ec6390c3a12426bfc5790bf6157407d4d7d82ce09440e181b49af70984134886e9af301740d5803900e533f6128827699830bfc52949f7945a06fc4fb453b83de28b2003c05d0a7617ec2bc819b001a001c660453b80ba14ec2ae8cfc99570d8c6554d778c2a16ca6bac28b038608126b9c5fb0b0d35c66b889d4837f05bc0df4d7184a228b26b7cc45047d35b6069822e9ad702440e981bc9ad30cb40534d678ba202d26b2c54b0169358e14e824c9ac302540b84d5f83ee0a420dfc095039e06fa6aec1210499356e0a089689ab334942a14d5581a203d26a8c2510369350604681b4930b099c1464229996e08a22d3c6470b2718e42d345558c4a18e42c98c40845315544c282290a6f0194024811f00f908a649885371a8214dc11484a70936354414e82389aa315544c2811301a61e0c6a889bb035635526a8c229046227024e8c5e10b6a151a29bc9d11ab2354429b4d5989d6350e0fa82848a6f27442aa898504521e0c253849b0a6e08dc4dd8d430356034c08b8d559372354e02a80e68a6f017411481f31aaa354c29b8075021a270411889a08a6f14dc31085df139a27541ab8d5786ee101c0ae4d55806a00e44ad89b90aef076c10245558452)) (q (ReplayFast.packedGroup 6 0x16466383490589279e2838a7c91a313d427684eb12f6141c1f7836f062a23446978d6b069125ee53e8a2b062a35ac19a897a908704b402e806f069e022c0a58d89016a27cc4f3854f0c2a17e452d884305fe052c1a78a6387e22a224f9c54b0c6616042b1814b011632a46db8d9113e5296e0a5834f14220fc450a484393ba210a4f9c54b0c6617541a780b900de022c6548315065a0cbc19a8a6712fe014c053484389da318c2a786150bf2152c31985d500de27cc6db825105c2210a4f9c14b069e02fc05c806f01160fc44f98a7d063628aa4eec54b0c66158c2a486310a66052c037808b00ba0024007807500ee04d408381ab04a2277452bc29d02ad279e03784ed09d629cc5028a750a0e21bc1288a1f037e279c0d5879094a7287c6b581bd12de070c0504a3b83d602e4045832d065e0cd452d896f1ad6014c50f8d7d015128de0a5808b00ba00246c88077143e06ac0df89e6825b022c02e835305ea04b46c48a3b14aa053451b4a3b825a362417a8353011601740a58a37816a153431085cb12ed258e4fc8d6b12c525de16682d505b60a7c1538a371a2629fa096c2f506a6022c02e812d14aa28040a685511b1210c46c7416f92d235ac50c412d86a60b34045805d029636241b580b50a9a18842e585490c62176c29980b905ea0d4c02e84ed05aa0a7c004832900ea0cb40838371080e0562037c06f025a031c427412d825a01bc427412d99a601bc0b7855106ae366c096416f80de15441ab8cd31b1204b6096816f00de022c02e884594960e344d58a5301a205240868cca82e302d42a4854d0c62188429985cb00ea002416a412d80de213c09681711b8201bc6c0805d02e205bc27684eb080a101c17a83531089213e6698a4e825b01bc0b8855106c2022c427897700ba21542e586210a9a04b405a485586c20b3402e8855053e0a9c51b8d13143a0b6a51bc4ed141f025c195497783da282a42ac36100ba0b5416e82f70862283a427c06f0aa2213c2188cd31401213e02e817102de13b42758405080e01bc2a882f506c21a8416d4845854e0b54350c5c70c6217be2ed837682e313ac05f806f02de0da451b84eb017e01bc0b88a4f050a0a4c51f446385ea01742f7417180de05bc1b3846302e229346718a3a82e304c4231806f0aa205c40f482f5069e02fc05e808b00ba0a9c23286a1034a05840dd8cd70b051a8617a844b108d17be15382d488c701bc0b7817106ce02fc27586a108c605bc24d8369094611040378551017e13ac2328873086217ba350c06f02de15440b881e906ce0d3c05f808b00ba13ac09980b50a9a18842e5857514ae059c2188dad033e1a84526417180de05c46b08da7143105c6037816f0aa20d9c1b480bf0172128c24d8441026205c407b88451ad6334c50c484580de334c4b440f789ea026419a834901ed05c62758a21149a06f4101828481ef13ac428885508ee213a037c16f01ee030c063875f04a225dc048806f025e268c68c825f07d2129c24d8a791a1236fc505823f04461fc42328a86825f0da4536406f81ee030c063897701221d7c128806d09da128c24d82cd00de268c0978a8708820c9c505833f086205c41848844934701a453d406f82de0d9c037412f94f22a1c232812e8ebf25dc6b58a24816328b46b5897e80df03dc06380c3016201745438a7912ee0a9c6b58a2504a211940b486330b920b54037875e82d3158c2c085d502d104be16684a30936369450540f781ee04bc4d184ed18c60c2c654835714d9268e4d1812f89da05bc27580f706ce1014203809706560ac414f8327065a318c09781e70296022c02e80b50a92153431886210bb6172c5318a5b1a32370e17d83709b83025c276832b004629ee0f980c094c7017416a817185ee0bc453140f781ee05c453f835714f105c607b835d06a22a1a07bc12f03ce052c0b7808b00ba02d42a5854d0c6618842b185810baa15640b88dc102d229a41c689af01a203dc0868a7a9b8305c409781e70116052c02e80b50a9a18842ac816f1b7b01746de80d101ee04345454dbf9a1226c26deca75071a26da1dbc14b01160eda1dec36914e905c609781e70116052c02e80b50a9a18842e5854b0c6617542c0856304a205bc1f484e102e205a450e83bd05a9287617b8a7a877b16040458011055206ec1ec8459077905a612881e70296022c27084eb07760ecc6c8846502d105c653f812f03ce022c0a5805d016a153431085cb0a9618cc2c085631b2236e2097c16f025e0c2c0b889a319520d5c68c49a386c20d4c543417189da0d9c04b832b005e05c40f881c082e313b42758367080a101c04b832b05620a7c193832d061634bc50e89a305e2171c31885db06e22892097c171025e0d5c1ae8a78825f05c40f7814b02de022c02e80b50a9a18842e58559025e35845108cb11a0f287c1c689a501a203dc0868a289963358415389a380ba0b5417b8a28825f05c40f7814b02de04bc43b430d80ba28141c689a301a203dc0868a0e825f0254045805d016a05bc0f881bf1ad606f40e081c300420584097895f061a29a24afc36901810c362a586330a3a1524318853f011601744f3896f00720c32097c08b00ba02d42a586330a3a257c01c8cb1140e0a9c0974cb180ba10c40d58cb092bf152c319851d011601744f5895f054e00d4097487783de) (q (ReplayFast.packedGroup 6 0x293c118807789da13ac128850710dd00360028011001a338c51f400d800a00446b0806f0116017403b8d9d016a152c2a686330c4217542e58a4f0556370423c8a1d054e00346dc4077800a00446b0808b00ba01dc6ce80b5149e152c31985d5000a00446b0806f011615241298367150e003453c4077800a00446b08d9d149e022c02e80b5000a01bc27684eb05b609444378507150d001600881f300d201bc276800500ee0304095869280ef334c002801103e601a4037808b00ba13b41568d9b016a15343108559026a0c6c2a88a551496318c4af807714990c6e0f98d6100d201bc27682311b7a370418d825110d61a4c232895f14d10c6e02e8d06846313b45398a2b151a318c1288d8514f904d6045805d00220ab46cd80b50a9618cc2ea8d6100de13b427084eb046228642a88a4b18c604d452642ad800a00446b0806f0116017417a8d9d016a152c31985d5055628642a8800d1b822932155c54d0c42172c2a586330ac60044037808b00ba370416a8479001e36aa129c06f01162a34515847f001a29f2118c005002207cc6b0806900de04a427684eb01821a4c37d85071ae100166698004801b0a9c18d4005800a00340a5830d06d2292a006c005002235846ce806f0116017427684e109d602d42a586330baa003450c8a4b0aa2318c1b48a4d14aa04d62328a4910d6247418c82ab055a094c2818331066630ba006c0111ac23674045805d016a153c30a85f9000a01bc27684eb13e60fc4006825110d621bc232847710d210fc539836714d100365158369143d0016008806f0116017417a800502960524186855113560d9c52682a71492175c31085cb046100160088d611b3a01bc045805d016a00142a586330baa003452a855106ce29341538a48801b00446b08d9d0116017405a854f0c2a16cc2a686210b96152c31985810ac600140f9806900de15241288135001e00346d981b5085e070c6cc45499ac228ac1b384798a9a18842e58d6119622882002c2f50022022c02e80b50a9a18842e580051b2a08c61188a30800b022c02e80b50a9618cc2b185490c6214cc17a801103e601a403784ed09d60b6c128886f1aea04d42838a67019200140668075133e041c074c05701d10b6e2a786150bf201bc1f88db6846307cc0348231035210bc16d430d8296053452a401199a60042096c1e5196501de27680951b061bd2008c011149e004403784ed094e126c2758077025a0c345368c63071a08fc6d18a871a3e088c414847910490c361b08a86825b0d3c2768cab151a0d841ae8d8d0df101de0a580110116017403b812d1b1202d42a686210b9615643508855061a01dc008812d0296022c02e8d89016a153431085cb0ab21a8442a83e9076e36fa350c05d1b7a36ec4bb412d80de13b4251849b09d602e405f836906ce2a1c0978a0b14f21104218891710d22464232826710ee224c10181bc80ef052c045805d0022362405a854f0c2a17e45438a83029601bc1f8401188c601dc50080110116017427684eb12d210142038d89108a0bd4350812c92d301bc045836906ce292c2a88a4d08620a9c6d68a490b92234631985d480ef01dc231c35306ae0d44654407782960044037808b00ba13b403b8d89016a152c2a686330c42158c2c085d50b96156409684631b7a0c340358c63071a0edc6d4884310ed118e27684eb0116052c02e80b50a9a18842e5812d0a9618cc2ea85810ac6152431885db0a6610142038a0514ea29c417f8371065a118c5348521812e0c9a231c06f011628dc19a831b12de35ac50f412d80ba0bd44bb407782960044045805d06d20d9c6c480b50a9a18842e58077140a118c50340778116052c02e80b50a9618cc2ea85810a9218c429f836706d202fc05c806f00ee0bd41de8a6914760c6418a84650012294a03bc08b0296017405a854b0c6617542c085630a9218c4299836906ce01bc03b8a69147628dc18a40778116052c02e80b50a9a18842e5854b0c66158c037807704a236bc09a40778116052c02e80b50a9a18842e58db710ee10c40df85211b5a06ac4f5401180de022c02e84ed025a0fbc0088a551402292c0a68c63149a36242a880b50a92152c31886330a6617545248cc100ed0fbe276835506a23402008c011025a01bc27684eb1b121be403583ef14222854283886f0df609444fc81f101810fbe2768c630116052c02e80b50a9618cc2ea806f09d60fbc17f896911a20944437897b151523462a786150bf2152c31985d5029601bc04588d11b6d25a6045814b00ba02d42a786150bf2152c319856300de003c09a825114c636da1f7c4ed18c6152c31985d50ac615243188533029601bc045805d09d627741f7825110de04d40028075020e25a44bdc31b13cd25a652b8a4687df13b4631806b0a9e18542fc854b0c6617540a5806f011636dc4bd850707de10244218a288df313b42758a7314ea141c43786f904a2287c421c1f1012a0302008c12d00de022c02e84ed09c213ac05c80bf069e210c52a8a4b029a318c5268d890aa202d42a4854b0c6218cc29f85630b0217545248009001e004415582ad026a25a450c825308ca24740db83190a0611d41988c2e92d335ac0de896903860cd40504a4986360c5450c83351ad625a203bc4ed18c6293402e84f5053e00241518077149206ac4f083010856) (ReplayFast.packedGroup 6 0x3dc01989fe81ef13d41a484eb044626c44ac89ad066a03dc218827311b506d66b581b109d603ec1188963036a282a07dc4ed01f6208a118c4eb086229b44b781b5866a203423b880e81f720bc187880a8163022c4db8a87016227dc53a80d101f502e62b88d0b017104d624d85711a16003404a81f1038200ac01081bd038635ac0df84a7017204ce04d8237023b046408240fb854e00f419a80c50142004c28f85428173001403789468137008400d811c80df001449a894b126624ac0f5803d066a0314008cd6701410036251849b0022365c0a58149061a29345008a190aa226ac1c684650882292c0068431026621ca008cced000a02e46cb8135002224f45188033853a04940ab4011894e126c11f806f09d609440088a07135e29fc030816701a2088c3fa87f108ee35fc0cf4011894e126c11f806f04a200cc0088a1508ca228404d89fe8023094411180111352228404dc29d107500ce12884ed0ce619d43f587f106220044232831301a228540b383b701f6156c30a85230b0a004c0da80330136070c052897e826b365c253849b017208fc0378a19144227e44d28a2d04460d7409a83b7000a24dc03284f5144a03144b2804704520d1418180808453011c09fc091014d04d651684ed0946126c27084eb143e11041f887ef104620c4417824f07760ecc282846108ae30ba05cc0b91b2e04fc628811900ce129c24d8134827f001427684a3093624d449e894712aa0944232886b18720e342208d9f128904d614e8237020a006469340b980ce01bc6768005126e28844fc8061145a0d7408c8135017202d209aca21145a0d744fc80610a9a153c31086150b9617e409a813f145504d65108a2d06ba04d44de40b98172289208ac11500f904fe1c68a1f054e0fc416e41359b0e286205cc0c519762592037c06f03ce0794500406f85b62862002ccd30009004623189b6800b0014114805d09da00444e18d3d0aa2024c09f8d37005a03544c9810900de02340f48465149a318c1958a4b069e0d9c1568a4f14aa0bd40a88ca680df004409a81f11431004600880b91ac232dc0378097134502e6008800509da02e4118809718c60cac4e3802d027d08c605c8011196e00144e3806f00d6210a05cc011000a017427680b90616025c193832b065a00b414f82b1194627144ea8d1100760bc41b082dd032b171c31885c3057502e66c48cb7059a15c4002805d13aa26ec4e4806f08620a9c0df82dd1372173c0b181ab0bf615e40ce406f800a365a008c0050022094c097806f1ac214ec05e8d610462065427680b9027e00ac064834f1a96087c15689b1144a02346784231800a2732037c0050022094c09780bf017213b46c4806f139a065409f802b019203540e08d17055a08c2129c0bf0172001411484ed150e0d9c4e68a79027e119401581c1144901be24d82cd00220014252831a80230d3c05f80bd0172001402e84ed018e0044129812f0662358429d806f032a04fc01580c901aa06941b5830b18c634bc4d68997011a042405a8d4b0a9a087c67f436b887e0daa198c0050022094c0978d890661094e05f80bd0172001411483bd12be0d9c129846514d10cc6063834f017e02e402e84ed00de065409f802b019203540e082310616318c6978a05135a265c0468223021233d2118c34f000a08a402e8231011a02d42a686210ab20cc42328a07135e11ec4cd433180ba26dc4cf847b142908c61a780bf01720174036823113f226940478223016a33dc695406f818e0d3c05f80b9000a08a402e84ed138e27546318d33139206fc6b581bd011e26e44ad81c3016a00e419a85d10141004605f80bd0172001411484ed0662065409f802b01aa070429d8011034a10bc23c836708fe0bd4063834f017e02e402e806f046226bc4cd808d006e0424653447988f20cc2008c0bf017213b409f802b038203540648195000a08a4253849b047e11e41b3801108ff053c4db89af08c711944d240118a76031c1a780050452017423183f1011a02d42a686210ab2004402e8431136e267c23dc2231a51118e166849b09461104063834f017e02e402e84eb00de29fc5038231135e266c0b3808d08c511e60ca8d9288c7088c084847b10610fc6516843113f10cc6063834f000a08a402e89d503de0cc46b08ced1a660d9c0978cae866300144ea81ef05ea031c1a78229137610c41f88d3306ce0cc21f8c00500ba06fc6b589b912b606ac28d4331800a27544dd8431059a126c251844103de031c1a7805d09d604bc4e985070e1202d42a686210b9636c218dc9cd032a0e6216dc1eb13f10ab600280c7196e2732155ccd90a6504d600284ed13862864049813484a7001427689c7026a287a118c00509da272451081359a0604fa097c14f02a626d40ca89d280df0174047852b1b5900166698004801b28042a884ed0946126c2208a4b0862245a002c06f000a030c06384ed0946126c2758a4f150e1d7c128807710d621bc541846508ee29e44348c6306ce003422040119a422852002c01100d235840f98005069e118c0978da1026a15441ae800c826b32ac03784ed04620944536869312bd04be231834f06b200366e08a78800b0014006814b109d0036669800d000a00446b0806f011601740978d9b016a15343108559149e0c6c5128077150d04be0978a25150e)))) (q (q (ReplayFast.packedGroup 6 0xa8416a4637885e0ba2319c20b04a911862308ae08c6314cc67585f28b2b165410c46298b720a32310c1c30ba5187e21e85148b8b17146bc4295852a089230dcd1b0c6918661ab8ad88c2f048c66d46159612184e0a08b368c1f041c0ab460d8242055a304c073006a2c22303c16719ba066c301c21f0501180615782e88bfb0a0c2fdc4cb08fd17e606981048be705240688d228bd70abc18082c68bcb01440ef80a48bc704b466184e08bc303340a48d228baf0abc16345d582ca00e40db8db500e5174e0da81b68ba301d45e982ff17a1173e1f2815c8b97132c2e3c3fb08fd17162998ceb1a45170605c8bc08adf15bc2c145af898e01542528d6e8943134411f423d837633bc2d74235846a128411e401181120042298c4e30a6110e6035843887230e441c9416980c205a22dfc08d1aa116d60638dc28b67138c61040fb80ca03ea07bc06501ed02c603580b08b630d4c6d943ad81120eb22d6c4e919e516962748d348b43138c645459b89da3152039c05d00e501d602e807480f3017403c446989ca11a2233c4e508cd0f0627383c0833701840cd40a1811202820dbc08d036d0b6603182d885af018c16b4317811e0c5a16ac06305a9067e030819e833b01840ce40f980be03e207ac05f01e90c5604783148633023c18c41bb811a06ea284c4e30a11095627482548787139c1e143bf89ce0efa2c7c4e718450966274825884af13a412b450b89c6142a287c4e30a1d020603380808b1b18a430f45878c5216822c0c6290c0d147e31c851e8acf18e42b3456f8c4215ba2bcc6311b15141631885048aeb18c42e945718b8216fa2b6c5c10b5915ae2e0859a8ac717042c7455b8c0618022acc6030be51546301856a8a9f1864307454d8c321822248c6450921152e322860c86ff16d41bf45498b6a17f22a1c5b50bc114ee2fd86168a33185428c452b8c2a17aa289c6330a2514a631985c48a4b18cc2b644f38c8213ca291c63f09e5147e31b84f28a3b18f4279451b8c7613ca248c61b09210dfe2f2837e8a33178c1bf40138a52004a28bc5250025145629180128a27147400945058a32004a281c2510296079c13b412d80c204b2270c0d100be338226fc04719b5129e0328d26894b015463240a9812202a20d1c06903450c9604b83248653025c19441a780d2069a0d2c069034906a603481a8838302540e041bd812a06f224dc4eb0a2911fe275851288f713ac28b43cb89da0f2a1e6c4ed07990f3e27683ce879313b41e442e980d60ba2082c067020902160328084814b024405240ab812202aa216c4b3085911e625884de81bb024c06e4137812604da1e8c4ed07a1118e185807c87df0d4c1f7412f829604ba230c1171ad90fc60028954877b00144a743bb800a252a1dbc005128d0ece002894486d700144a04361800a24da198c00512690cae0028932864f0014495431b800a24c2189c00512790c4603380471a4d0c36033811b02090b8e0a08b3085c32a6c0a08a8e85bb2bec0a08b2e85b7019c0898cc4855b165c30c858c814f024405380a502b2055c1f2825b09fe35344cc411d80ce0472118cc4917c9012e118804b16e109e60238c4917b1094e023806519cd093e023823180ca311c5bf41b9829601841118d54836b017c66441b1821a2f4a0b7c10d17c105860f58061029633f40b08cb282d307ac0a58251196609e40b0c5750c4216c208acbc1016b088c5b140818092045203eccd3001b32dc0064077800a24ea037c453049500360068d611b2e01bc518806f001a001449e8069024a01f402480471ab6264a037c00d00d235846ce816100ee129c24d84f700de02d40f080471a4e01f4092823903e606a4040809113460b8c2d140b583e601a4253849b040a06d414e801b1a96069411c81190896021203bc25103e6052c6b08ced00d20014276894712aa0d7403b846510d61a740b4895f0c6625142a58613054e02d4002894b018a24ac4aa84650d3a0d740f9806902de08140e181b908fa161c21785fb034a176400d8d69062d01be03781b0836b0a740f98069094e126c693823901ee06a20d8c069094e126c02585a51a4e08e20b7c005053a24ea0b0c00d1ac2001449b81610092011c4c6814112c905860028d61126e01a403e8125142d02d62b880b500c61a6c2328a74826b33540dd413380ca012c0404077800a24dc61c807712a103ee02380f78896020205cc0471891026e2a780b480df012c62440338386149a006c005001a02540f881c1006624c405c800d006627544dd89c9138635ac27a84a70946126c22089c7086201bc11f89a104460d2407d406f80660014498800d012a07c40e0809b138100ce006809503e207040028033127a02e400681b1006605bc0df89e1007a28040308d390aa22934045809503e207040b08a4b054e10c403789ab01a2004c28e86330b923412037c49b000a24f4006809503e207040158021094e04ca019c08b001a02540f881bd038635ac0df814b006601ba05cc021003602c6182808080df001403789468067003404a81f103820084019801b01820b84040406f800a25541ae893500c201ba019c14b011636240068d6b094e126c2b88135047e00cc50389af14f225cc06283b6806713d46b58349012a06fc0f881bd03860704045814b0172126c25184411a1605840d880b1036a) (q (ReplayFast.packedGroup 6 0x2cc408b8a56833f2f740f58b79029629140cdc12b16c1026e0b18d79197e066a03cc007157e012e5ec8b79045e2cc405c81411601001e2e0816703ca012c00381f500f2067c5bf829315da00d410281c3013606dc6da8074833f01e40fa819f03562dc45bf82930aed067e03c8b7f03ea0a4c2bb8b7103ea07946bc86070a6501e60fa800500f2053411281ab033e28e45d08bf3052e08140ec84ff082205720cfc29300f2052411281ab033e07d410281c30256059c0f281b70b0634940fe419f8462067a112c2d104660892168c23305a2067a169ccc717610b460fa81e51af214cc14b8606846701e40a481f503ca0a4c30385331af201cc01a8037046211845724231852607d42bb829516b101e60f2816700c201e41188232859f0c04174423383ea02341198d451ae606dc0e18275852e0812119cbf106ae2fd2118c29303ea023410281c3036e160c6778d731a4a35942a28231006a0eb403a836d02820a4c0ab8121169908c658b8357163108960fa81e5052e181c299860880f307d40f28297044a14cc30381ab00f1089614b81f51af201e20cfccc7174101e60f28167011a01842bb8205038606dc5d886131765001e02585c103ca059c0038b8505a201e40a78b53033e14cc2bf81bb04ca09c413a8b7f053a046c38b87290466126a0cfcaed006a026c03a40798096001c2e082d100f1026e5c582ff171901e65c2807916fe06ac5b88aed006a07940468061033e026c03a85330af22e2c1ab8b90833f0a74112409b96fe2bb401a8b2704620bac0f28167011a018411180cb01ea155c2ae843d0a2632f404d829f059e067c1a78637171101e6576803503ca059c03c8a4500e606ec5a9853319ba04b41308b7f053a046c38642d1970a0ddc16984a70a6635e416844a783ca059c66e857f025a09c40dd4377970a0b4c0f28a4516a607940468061198e2dc46bc85330af20ddc5c54299853213fa1bbc35306aa2e241c68b8e85a706ac168ccc716e108c60958b5282c3132c1fd847a822b0bfc03a853d0a860dda003c04b0b82001c0d5811502c22e9c5f28b0d053a05045a08225824235742d7824882c317040f2816704a206ec2c18cf9037216146bb8d250096001c0d5811502c2140c11881fd95ca00d403a8b6b05fe2da20b0c161025618520b0cae502822c8208ac16103ca059c12881bb0b0633e40dc8115198e2e84095c29d044904566638b58800f012c2e081e502ce001c0a58115161a00d40954115829607940b38115195a2d0401b812b80e614cc2bf812b0375001e2e0804b000e07940b381fd00f206ec1288b0d006a01cc2998cdd025a087c0a082db168101e60f2808d00c2160c6778d251a5a3594039807919d20d3c01d803505d60b442178b130c022c520fec5c10096001c0fe81e5022a07940b3808d00c232b45a080cd006e01cc2998cdd0af2141467482d317fe301c1c68363180907f60f28167011a018412881bb0b0633bc6638d251a5a35946bc807300f233a41a7803b05d60b442178ba90c022eaa003c1e502ce001c5b282510376160c6928d7900e62d6401a85d482c3331c5d3400783ca07f4003822317ca03442e28ba7043e05846638b0d02822d04090824882c30a2c2538b6502c20a7405a45d5998e2b92253c1e5000e088c14e8be4822b070c0ed85d5174d012e2e0804b022a2ab468e8b7e822b04542538aa3052a2b12309ccef06ae3592253c4a71589174e149860d05c1129e149814903ea07940b3808d00c2174c2538d648ba7186456a4115822a347429b86128ba305040ab811f166d08be0248616822b04541888b090232312400c822e822b07d468e8b6303ca059c0308149022a2c22253c20519de070c0db411580ca023404885270182070c1a78d308097170408a8b85155a093c576804b16a631440dac29d16fd012e111814f009614dc593404b83ca059c06580f50aae33bc0db81c5009504562e08115013302640f28167028206d456582e104a206ec2c1858519f235dc0dc8503154608c60898156836b06d45a08049046106d60f2816704a206ec2c1858519f235dc0dc81b518a20a742818b36836b14dc5904033836a00cc0db412380ca048c65d4115822a17040f28167011a01842538acb151e09440a580910376160c6778cf91aca06e41a78aa30b13019c06044a78b8207940b3808d00c201942538b0d04a2052c0dd858319de33e46b281b9069e2b9408c86530181129e0f28167011a018429381c3036e33bc023809100ca129c060834f1aca07f60a5814916c9045608a85c0826b33e40dc411583ca059c03081fd02ae057404681150ba21624565813515b116262038527008e070c61f813f036e0bac19683e50b120d142a1830306e20d5c1a98c12822b300c56a825118a2049411a81150fe107f60fe829d1612149c56245d1811a2c3458c813584a2052c1ab81348b832dd42e08afb0ba20504597829702ae04845e045d196ea2ee416e8ab90b822bec06180350ba22f2c0a581e70186017404585330ba615e2281c28b053a140c10f82db0229174e5ea835717a1170616e8ab9198e2e645e08bb902ca2dd414e8bd1018e17045e581f5052a08145ae81c3029203445ea81e90ba517066638b9902ca079c12881bb0b0634946638b990072174216ecb750b8214dc16e456f82ca06dc2b7818a8c73) (ReplayFast.packedGroup 6 0x1ba436e826f07be0b6c366426f836611bc10781790c3609cc09886f1052a1b620e6c66f013a09bc1f083e504e2083c0d9846f07a613a4279861b0ac6073430b42718cde027414e826f07ca0f8436985d50d2509be1e9826f07c61bcc0988701041e11bc1e6426f853a1b4404f8091012a18f457f409d8cfa19bc14e811d0139073604f81cc813b0f7427480970122021c04a80930d3a148c28f855b0c4a30cc374820f07ba06cc0bc8b7716be2bfc5ec827104de0274666835106b6103a34ec46f0dd11a6e28f862509b51a4e04b809101262bac5bf833517011a1e12f81608d0b12ec6a346838c4a135a33fc21b0cef15ac31784d48ce70f7c1ec86ce8cd7024400b8095004e064c0f04653884a19462a685968c8b0824071821a84430d74110464398da34ea320cc571a7518fe25984fe8c7b06cc374461782621b3a309c4d50c0f184c31243cd8366186a16dc09701220d2214ac09701260fdc1e6411d8c2e0b6c14a80b70d22047430b82db05120f4426585e10d0a1bdc10783d90262095c2d585590c0e12141df863b87d211fa303c6910c2e04742f08685041e02dc16d828907a2181c37b46178d22097c30b8691004a041408e825f0c421a1413980af0e15186e274861b04b118de0cd81e08c43091c2f0460d8a3a1534211411d8d220474306861984be02ba30bc61702c2057230bc6170d0e099c33b461784c209cc35c460d8cfa09cc3784609802e009c0c945d582621bd21e8c09701260e0420083d0861b13a428f411d823a0a5c16dc2db004a0c3404880930ba905e62748178823b0474348860d0cee0f4c2748c3509fa024404a86090cd607840bd828d0b72184e6488d3a8c1b1a4404b86130c1a02840ae46138976083c303c0f30c25047608e86070db118565a1814116211836348867f01e6178c357411d804a1a4405b8093023a0a043068677026205740b0868704ce0c345bd460d81e6178c356411d804a04140aa811c8ba731c4324411d85b61a4433e86dd0976083c09880f30c1a024c012811d061a041408380970122021c12f827304de09c42e9839b0ca21bc4265847b071a2aa45bf8aeb164a2df401b80c300ea0d64672452f8a5e18ba309c1310c1b095c63885a88c1311bc3414607812e024c301c381079d180601a80751ab20eb22f1c4bb041e098464445d38122024c2e945e1898a11e22eacb7b160e050459945d396762e0c0a08b0a8b8b07cc2e245d189c611bc23b8ca482f311bc0d986351a3609520bbc17702f212ba2e2c16d03490b3e15782ce8b830a7410245af87c609e22c2cb3905f62cd22c1c6430c4515de61584d68a07019c2814545866a0cbc56f430f85720c3c60745059a7e306a09ac13505a9140e0358396894f07d414044a58ab6148a234c0c706a2118210ac01b00320852230c05f19950f161fd828286ef02fc0d2801b187d0b2e1b282ca86db31b42dd42e384e6306c60f8c8481e3105421240eb81e2006407542cb85660ba2160c2c1003a0b2a170c3eb07aa1032127c46b049d0b76268823885a7123c10d42d189a204041c9429387d60f0213cc381079509de0ff80c084eb13a431a820b1a360962129c20b04b1093e047808d0465092669f84d4847b16a431384d48467105c234423183f20a22117c4cb08f507f604880c0837700640c641b987c60f3a0dac053027d06c62908a0f0562310a0cdc4b3032505be01d82f105ae04d61558074822f0ffc1c083c881bb036c09b40b5878a0372057c4cb0935029e0268c3c81430e041f083f3079101e606a81368097031401f833b0141001e003807917b2066c025816f157d01e6003810700f206d40ab4079800e01e408b80a7020e02e4083815703ca059c14e813517c9029e08380b9015e00140838be502ae18540b381e504a206ec2c28d7702960a2c13b821f016a041400c80a6825b06ac096419f83ba13fa08bc07903ca059c0038107022e14dc5568157052e2b2c09ac251047a140a091c3fb0825045e00380af158a001c0578b7f000e02bc129861481730a5c0ab40af853a183a03ccbc1000e0b7455c812b03622d72019c3e50689001e003803300f22afc0638bde80f300cc0038079160203145ef407984f200ce0038033018e2e2c00380330186031c58b80070066031c2e08079015e06ac16940af818e2fc414a829703ea2da430185e280f3001c01980790b81026614d84fe80f302bc0638167180609440dd858319f206e45b4812b17e100ce0038033155a093c57680c5171500ce00385c100f2026401985370ba62b12019c099006607f45624033810202bc056812302ce2d8c0688032813302641708d1d052e17445844099815a02bc04c8a9b158a0a5c06681f502ce0a5455186210409026614b804702ba04fc1f28c3d068901e62e08007015e026405c807916120c44562407982ce01e409a40b982ce04ac09a80b9161a045c572413582ce2b2c551811784a206e46a481ba80f32c2429381c3036e160c5f2813516c5001e2e0800700f2045c0cf8bd8844b07d413a419f844a0a4c0fa819f03562e742bb8b0102822de20cfc19f044b2cc40fec2930c19067e5bc819f052a2d820cfc03700e614cc67585e0822f001c5ec800716f2170403c819f03562e746638b0103fa045c14e81211aba129412484c7047d07f65ce8cc716020b8c5bc41178282))) (q (ReplayFast.packedGroup 6 0x25124a5cc41043608243f64947890a32124a2c4cb095d250612d88768d47016c351493d84d221ca32cc02d0cb108ce2358232927704041cb49379abe135249ac24d13b524ce25f82690a1524c615a8a0e9257133c1c74921899e1102341c4e5083212e430e86828c67099c63f8c730c65213e4278648922f138c41d46fb8a3e146c3128c6d0df6135a2c2c585152d1b16362862491b70e1425748a192420fac48d4893852207dc26b470185ca1c0243bc4b109fd05d612981751a75160e2c184d490e714b460d485596662cfc2838b3c909f189c63f48458a3631b463d483b8a3e353a35ec05b0d7920be06a80ee8ebf138c25b82488e53092c520447d86ba11f2171c4bf05c5193e063864e8e2f0e0416845bf83ea0302149c3d50525166e0f385be862b0d4418a44a984d216821d6c0c307590016002859a887710ec2544709808e30fa13dc3f3082505c613d853a826b060c23980f0801700ac00c8192800705c4001800b02691c1e256823a85b30a8416c470189960e04200838e8db7100413c405580aa03ba30ac615170d1aa61ec872e8d4303141ab80108d330f6464b431585460cbc18a4659803a039a254c49d092a128c25481730b9f07cc0d2419580a6029201fc2f9067600fc1a982a1032a1762183c04d060e020a1decc6102ad0ece20a84d70c4a181430e84ef0845016e03383b300b60ef417b82f516d90ef60338065154e0bcc552419f831a10b202dc6990e0e0ecc175805b05ee0bc417a87170e5230443848005003e067c58d813702822e4a02dc05b0cb20ecc02d82ef05e6019456782eb077a1bac01180150d410ef602d8699021601ac033839707f61954377815518fe357c35442238ae20a4202dc5cf0e0e0ecc34c82eb00ca2b6c176835315a21b6c394870904460ef43af80cb00ca016c67a8089011e2a4c56b833f0e010ef6032894d077a03140cf8a928ebf01940a4880b155d088e10f870700ca2b6c1d9829d017601a455e8223159a0a1c39482eb05da2b4438481228e531c1c37cc29d02b91b6e0348065157a07b456e45cf80ca0ecc2e78ad105da2b6a2e7c1070b9e0562358c49f095a08fa2e7c2eb0e0e01944a683bd0e120a6430744638196348a202c1511a450ece36d806b0ebe1b6c175806b08c60ecc175806b00460054161840505fe0bf46054405981a0bec60a43b3853a01ac03283b30176173c27f85c103b2101435886f888c7118c394480f84ce1c2a0cdc06b002a00840cd89e48db701ac0328ad300ca01ac00f86db101e3284555480f8db61b5c098868e8db701ac033839707e619660af86590db5202e00f81368e13008c00a87088abf11bc124454987da15242af419f81760a640cf82048aa718bc26d43758aa6150c1ba47f18ad608723f7c3e90a051c1e03587070ebf1d7c17b82f517ed1d7e5f782ff17d91ca653582fb14b11c5e2318a60813706ac04d470b8b0631fa384c3e505851c1e035806515862b241798ac68e03005409f45a380d6019c2d146d9992631ea231c023002a12cc16343b788c60eda34cc6990db11bee243821a880b01ac0348bcf080a2f3237ccbaf05fe2eb236cc6d900d6019454c8b4905fe2d2a145c1c30516097236cc6d905ee0bd45a746d980ca1b6237bc4d50922188a36cca9f05e62a72369c41708d61092368c4a9093a0e52367c3c719411b16648821c8d6306ac32f4699803e00540774681896e142232cc39b0dd518861338c948aab136c2378d3e889b061c69d42478aaa136a0afc27102be113412385e1048a197c0358069002a0084310865905ea2f3c22781ab03262eba32cc06900ca00540108abd089e064c55984490d0118862278069002a00840c986591736114c0c386c2889b05743108243089a1a62350c44f058d05be150816e8d27061c358440580d601a403282f305fe2ada123c06b00d201942f08247048a101432f869315762f3417b869d88a61af234bc06b00ce0e52349c69708921b8a32cc44908a61962340c1870d02066438346518ca20862202c06917ae0054010844f032611240328405176a06ac56d44058cce01ac60a8431182d02f605e806b00ce1a4c2024247848e057a34cc01f002a03b432a806900ce019434c8aa1021e2c7a34cc06900ca04340858a94889b1a6422686550db60e7435e46998cbe1b8c34bc1990cf5091e2f0824702b11a4e1c083948cfb09a42d0828d0ceb15c4326467181c61952336c181030e19c232cc67903321b1231bc4fb0c6d193e29c85cd05ea0b54004c00900e918f60a4814b1911186e643828e8bb30a8417782d4833b058c0f6819c8a77133424d447d862e11f429d85d8822f0f8c18f81168c2f14b426d45d581c61cca2b1c069034a009c06044a5899211fa1e6c41708450a2626883928443133413d847a83470e041e482cb0731065e268838e832309a414740f7976e2f042328bc8813b080c043c29d013a19b433a811d016e024400b8027034619641e6819703321a6407b84430d2e06440c18ab115e6030c5ab809316de025c5d0864f0cea02dc0438223173e0a240a4850104422e921e6c66d012e024400b8095004e2edc57c8bc1038a2e5c0c8842b068e2f0c5de832f0d19027604e82710dd90d6e12f82db8992126a14ac25f093509c614e85e084df1294206409d813a19f20e6c3e505b50276337809d039a) (q (ReplayFast.packedGroup 6 0x61c27c8217056e2b4439a844b0e560ae417e82f90e5a0d3407d894895a312e468a820b0e39085e387818715a21cd425c8217091e3452568c70f08961cac1cd873106fe1cec556871c959f12cc2ea4aa989f2104a155c2ab15150ece2398aa886ff13e40914013854a0dfc0094217882a12e426b83b30c4a085c3028426955f13e455780c095970d4c61d8a8a95930cfc164429f95160a7c15882d506a629da563c14f08c52b161808a329587031c5414abf89f22aba4dbc46b136d2af625d852c9577100c23f4ab9948e218255bc7d1031223e2559c39b11d52ac625985d6955f0fe420946978926125c34b42bb80860aea556c1870c0d292667d8a48955709841464aa983121942373c1870ca114be13984bb0dce14bc63f46e783321b9a467c4b708e6233a553c3eb0d012a961f08ca0954709cc10782549433040409346fd8982066437e450987d604e42f68a190a112a860c381810f492a7601c8074863732dc18d4a9b806a01d22e2c20f04ad03b6046808b15d1012602480ec887710ec2e2842c952b017c030822a8c3f08ac54a805f0c3d26861fa84128ca3268424186509343268426b4a9986a20dca54ac2270456053c6914a9387b2147a547cc75077d174e25f85d30b412a360a8846295170d6415382d48d9f036c36742bb85420bbc15d46ff8dfe16e233acc6f028912a6254867513092a261258be88e07098437746ff8b261bbe10582568dcf083c1134695899e1a54371850309960fa4377884f08ee1b9a360c10702b11a5626286ea8733132c0358067070210041cc46638cc61a54381805b08a61b0237ec20f04c2089a34ac05b0d82114437e8a890dfe12e426b86251922113434a4a8980b6112c360464f86a6193a233c46b08cd298e275863e879b11ac1e644c787c2298a23cc4c708f12a1e02f8cf495070bec01d807494ff130c23f4a7d82620efa53cc20b14eb038c33f4a7387fa11fa13ec27d0181283e5078984879f024c04b83ce8207040c11d4a71895a0b72536c20b04ce1652534c4d1072908e6255849d0471293e527881a906f20dc451441f977606ac560401b883e006a533c1e103fe07020e5c1b30395298e1f9827894b7082c52a486f89ce13a4437485188ea11bc4284a57890e321246dc4cf11b52956133825694a702dc10241f1846e128412641bd83e206f2082c0db020906ee01581ba948f291c42c401b803600bc4b741b788ca06da527c81307362002526c0bd0a05292e1b482e8947f08fc125483790f2098441b483b907628a2283cbe917f2141c5fd4a2d945a28fa23ec46508f929260c081ac948f0e6c42045d1830234ea2b7c2670ba1084601c81ab0add00c61088030945701a405d8a2a8063084c0184a458e560e7c4544a3f907a09cc3fe4a0b978a2e8c0d58ac8895f1ce450588f0870b13441c28213095d28ee1c1824a93d727ac483438382020b441cb838305d128de2688c989063040411a40639062222a001c063000528c641c82730fed28b613482670fe5181e3038c7e9457019c1428234909f213c340431d802a008c032806b05920c220d8cc4f03620c7462947138f720e843894a29915a0e8439b48cf8312233a233c41708cd28960fa82869443138c50fc4e51209267e0c4899e940b281431a49e18cea142a1ebc4e507ae2782328c651084926be20b846b135d160e25b85828def12ec37b4a1d88e611ac3e7474f83121d3a50cc4850b1d285e2548c8111ad264e0c3899288f3091423c49b789ca26da50ac1891319284627384e51221283e1b6821a8f8308742b0cc910ac10ad615a87c094170e744574a0784be31da290c3670a4128162f683be9253138c2728928864b0d9c1924a01940211d423687ce9403231423787bc8943040425049f9803600bc16149d589ca27524fbc4e709ca23924f9c4bb0972205a4f5c8f3073622c24f3c2090976089a418c883073621ea234c4b7097612e4418408f811e11a24f0c6350bda3092169c2d3077d27760c0821893ab138c273891c93a7060446b490d8a3e16e414848d585620ca2467c9a118fd1946243865087ab233c1eb83d511a9233e48683db119d04461ee83d9121901c6038811088170dbc20549cd87ba226236cc4bb0db1234e1ee83df11a5272647587c9026a1df24e3c8e907ae23224e2c46d08d623020cfc3290406067a4d5c1891355270e1ec83dd11bd14b629684d6937b12e46a3457788d615dc1e649bb8f8632e44d849b988e6147a3a1c189030e1d0a4dbcc59079916ee2b58c188b0316042dd49b580b20b1a4d8c477097a142237bc2090ded26be0c18c2c935b0f9420949ab83021dfa3a7c1870e9d03c62cb854d01e126a610484c1092126961ee88ec934318946488219091a30b24cfc1870e8d20ee271846f1075266e1c08196932f133c172838e932708244c6c98d0b2e08624c6c4170a9a10924bfc7df064925ee2728d4692ef082463449738312235e10482188fe31fc427942b588d60ad20cfc02f003a067a3efc0bf04091f0e20c847708cd1f063e0847308e21f0a3e0c7df08ea235a15ac46f08da1f020cfc2b50562067a4b7c42d08a20b0a45fc3dd07be22fa463c3df118d25a61ef887c92cb0f7c46249638972135a4afc1870f05256e159836506492566235851e92ab35ec4084951830e253e272841708d63164212494589d6) (ReplayFast.packedGroup 6 0x26012803b039e00bc00c80e9040603ec07e8107018e12cc02c819302da25844be83570bd60dcc4b685df0862343469280090b6103f6259832d01fa016416440fd865a041c063896b065e2a0c4b8853319b225f44ad83570c7225b2074c019004a00ec0e7802f0966182400584f9092e07fc10181c301d20d3407e83350676014c52e40fd818e12c430083ad020e151c1268d5301f903a606384b309620164164832d0c020eb40838547049a03a407ec2e70a8604241b989a7069e162200cc0250076073c017800b0966080c0e180fd003226d402c82eb05920cb44ba80c98186180200cc019019102b6300832d0159006601d81cf004a13e425984b105d6115421780f912ea288c1a68a8505e207a400c8a6a819300944ba8203001600ec07e81c30186032430040fd8962041c1268d5305ce043c52040c9804a03244ba40fb896209344b340c9865a009401d81cf005e002c056c0ad14ee0cdc52f40ad89f2125c029c325065204dc1e5403b93da00944ae80350076030c10180ad020e01d429e85430386180419d89e300a627941a98d56815b12c449a4053860200ec012895d018612cc0e182c1065a27d41d6835713a100ee01284fb03c213e425982eb13da0bec17a89e313ca066c160834906ca210a012c1db01fa009401d82eb05f62ac44f1403b804a03f407d81db03a600ec051805313c627644fa895b06ae27a415180ac8077009403584f9096607fc09f85eb068a0d940fe402581fa076c4f282f506a603ec0e989d913ea009401d89e908ca0a9c0da832d02ce0dca01dc05309660322012c1db03a627644fa81e901fa279417a835301f6023404881ff0406278c01d82a1015a27a4012806913ae10c4307816e804b00940dbc367018102b619780ad08ca059e2ee88d1062d0096249847f13e2009466789de804b017425881530af214cc01240fd83b627b207dc1db018e27b207cc2eb09f2070c0e78aaf14be0d3450d8a6505ea07a452c8aa9087e256c29f8a0314ba15fc0b381b681eb015c07740c985622b22059c04f01dd02b61978a988033256c00c8a76804b01d4083893480330a8c19b847c801712c410180191aba006407c82030966002c4ed8039003e009413b834f01d6041c0ae8a41005b101c08a8a3c8033080c2588019049a03ec5204019820e03ec07c806d0966002c064820313de00e4394821f01fa049c4d9809b01ea10f429c801900ea031c540401981f200b400c84b305d60b1c53082fb1501026e10f80b3015a053c04d8a51045a2832394c4b10e5103ee00f80250926125c101800305ce03fc07d827685cf12c4126898e822b031c08a423b8006263a07cc01904062afc07c80b101fe1cb207cc9490406006455f8ac501fa00b401584b3092612640ff80f904760b1a07ccacf040607fc49f8019157e2b1407e802b092612644a9835701f208ee22581a504760b5e090894d000624b207cc019157e2b1407e892f043e041c06484b30962115421782e712860a8416b85cd087a03e2173c0fd003e00942498499087e08fc17385be959f006401684b305d60b1c49f82f912992b16258824b12712afe66d863693a327441b949b5896613ec0f0802f136918de258824d127100be017801d0c6d2ac60298ab0955f13e425982c100b20d2415882c695530d344b58a5912b60eb419a8a5c950f003c16a472b85de1caa521c81d10c6098444647698e861da236ec04d187d0f5e23683d68d9b0f7c1ee86cd039a1b720f3c1e7150d28fe1ee8c34941f082c5074a3587ba13a448649e19a1a2a2a362c1870d8a31fa4c9c4e508da0f7c28f48a988d6264a1c3c3dd10b106e60168387026e06e2447c3dd110513c627886e690cb0f641ee88648bf70f741ec888e86d310042fd420d84ce27844c240e1841a038410d42d987ba147a14fc2670dfe261207dc39306d20e52001c0fb01be124c24b829f05b2000c09383050729000e00186f88e1711c432842d9853e000c07d8493092e1a5c1ca839306d21be416c44958926126425885bf053a268c51f437f819603e216cc0df024e04cc61f89db002e09dc10b429f81f6046c08c837f01f6046c08c8939006e041c51e80c700ea14cc29c8cd90a560a7c15b83a30812290c16c8441871a0c2216cc4b3096211541c6842f05b228d214fc0fb0236046449c8107006e28f406380750a7a150c2998cd9000628cc14f838d158a290c20488a8853f28f42498497146a0e3c1a9829f15160dcc51c832d06490dfe49c82ff1479000e07d8107080e055434b837f0236046449c80370202000c17e83a30a5614e403a80c714790dfe249849707260fa41fd80fb02aa12cc258844106fe23e447d860710b50dfe07d81550d2e124c24b839307f60e541b483e908821254328846b120a0dfc556869104ee287224ac0fb02aa124c24b839307f60fa422084b107e6239c1ec894f1205110625984b1088223e40c38784888312cc1bf8187110a23ec385826710b50dfe3b287870e16099c3ac411d8976324c46b4003823a0dfc519844105d62b145578aa9146a078c1f98a3d06a632d40638003137e052c1418a2e888312cc24a8493096211541608abf135a0e344d18440891b123410c49ab830e16b210bc9ab0966085c3a349ab896626aa396c493092e0e5210bc1870f9503ee07180fb09621ce207dcacf0e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x26143904339841631f444783dd141e23ca08bc25b0366112408b41b98416061c19b411789fa09ec2298117037213141c082e9071e0e541f480dd0c060c2c1e4888d111e288431a81390672079c44389bb089e226a1e4c30b0792102c42f89bb10b9102e18584a904ce102c4dd84bd11de0f74298440b902e0f3e23c815a8793288443188f304160f7463e8c3501c61cec23c8a4286731dac3b889b10ed902f61e780bd04ed06ce0d983f3056613f405e8338872723ac23588ee86c71ccc235873685db134c22a4289910e11dc44441b383660e0427e827901ba0a22159c4fd04210a0e1b182ec8367096c0d9840b050620e427e821104f6113c228886310c2291c49e4283881606cc12d84fd04220a0c159839304e609ec22784510496018c5f4439389fa084444642b3881606cc12d84fd04220a0c13082b307d20fcc2548451089e27ac54442b3870209e41e4812901ba16b41c98c4d072e05ec159836518be0c04216440b8fd213f4108881d04b61fdc133820b070213f414f828f025216e42db83cb0b2604e41f4881904aa116428743ad88a2293a0d9c1b306432054235881884770fcc4d641b388160c840d9842308d60eb427e82790476216a211c38109fa217c11d83ad0795102e12d8885080311ac444423b81ba04a427e81b9070209cc2d2856d0c9a16841f483c904760e5c18081dd06990c8627e8211064211ac47d432189fa2414108c3810802084436d41b383660c841b488c88643096c0d9887d0366200c19083ad87d219f219cc381079e0ffc13b423b870208ec13c41b38672113c19c81b308160eb422883f31571102e0d9833908da240c12d83ad07d20fcc200845100c6203c4f543ad870213f413c83c901ba0e5c1c982b306ca114462f41b3875a0ce4236840b0886096c26d86250c4618b43178c910b3a156c2b8885f06d206ca205c46d120506ce62081b3130a1e1c48086fd01c6207439d871707d20fcc64d88f283671d9443d8887111a038c29787210fee1c5c1f483f30366220a1d6c45106710e461338582867311c423688f6817b1a5405e4321870213f413c83c901ba256c1cb4211899607ae06e8392800f11d4238846d000e0ce41998b03161e2a4457e8af503d60842150c4bd054106e619081b8839711bc0e5414787ba051a056c35301590e2e0618a9a8217042c546437789962aea076c08901d90cde235898c85e311bc50a42ed8a92118a173c49f0e0d0b7609a858105210b5e1ec813114090b060fb8984854704c448f42a1883211dc21a423b81ba0e420ddc1bb00a908de643822683cf061c0f3422d88021c5a0f3c51d09e615342b5848d0849073e2b88984836f222c23c872083670f6c205419d897234520cdc0e30e69064e28d84890845062e027813e82e7214c46e829f10fd05be0b9878902e612e44858193031605cc0b786f30cc612d423987d5157609da0c9c1730972242c373818b888624220b9c5cb02df12dc25c8919123a110c25b8915096e1e442358487030e26320b6c097036d059e1048a7482c706cc551415387ba23c2096c4ab093a08da084c695149903f61aa81530af103ee19f88d481f3024c40580c0809301240d2402588120092074c35703de343a056c2ed0c71026e1a985df1a1a1762036c305087e0ddc174405386061b72025c4af148a0e841cd873080930e241c58172807728b441b4039983620b2017ca3104ce09a43f4402d87020e4a012c3550229006601882dc801715145a3400980122d3419b8ae280130cec1978ae08007080c00180090c6e0b5c0018939001312c41018009024a0932004ca410476002c08f80488007080c25880250496087c12681070032074c04880090016124c24c81ff0386048408d802d005e00e411f89a3069e000c4d9809b14a22a0406580c7144e02340f34039880e124c1168ccf0072197c53985be807300e40d58a0d1412284c1ab8114805f13e44c58981005e260c65089a10d2e1252017c165043e13842ab855d19de32f42cd8991045a04b44c4402d8df200961018157020e00640488009007207fc10180250b1229041a7802d02b900960058019016601b40934019840600644b3802512ae000c4bc40258962357200cc025018e00640048039005e01d429a85410016070c300804b065a0cd401d8203001612c40568d5d005e00640e18025018e180419a832d001200e403a85350a82012c00584f9092e26540298998815b050405640538562014a056c1370006273a01dc4b3146628e415882c900ae263c0a08137137d00be101860e804b12c41018025020e093451e40258032002c0e1802501de007402b8975018602b2012c99d001625d40a081371395006600484b30962070c1758455085e00644ba8a85004a282421f8a6b05ee2a02012c0c305d600e425981ab02c606742b98cdd0a82149429983ad031635e419680e30572041c16080eb1329006625884b305d611540048203018e0bfc17a8019004a00bc083824d148100be25884b308aa35e4506843f14dd009617f82fb05d612cc0e185350a820eb419682c114c1006621780fb12fa25b4083843f12c206ac6bc8cbf0339002625984b1004a00ec00c800905d60bec07c84548013006406380250076073c01784b30c1207fc10180e901f6041c07e800912d62a0c29e854306e60d3c1a9819b0181) (q (ReplayFast.packedGroup 6 0x96c00c83c502c21e1c1308449089e01ec2cf86fd1232249409889aa80f7098402cc5930b8a04c447440198062006413c83fb089e114c438884b0ec6061c46b85970afa153c02c844910e901662608199082a10dc17b81ae806313f401883e9082500c6034867d000e01a401882670fd100c60038069005a00c43f4820b102204a40988a550b5615b42ac864d128e0efa018c0070fd2283c034400780f600b427e8413000e016400384fd0246104c12d86f107f200c413b400780f601a427e841307d2001c224802d04b626142dc85b70b2604e431080cd0671001e003810105a5012619e80c8800f096c0ab800704f20fa41fd847900f601a401680cd0262203c474400789a2001c1cb839507f60fe42568cd1047e07cc2b1400784b6055c0248279011e01ac23c802d02760fec1f4807b00d2096c0e881dd03b233440ff8277106205b400b86f10d9a07346248267016e0f240038172809307fc27b84fb009209e2047c4fd193901660478058819b04c447340b7851e07dc63f405987d20fec02c88e8811f09e41fd838e80f71a4413c83fb04b601ec018815680f709e41fc827680e7005400f8065084901b652586d080d313f4209802d04b60fa4034888110721c8409880e3028901a61fd825b111a096c016888107b201b40348479005a0fec4ea83e904b601cc247888b026201ec1e0808f0a3e09d4323868108ca2222047c25b00d211e4445806d07d2022c12c856d0c9a1a0422b88888117117c444407b84b601a423c888b07f601b401689d507d217d42ac856d0c96148c129868108b22222039c06d00d211e401683fb13aa0fa412d888b096e082c09882d7077e17c42fa858d0ada094c22e888880db096c41c4069820e00b41fd83e90032096c446806d00e620e420387f709a609cc44086ab0d4e1d941d283d9026217a403485ad06fa0dec0c2817d0a2501ce12d824a80db0fec44683c5027620e4440813114622dea034ca8f0b89017e269824a80b304c40a2401984b600b416984fd0826048c1fc805908f200c400c81ff027607f4060816d0d161abc35b86b9189e19cc098875f0d4a2e4c1998b8c80630404268806900d602ec1ca8285095a128200cc2d309fa104c09183f900b2096c016813b006201cc08083e9020e006409281ff050a03043788267011e2d0a00cc2d309fa104c09183f900b2096c039810109a2049c02f8019072a29c40fd82e68033006400e82df187d0066080801900f6292c0d08cd10469017e08084d1050a03045388831005201b41ca403185a6016427e841307f2048c039805e803302dc018801880e7096c0908a2b19a2048408084fb09ee08e4418838501de005c53d405f85a60164080802d09fa048c09d81070386017c4318cd100e62db45c98c090be605041358557163633bc0eb81df17c603345da4073838607440ee81d901da01cc1ab808b01a2050457340d18be605042ab8615160a2bdc677826b019b05946a0408b970e2d54577826d04d6032c062846080e72c740a08b9480bf04040838b2916462d3c04581490be633e466881011646017c5a18073153e049459d4073818e03a45a8405985a613f420983f907d2048c016813b020e096c27d84f7078a0b8c2f081210236049402c807310c619f43f4407387d201cc047881d04c22e1c6048b67159a17cc0638037087a14e43278075158630041758bfd07120b3c157844508720854163408f84ce26145c38c0916ce2b342dc85b7011603341ff80c70b2604e42878c8506ae121c23081e904a901ce5948b4304ce0984098882880b304ec41c888d0fee09cc5c38c0916862b3401b80c704e612fc10785d3190a03440a485f30c8e192421e85930b0e14e43278255044e01cc5618c0103ca06ac5fe8c63011e2e9c02c842b0bd50b8e1e284fd08260fa4091813b05c60e4441e842f107d0e461c887f50fe612dc49b43918cfa21e4521887285c70b8c1c8826110e62e1c25482a287230b8c1c888290262290c5c343918722099c4138131170d0b8e17187ff0ffa10be518858285c72234171888a884b03bc09343c5878a17f2205cc6701e900662688cdf00310ffe0a5814916cd0f2e071872e85a713f427d84f707790ace071872080230cd41a88010828b0f640a285690aca31b42f682d284f70fa4117427989fa104a0d9c6751881050e0718738805b13f413d802c8253050c14f411784c22af2016c02d09a212d412d81b3022e0acc1e584e309fa0f7431a8d1b07fe00bc29883e904f204a4377883887ff138c0178a3e822f216401684d104b6045c0d982b3099e0f2c47888ed102614bc3be43cb91e6287c44683dd148630d21c7c0e30e7502f62748261186900b627e8381005a0f2c15983ff017900b60d98129005a0fa41c7840b122e096c1ee8883070e18842d38a5a88170acc205842387ba23ca205c2b310c6096c159888d09d206cc486438f822e0acc483802d07d204a408b825b03660e3a1e4c26709c618d42988d1b090e29521c7c4e302a6147c31a86471a36218419cc88b04ce295c52a402d81ba00b208bc1eb0566045a0f5c4c50702131c1f981ea822f096c0d981170672218c1c381b309c613cc2b8825b107206441e787e8867313a419c8479117e19042798571089e0e3c3b2818711090e3e4c28a43051d0ce627488bf067213cc2b880e30e76) (ReplayFast.packedGroup 6 0x279a092c3d9114d0486104819c82130f746a3406b87fa01aa074c403018100561bb801501d103c600a827c81db005413b40e7802a07f2072c01518d5030600a80c081770f841084073908222ac1058773030e0cdc456406b802a073413b4067838207e424d405f935a06c4052808f003a314a02dc3e50245008e1fb847e804313a42728846802b005402d869c802b005432f401f8976059a00ac6bd002a04241cc86eb0042008c02f82410cf6320c36b801f07a61a3c312850d0fde1a540358067072a0de453e405f8caa005408386630d1e1bac1cf8671048d008600a86c101e1007e00a80230b46056434b829900e500560118203002a0f940944015802a017c00f80e70042063401185a308a219b4338898705322caa032c0e31069017e0aa802382ae02ec02f81210046091403286690cca199c4b184b9082a188c32b84e9041612441bc812480cb02ec36f806500be1b8a032c0230d7a0484122806b00ca03b407282b7061103b6305854d0ad618ac22689630d3d02ee22886bc80df11b46a3405f88961af2011c0bb040a016c037867900be1b1c02d865d02421374076805b00d6019c0118015000e1b44281839507d2057c1fd8c290d92285c0bd818712de1b0a094c451063901be037812080bf017c090412580d6019c53441218c1e03c632a807380ce01ca076c6a308961acc07686b508a2196c349819d04161a22077c3d9061903b622986a281d309f40574033806608a206cc0d900a9039620a8187084d033660d8c1f126501b60368c4c819331742f9408f8692022e0ca834480d301a446c84750fc101a623984710f8900b60c380f1089900461f48c30800f0334008802d000e239c4308131011601a414f881b04be14ec4834007800e096c064808f0e3a1d6423c87e9089e216c454885e81a308dc147408f84b6001c06680d1011e032451a80e508f2113c1b140e58262022c22783208193041c0ad408f81a2023c066802d10ae238c22988a70ef601c4397847901922042068c02d000e023c4e180cd11be216409888ed0366038c398847910261c0c2d4877d0b0e1bf2066c02d04b6220400880cd04b6222a066c25b09ce001c01685fb0eca113c442840103cd0326130861b0df9023e12d80110892023c41e802d112e04c400388990222033445180c904b620f427482750a4618d42ac85090526119444f40cd84b60044224808f107a00b444b8131041613a40038111019218d468d835b04ad032644f846b08862272047c011005a112443080cd053e01a41ad890681170984646870280e3038c620856100b30e7403840118116016410584e90022001c0168c410b2217b468d808f0e3620d424284b502de0f640988c7d04ae094c1df83c304be0fa422f847b1245023e620856b0c5e3072045c01100b231042cc8551000e00b44e18699114e082c2748c7d01161144470408b988216642a8846b0d32239200cc47b0ab60fa464d4011811e001c016825b002217ec02c820b09d20064269888311021fdc09884d10192018c22388870972135c31285930a1a2a4c377825904be022c06883c0819301640088007005a096c2fd888311020324072848500321fdc268823d02621bbc12f80d10782143464740e5890a096c098820b09d20ed4444823d04b2117c13740c984b6004400c87f709a2016401688810262001c441808f0bf6082c27480e50bfe03a42d485ab0ada156427983c31112116c2c68443019103a609886ef04be034420640e58b26143437783bf04be03461f483eb08f62232064c4b9110d023e12d8011110a1004373876480230164003802d138600440648a35003200441908011011e1dfc2358782811f00b4003805913860044064808f11c211ac472408f89a200b4003813100d20a7c12f808f030e14ec47d408f9a7615ac317808f090a135a047cd3b0b22346c2f6813102ea270c2c783c307d2117c23d808e819313a4475877d0726079a008c4510021023e48288e50262296a008c01100f7357c26d401180b2001c016801111be04c403d85ad0dde16a4313877d030e135c47584b9088623b203dc00700b200642698a4f04be099c29d89ea802300642698007149e134401689c300b2070c1cd88a70d760394098829f13d601a412f826304ca11ec1f482910b7216f42b3850d0ab6051c1e0840f018a0042034c6ff051d016612d883900b200643f4802d10ae139c003885910ca1a6c0348c1d0c5a185c2ad825f05c214ec4314069908211440344059800e291c3ac80590dce114442d405980b201a642d846b10bd01660038451148d006625d84d70032096c41c862f0ae20a3c0c8825f015e218a00cc007005a096c08b85fb09d212ec269801900c6135c31288890a3e11ac22888848033001c016825b022e12ec26a862d0ab618942c980190262220200cc5fb0b8a169412f8883111a09ec2064007805a101c0348019000e01ec130808f0192034406485cb04c201643128c8281a318a42c985c5041e12ec31e813101c6083433e82830bc503262e58907019a0a7a047c00700d201ec130820f0b960064016808f0436164468d85c5141e0a8a05bc56b0c5e320a047c6d9000d01ee03485cb0032001c4318861006309a455e4007800e01a401687e90b9620744088131053d006600384c5006200642e3881c803300c40038069005a))) (q (ReplayFast.packedGroup 6 0x135c0ed8d46801b08940bf800d00160572006c00b00de094c006809f0fbe0b3a04fc93b0822097431f400b88a201bc0b88203001501b60cf807c801705a403784d3140201b4005804a80db05a403784d302aa0404036809e824b0594092409f885a029c04f400b82ca089c48b800b028905a6221820300de05a414e801b040210b40d28297025905fe03781a9085905a60b48159053a27e40378201034a0a5c418416982aa319c09b829d052e0a6c4fc81bd015601bc10f84b3040205d436e81a513ee23540d383b7186e08845ed8be902fe07145058169170505fe0bf84b7031905fe51081931a8e08f453c817e8353040403641a7896e091a04fc04b0816090450c406f888627cc04f81df10062064272806e813f004c101844313e6027c0d5826b0361027e500809f03521e0a04fc4510886006c0d3826d1402245c04f89f309a6172c1068236813f02ac3c388c90fa6027c480426d8026080c136427383322402136c44313e609b41ef84d50c4a2804313827284db1dd413687bc84e7146c186826f89ca217a04fc1990302027c578426d897619dc4e9420d89ae189464889d313ba08342458d4684d7324c4e941ed83da1a82132c7530f1a1e443a481630eb5091e5008246844f089c458417f82fe1c52131c47108e61e7a11fc47108e61d1211ec23d10a208fa12cc74b08ea1de212bc41f173d05de14a817881530144054406789d605dc033425593e6351a129c2b112fd093e1ec877a84930f743ee4247849213540edc96503b61892122c6851029083e4558ab311f107ee1ec88e6805f00bc521417589da05d2005c12503f50026004800b168907ee48b822683cf079c55a410d978a04345ad41e7977e0bd45e141c5972e2be40e28bb6824b1aa41d0812483b7264c10741b187be1ef20c9c3df07b21efa011c4cd004505f61ec88e082bf06c44d640af897212dc48040a1899a11ea03dc721073e220a009c01300f6206200fc3f301420e0400f407b80f6004c05781db03bd02be03d8013015e017c122815e815f004c03d80af0966134c12580070b9605f423688030476309c4088cb7138204c43f440af802601ec057819303b708ec0ed41938026077c057417d922e20720afc9170b96207203dc07b002607f2094c3d9103d038669d87ea80f702bc00984d3075a004c03d87f6815f004c272881508d601960f387508083135c31286270c0a064a018c4e90d09004e0188013111100c625d84d70c5e15c4018828f0322290a018c6191579004e00984bb1125004e00980410062114402f84d300c6223c27285550f6500c602080130062017e1f2823b00bd010600984d3000e01042598065047626b461381b108a2092c384807680cb010425d80e1015e223426b8623027222044418065154d02be22180af04be12ec443876509ae0664094862281c30104003801307c6298c25d84d70c4604e444680651462142a032c88d08860a22020c007002619ac01889ad07f203b2018c88f09ca12ec6a3846b1109004e02080130976135c3128065132600c4464404192d2139425d8d4708da21f200fc95b1255004e27284bb003e041c26b86250c56188c648854f117e004c342846d0081004e070801311d5038627289c50d0a004c0af4041823a31ec02084430412167427286cb0eea230c0fd80e102fa10644d484370552187a11fc46d0f5108ce3e989d30f0d0856063807483f7230c0cc8774808b139411f401f803e206400f80450e6d01960b0825f1579007e00f80650e31048e15b89b6803f019400f83a10fee0854400812308d6114440a412389ca08cc1e981db02460fcc1c0881d132e07ec40b4233922e30d4343881c83f731fc31181390c4a184423b87c3136216cc18583ab014225520f4c3e9135906a625d897a82ff11bc236871080cb011439084bb09ae18bc2b88aab0e39004e25d84d70c4a324463d811d0082188c2ce8209152a1844272846b082e093c2bb817f0d0a187407083d90025011625d820900c9007e022801f00f61fea00fc045003e1c9c08b871e83373244066c18711ad0116022871900f6011407182470fcd0116022815b035212ec26a8625192231ec221819b019a19142e5873a835312ec26a862519220acc63d40cf835207ec0574045897613543128c91008a175463d4045819e12ec26a86250c0a1b4c1e6861108d6188c2ce85931922139412489730089033e25d84d50c4a324430281e9019e1b4a0f4c6450e49033e0c38c7b01c61c32022c045049e105c27284bb041231ec0bf86f7152a0a9406785170a2a35cc28c83af0762119c119870303d23502122c46f08da1e7a11fc46f05b108f642887b080db106c036423989d2190211bc7d10f720e6c3e4423593ee1a6a113c3a10e75086e1ee88ee83b70f6440840cd88ee0332054c1db01510856409839f0e31083e1ec88bc832b138c0ca420d87ba0f7c40341fd87ba204a0fcc3df07ba1dda0fbc1f70f4a11ac3d341f788de11cc41541e5943a1f2c23788f683bf0f7c40141d787ba23aa0e8c3dd0ef903fe07f806c83670e8439941af84fe14ea0b2c0a112b605920d5c3df0ee90656272879a831b12e43f2418587b20f7c466406d883a01b20bac3e109fd05ce1ef88c082db17443c5416782620f5a0b2c3f31335057e1ed88c0828f138c2728926828b0f7c45241298b3a) (q (ReplayFast.packedGroup 6 0x2f0c02d8b5b005600fc2f98049087a2efc29c8ac3060a2ad202dc11302b1012e29b802b056e012c5ad8bc3007e2ad4561853319d615d40b18084809702042204049819202b2018c32d0676062c57c402b80562ef45e2807f156a0bf403980df0bc22f144fe80bf006208dc0dd8cad172e072457c403180562ef45e2807f156a0bf42f0804b007e070c101806300b610b401880b300922be202dcbc50bc2012c06f89fb02f608742c8859d00aa036406b805b00622514527897713d502fe025803d18fa21141038a37149d00ae01580f4817320bc5b94095871602cc57c402b80562efc01f80d301aa2d6c5b985f3087a024c01f864f178500ae02b89fb13fe175c15782c3065a02545b980f50056035c0698b5b0172106c46d40b9855e00fc16582e914962f0405f834f178e17cc1dc855711a20c640e080f6812b015c417409380fe2ad2042c5f316e500fe01f8bc2809f0ef4293403f807e041c26f803f010a2cb40278c45012502160878ab4807f00fc0428093821a2ad201fc03f177a041c183408595f2041c04285f9165a04140cf408595f20214596805b026e067a042c03f177a017602b8c44807f041c01f82eb05f6021455a403f95f20cec15b8107007e017405c809280bb041c05c8bbb034a2ad402e833b018a055c1b985db0d820694062808901ca2f240f7857901fa053c0a58bc716b62dcc1fa8cb481272eec0498095012e2dcc5db834704a21a3201fc03f15f105360a685c2807f041c0428305178a00fc5df41a586ae2f220cfc14116e5043e0878bc482c704f41d483c7062a2f020a9c3511781053666c80ac826b130c140849a81ff160409a40fb8396190c2c540a7835e030201ec3d3138613b405380fb03ae01040a98877007a074405380fb03ae01040a981fd019a165c2a681350892269207dc19f07a605340a98387138613b44a080ff01f6108c05381fd0436058c2d48c6d13a607420a6c19f07a6270c276863f04b603fc1c380fb029a108a0cfc0a7089e004c0a940fb87a608444e140a79386067c0eb84ed07a6029c43b80fb02a5067e4e184ed07a6029c31f40fb89e20742053c03d033e029c4d281d101f60b740eb40fb814e26940cf82230c5e258c07d419f814e223c12d838703a2082c07f89a513ba165c2b5854d0c5e04d44b181d701f7113c0a940a7814e223c12d80fb02e2108a07dc38701fe03ec0eb844502a60536303818103a103ee1c3820b01fe0bc410d40a7851600f600380fe800b13d407d8005085607541a6400581f63584251832d038610b415f80a706360cac198806103a60c9c1db803d000a0eec1f8814d03d903ee25184f709da067c0f0842d01f601f20cfc4f50856331c1a64193889e01ca0c6c0eb0a0e0e3c59d417f89e616ec6a34179833229244e941738302072c15685d082d3114409980a70859059e45b88bb08ee22e20b2c7430ed206043db41618966309a0a2c351065e16d2098cceb19b20d7c543840482531dbc3ce87610f2e1d342b7879881331c241a3405b89a2016a036c4b3013213b4036410389c6139c48a40ef87ba1e4a02dc213020500360c7800c8083004c101812908d6139402083b30f4212ec08487c88083010402d80ef07661f4a094c81912be0472077c20301de31fc31284e3119e287428f80ff87ba1f22077c041011e31fc3128593084203fc09480ef026216940fb41298a022ab413240ff98fe18942c984b70a02138c07f83d91372245c23587b081ff1eb443589af04c9023e0e683e5011e0c7c07240a187ba04a204fc4e309ce1e42020c041002205ec328846b023a2032020c01102f61c2a011c25f01410046008800b00822302008c023001a004c020800b02e6134c0b080ff11ee245c2ea84e511f61a6c6a3820f090a12e447a822d05ca2384008893a804700340098041001605cc0b081651422027c0a2802311ed0586020800b02fd051648b88fa824b001c12e4041808204943738774824b11ac462404187be11c43738125008202dc0a287591a8e26f424287830f021c040b3877a804712142668407004605bc31d8c30824b0f7c23886e708e2245c3c340418082120c240860c81ff1bec240848b106902de21081608063106c07f400d840605a40b8818d02f2002c05b800d03f200c205bc0b70dcd00c61d9874100621cfa05bc125016e098a0bcc16902e2002c0c688d302f200343ae80310ea905e600588d302f212ec40487a515421fb423a823882f3002c15a88d31a8e08340bc418d8b9605a20bcc4e90f5d05a60c681790f0e05a4464418d82f2002c47d417982f2064c0c689170dce07e20c6c19308e206320c9c1790016234c48b817f938a23da0bcc17902fe06364268aad0ee905fe0bc84710dce06ac48b417982aa002c2ea871b10b505a623886e682c30ae40394121830e0482092c0cd04c5003611f82588017110c0068007024a002c1bb8a6307ce0f4407641258b96002e006801b024a134c005824d00de001c5338161036a10b20b0c5cf1a8604b2092c45100de003400d8007035202be21681b514cd0036057800d09a60494228804a824b22fc5008168815f12cc005817f001a01bc228818d14021c4c514812509ca02bc04f8161090e12e412f817910b9063650084db03b608d20bfc25d02e905a634d814589d209ba006c451001902be4ea80af013f) (ReplayFast.packedGroup 6 0x6c208801d006a11fc11784cd094d00d6668844f003a006c00484430856104401a824d049604ac21d86b105a100d600e8443001210ac21d84510266113c0ab803519a2011c418803a806b334400e8013001210ac221843b1062055a00ec01b0822002422881330856113c0aa8203052e0a74075822f031a007445781430b0900761e9822710761c4a00dc06d0012101c2158451026606fc221843b0152006c31f81d904b9006e276807d19a636741b583bb06260d8419383310a420cec1f7812f011a031403083748013113c00481550886172c01a8451082626b427e83d3003a006c01b81ff007e010c0808287023600ec023cbeb17ce2b045f482ff02cd010e62680ae806f114401b803f82d204646264037840a07cc3ef8225088628ec0948257070600ba01ac3f9006a0734076805e806b00241f9841102aa148403e81250c7d00266b1815708a20024183829b096601dc27f8161003a102c0a188af16762ce417f8a9680130a5c14d84b302ea080c221842d0876128c24e841d025a058461b847b065202ac03780eb0286002442a88dc806710ac1a68051014900c6550873f03121d52015c74f0f2a06043f140198c2e136c12f80190c590096015802511d500ae3be8187007a253c4774025889e23c40158813004a1f2442c81170406220a015c8590056220c47788f1007a00c447989170c66116401940318056220c47880310726110c29d88ed04be12e4296403191de1394478803d1a8e12e44768443006100ce13385b2806323ac373877c8057009410187c8804b21640e180250efa082c4ee85970a9a112422789c911d9009647883b311d6110c47684b909ae189464885d10ef900761f28010801f1e1c139881c80032f0c00e8bc117920d740158ab5178a0bfc0008bc70812003a000c02b00620094000838d024e0562018c40700562ad45e1801d17822f241ae8001165a00dc01f8115178900ae0128053004a0c145de801d17822f0c1978bc505f202644524025804a2efc00e8bc100022cb401f8bc30056312c55a81e7006e031c018402b978600945df801d178227ec4ff8407005604640198af9018a0cd456582eb009900ce114804f068600ca015cbc3003a2f045df8359156a079c007c01d17820004596803f006e031c0078075177a14f42a18371065a0cd40da8af8804b2efc00e8bc116b600ac01a8a8b004a2f0a01ac001165a032c00e8bc1054e0d6401f89fb0b921734468843d062e0dfc20285f3158e087c5e38b73177603dc05a82310a22019a015cbc3065a00745e08335065e2be40da8bbc804b0bcc5e2401d80562be40128047003a2f1c5e2803f027e0cfc5e18bbd05f210241d18001165a179c675810b0095009600e8025178d00760008b2d00562be45e2803f13f627fc00e832d067e0d045e18bbd008600d455a8ac30a6a14a415d8bbf077a0e340934035803a00ac57c833f177a2f0c1968bc500022cb40248035177d012e1888b5a809300740158af90086028c058404380562be400e833f177a2f0c19680a500022cb45e2804305f200fc0238051156a2e5c56185350a52267c15e401d809200741924049805604fc57c4035829a0aea015c02b004a2f1c01a804b16e500d60008141165900ae024836500022cb45e1814116e600d45ad8055018a0d540154049978a2efc5e182f3009101365e2803f0232020c026872b177901265df8bc500022cb401f8bc3018a05045b9803516b6015c02d8bc70812012202dc3c706ce02d462d4057807e101c0248055978e012e1e3813a80930d4c09885ee806b1b3c62580db154a104a012cbc500022cb455a8037007e00945e14031855601d2015c08900022cb401f80cb02a211840f180f8801f2b0c0b581448003000401a8b5b01a600ac5de8bc501022ad417e8030800300d45ad802b177a2f140008407007e14e42958081156a0bf41d3803516b600040078bbf071a034c02a89ad002100d65e18537156a00d406a8b7300562ef401f8631158500d60158bbd178a00d417582fd012500d603c8b73007e17cc21e853900b600c601f8094801f00c457c8035001e2d6a01ac0f3059a00ac5de8001007e0e5c1f9813d16e601245e1403197862f140158bbd05de000420383530062031404d837080572f0c01a8bbf178a00fc179802b0bbe34940258bc100ae2be41c5805b8a6e2ad202bc33f031500ae01a8bbf00b62f14179835300ae0004203803f0a6e2ad4063802b06e22be4196838b059214e4295842b00220e9a02dcbc505e60d4c15886591782012c2ef805b023e2ad202dc001080e031c015805b06e1012e5e282f313c100d601a804b156900d65e1805d15f200d45e28001080e00fc031832d066a2f04191811506aa0fcc5e34063807e2f1417f838b0a7a150c0618001080e06941b8405d978a00fc5e1804b156a031c17f802b0bbe349454e8cc7172d012e02b8303187d00ae5e1818b178a000420380c705fe0cb419f815306e1003e06980b28003012c5de8bc3005601745ad800106a60c045df400180962ef402b800f177e00040a480b880b70cd457c400f80962ef4180802a80032f145e1802b05d600fc000800f0a6614dc10a8ab4801f336467582d5001e348a025cbc300962f1c1aa8bc5081200fc02d8b5b00c605445b9813d075205641f6811f0bee2ad46928ac280c7)))) (q (q (ReplayFast.packedGroup 6 0x84229804d009200c444b80e3141e21b202ec00512250166002801a809b0134473801b080e05bc1d08a7910ad014e00d800511c101360718031089e0064470803f11d2283c42b401b80ba23a4026805300360f2c507871c8037009400d805300ba23a40718a0f00da01c4010875b01c6061c3e0805880e3114c00d406d81c6283c040405d803601342278501007e0124484873d0f1601c4040404d80a6006c227804d08f22084104844f0f16112448784c1033203441308080809b006c23c804d192216e400d803f11d2014c0c888e900a626143f5404d80ba01340c3875280bb03343bd40538062014c02e872280a700c400d844f112200fc47484e30bf6225423580e300a61fc202ec0310036113c448803f11d2138c2fd889508d613cc2b584790ece03343fc401b8036015e01880188037009442b820b003634ec2b5862f00ae007c015845100d9015e00d811100ae08e4011c07f1225006e011801b00af044422188ff00ae23a448d84cb0096016c3ed4057839e099c25e864d0a16321423b88a08047008c221806100ba0b0447440238056007c160802307360122011c01f0c5e15c4316855b0582326c14788e907d2008a015c03100560104410403180ae0094101827111ce00c400a88e9000a020c00f86251922233c0b6886681071f5c3d68aad0e91015e203827111ce00540188083007a015a041c8e508de080c3e34081889e219a03fc46b123500c6018807f00822084041890904060202041c07f0062010441086d901c6055439e40818fae005447484b70206047463f81090c4a071c2c98aa310cd01fe0188271104e244c3c788a9123500c6018827111cd00c600a88e9096e138c101800508a2008403f811d18fe1f1c0c080310c4901fe050881f0f4620941cd855e80fb0e6c228802080f7113c39e40318e921e3400280450f1100ae10f8012800701ec03e80030962092c259818f13b62adc0b2803100c228940158269145d01f62498499096201f40fa81f303e101f6001820480f7000c259818f040201ec2e089da80f7000c10b4079841209a40c3859480ef12f40cc820900eb09a4068407384d230d2010c19300e6001401e807700ea008403c801f0c4a147c456846f0f7101e603b88010976135c3128c910f72274c3b9407780e6001445a83dd00ea1eec3b98181109208e423788b880eb016c039406f8b96018447c806f102a1dfc370844911ea05e402a87ca80df018447c847910b60094399877f00c223e4038845300e5018600a8061003e18bc2b88019051e097c29d406d89a6086408e856b149e154a027c4ef009d01ae020803d0489018600980158406018401b80870029019e3a3846f0f0501862e583690a020184175804909ce00f4031801f040618940f2851e80c7027400a400d84060032030c17105da0274264837701e2126a02fc2671869016e101800502b900be4e9836d052100663b2802f110a113c005c00b0026222a005c00b00c61d9401780191109002e02d888b111a002c0bd86071071002e0318025111a017c1f5888107d2016c445806100ce004c44284d1001611441f185af01ba068a033c061111a222402d888b09c6018c01e888712c62564312405f80b6222c44680610512213a02dc765089e2214017c18700c2221c02d87f70082222c02f88d70b2216743b284c1005e31e202fc061110e017c3b2405b80ce018c02d81b680cf007c3128c911a7620e2031c765000a22140c380631116019c3fb801f0c4a181400288850da62222033c0631116001444280610242221a031c005110a1d94030815708f2221c3fb8199030e066c2bd81ac80c3110c442806310721124445801f0c4a32440308d3a80c7110c44280410892222a030c1870ec9017e260819b0b3e281c63c405b9072082c083805f111601ec02d844b110e12e4159867e80b71d9402d802480bf1d9441c802508a6016e038887a80af007c312851f122e21ba013c39b0049007e02b805f003e0f944d6823b02be0fe407381a1004e07fc045401f80c2018c02d8c7f00be015c00f89c71192241405b89b680c7016c02b800518fe23ea030c44b00bf016c02ec4d7097231fc480405b8b96015e02b84db09ae12e463f84d313d6112c4804057804a00f400c84db09ae12e41cd8073089623d43c0895111f9013e0bf84810916345201fc271009e130c52987df007d013e027805100aa108404880970de619ac37a84fd07ba048c1a5405586ee03b2028c06b14fd013e2e584eb000e0f9c43b40438b2213bc021404991d20124027807308a6246c489878f0b9604444a8404f88a2064c459404b841605da024c04f00e60144433844b10d212e4024804a80a7061c3b34051841623843bd844b030e0674471404f88a2229a026c8d701c1012e26b8625192234ec42b4049830e1d6a01bc0050031009e63189311241006601b81710dd21ab42668049088611440138a4700320092013c091004e009437286610d7e12e40b9839b0c2619bc0bd800714cd012622786ec808f080c3a34043841213042ce854b135208ac21b837901e6327a01fc0c103ea126a01dcc7703ea04d201bc377014d00d620a80cd030e194a019c0ff0519007638781870e3a082c19b87368037244c0c3878e8013205c3c089d30f99001625980090856006c1f28c430bca13fc00280328037) (q (ReplayFast.packedGroup 5 0xb60048760805700243a6402780121dba00fc0090ead004e00487848023240c004c01300120042009c013003e18946488027007a00ac01785d10302013c101801f0c4a00f4016402f8022004c101801f0c4a009c01e80610f9e1394016820b0886007c31181390c56153c3e987cd096e10644d884770d0610cc1f48379059a065a016c02f0a3d004e0308011005a00ac02d8013003e1894648802f0ba2006416087d2805f1eac237885e805b0184009801f0c4a00b4510851e805b00f4013c00500230184015802d002223ec63f80110c4a324401387ca805b0184016801111f500b61018c7f00222214160885a805700443bf802d0eb200bc01584d90c5e18940e780190f060114023402f80c21e1a016c07d0057009400280110efd002622880088023010400f8625002205ec648802b0e1600b2008c02b002100b669d884c805700ac020801f0c4a324430286d31a76217a015c0610082007c31286050c4e00ac0c381950f0611ac1e6851b056e00f4127800303ba310a015c3b3133e010400f8625192234ec3d540278ba2216a011c0070cd60152006c3e5001900560f5801a8007000c0ba400d80063182004c00d088600840068005004e009402d8061144211a426a8005007a095403386251922002400a8819008a1e8200ac62b0a9e18946488061033208cc4e982a10f9d00360098021001a01040d980150046189464885d51295008e26c8038801b008c101800d03ca00540208147011e01aa011c041102a008400a804102aa009c0be810304060794282401d89c601ca00dc01b003a172c474401d8036001401580231226007423c80710892243c260878b0332082403a80568047015c011801d005600b43c78479007e1d4c474809f049e01ca016c02d0056239a016c18700ae008c00e801b08f200fc22488e909c600b44118073142e07a40c2402d803a11e40118035005a1faa011c01d0062008c0248479009a01442398891104200bc3c540518046013400e804908f200c43eb87a30f6a00fc22488e90fb201dc3a4404d8046113c024c02b00361f6c239805c804700ac0188023112e01fc018846b1129008e015804900b2008a024c44f0036013400e847900921124487882308e219f40f488cc8093006c02680490f1611ac3c64049803a11e402487eb00f2219a026c8e9007e0144465846d1221012600d801d08f2073c13384bd0c9a32141f489ad009201c42388804809312f4133820b0332034200ec02b00921ce403d8049003900ae030802b00ae007c47482c110ad00ae00d800500550126029806d009a012407186c50ef501fe227889080e3113c410406d809a) (ReplayFast.packedGroup 4 0x4c01e806b0016060c01f8057007a001c001400b802e015402b803d005e0034536800a801b13b4006808e802f00f402b80bb007100060008017006e008400d8037002e172c229806900220024033853b02e2253c12f805d00b200cc03040218b96115400fc4790486056a00dc05b00450006031803b002e033c00f805b0b9600f400b8069003e080c12580010012008400d802788d60042010c199006206e4020401f8022172c01e84cb003e00b4025802a803f132c01f8181003e03ec018401f802e01a426089d30b22167414a8c788037080c016801f017a009a00bc44b06d20ddc00b84430892002403685cb009a0b6c00d84e70042097c07680e500a6019c21482b90089005e010806d0b96005c014809707a2006c2248443008e00440248009058a0dbc187406d85b607d403684a50b9611240388007007a110c004866b01820d9c1a38123002101c622485cb007a110c0048067129e0042036c09105b612940fa80e8808b30d4022406b800a002600488f880d3002447f406780122ada030c00901dd0176004824880b300244e64057801207ea02ac009118d014e004806880a300240a1404f801224a2026c00907a9012600486d4808f00243824045801221fa020c009106500fe00487d080730024483403180121fca017c00910c1))) (q (ReplayFast.packedGroup 3 0x2e0058025000a000c00c800f08e200344018775089201dc461400f800a0064271801d00c900362358005003226b41f4867d1031002e00180050016101c1e78001800613140008449103a1e1c480800f019a105402180348017001400584e300321e0c235805f0eb1002e0028019080e01e4005801f0005002e4a888188013113c001400584e2000e0018013040600fc0028181002100160008003001a00141018067009e00240054011807a002411c802e800700640178001009e000c004805f0071002600880270011004602d803f08de004200bc209097e0342006c15504e20142005c0030fe1001e03788fa8007) (q (ReplayFast.packedGroup 1 0x2054134844911ea066400b400f80060014003801908f21754507885a80170004001844f0efd0006000800308f200140ab400180160002006c0150005) (ReplayFast.packedGroup 0 0x200f41ec800c800300040058009001e001400180070032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21438 : (runProg 6 (evenMask 217) (s21438,get4 s21438 0) p21438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h42 h64 h78 h79 h80 h84 h88 h90 h93 h104 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s21438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5444 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u120 (R u88 Z1217 88) 120),Z6416,(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R u107 Z2439 107),(R Z7778 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3762⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5609 u42 42) u106 106),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z6674 u104 104) u108 108),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u57 Z2938 57),Z4346⟩,⟨⟨(R u107 Z529 107),(R (R Z5782 u42 42) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u116 Z1847 116),Z6976,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z3211,(R Z4660 u117 117)⟩,⟨⟨(R u26 Z875 26),Z6102,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7357 u28 28) u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3519,(R (R (R Z5152 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5482,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1352,Z6472,Z1352,Z1352⟩,Z2560,Z3854⟩,⟨⟨Z270,(R Z5649 u117 117),Z270,Z270⟩,⟨(R u1 Z1663 1),Z6751,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2957 121),(R Z4420 u93 93)⟩,⟨⟨(R u80 Z584 80),(R Z5848 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1902,Z7047,Z1902,Z1902⟩,Z3322,(R (R Z4828 u42 42) u106 106)⟩,⟨⟨Z961,Z6172,Z961,Z961⟩,⟨Z2262,(R Z7525 u28 28),Z2262,Z2262⟩,Z3575,(R (R Z5212 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1426,(R (R Z6554 u28 28) u108 108),Z1426,Z1426⟩,(R Z2665 u119 119),Z3879⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z5711 u42 42) u106 106),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R Z1759 u106 106),(R Z6839 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u57 Z3033 57),Z4486⟩,⟨⟨(R u14 Z657 14),Z6000,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1959,Z7139,Z1959,Z1959⟩,Z3373,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6256 u28 28),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2319,(R Z7591 u28 28),Z2319,Z2319⟩,Z3620,Z5262⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5549 u42 42) u93 93) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1554,(R Z6614 u108 108),Z1554,Z1554⟩,Z2731,(R (R (R Z4152 u42 42) u84 84) u106 106)⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z5762 u42 42) u106 106),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u107 Z1796 107),Z6895,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z3124,(R (R Z4568 u42 42) u106 106)⟩,⟨⟨Z811,Z6050,Z811,Z811⟩,⟨(R u7 Z1996 7),Z7232,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3433,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨(R Z1127 u118 118),Z6368,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u126 Z2377 126),(R Z7674 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3696,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5458,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6430 u104 104),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2459,(R (R Z7787 u104 104) u108 108),Z2459,Z2459⟩,Z3780⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z6692 u108 108),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,(R u57 Z2942 57),(R Z4370 u93 93)⟩,⟨⟨Z548,Z5817,Z548,Z548⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6995 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z3232 u64 64),Z4707⟩,⟨⟨(R u26 Z882 26),Z6118,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u107 Z2226 107),Z7377,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3525,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5487,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1364 u28 28),(R Z6480 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2586 u52 52) u58 58),Z3861⟩,⟨⟨(R Z296 u72 72),(R (R Z5665 u42 42) u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u1 Z1674 1),(R Z6769 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2961 121),(R (R Z4430 u42 42) u106 106)⟩,⟨⟨Z599,(R Z5871 u117 117),Z599,Z599⟩,⟨(R Z1922 u117 117),(R Z7064 u108 108),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3327,Z4837⟩,⟨⟨(R Z968 u84 84),(R Z6196 u28 28),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2295,Z7540,Z2295,Z2295⟩,Z3593,(R Z5224 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5530 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6572,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u120 (R u116 Z2697 116) 120),Z3883⟩,⟨⟨Z387,(R (R Z5716 u42 42) u106 106),Z387,Z387⟩,⟨(R Z1763 u106 106),(R (R Z6844 u28 28) u108 108),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z3055 121),Z4510⟩,⟨⟨(R u7 Z716 7),(R Z6010 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7153 u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3382,(R Z5065 u84 84)⟩,⟨⟨Z1095,Z6272,Z1095,Z1095⟩,⟨Z2342,(R (R Z7596 u28 28) u119 119),Z2342,Z2342⟩,Z3644,(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5561 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1560,Z6632,Z1560,Z1560⟩,Z2744,(R Z4182 u84 84)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5767 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1814,Z6920,Z1814,Z1814⟩,(R u62 (R u57 Z3131 57) 62),(R (R (R Z4576 u42 42) u106 106) u117 117)⟩,⟨⟨(R u1 Z828 1),Z6068,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2021 71),(R Z7278 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3454,(R Z5121 u84 84)⟩,⟨⟨(R u7 Z1145 7),Z6378,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2401,(R (R Z7737 u28 28) u108 108),Z2401,Z2401⟩,Z3726,(R (R (R Z5421 u42 42) u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5465 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1276 121),Z6440,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u80 Z2484 80),(R (R Z7808 u104 104) u108 108),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3803⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5626,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R Z6726 u104 104),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,(R (R u57 Z2948 57) u58 58),(R (R (R Z4384 u42 42) u93 93) u106 106)⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5824 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1885,(R Z7005 u108 108),Z1885,Z1885⟩,Z3256,Z4773⟩,⟨⟨(R Z913 u84 84),Z6134,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7387 u119 119),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3563,(R Z5171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1375,(R Z6536 u28 28),Z1375,Z1375⟩,Z2632,Z3866⟩,⟨⟨(R u7 Z306 7),(R (R Z5671 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1692 65),(R Z6796 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2992 121) 126),Z4446⟩,⟨⟨(R u14 Z609 14),Z5968,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1926,Z7112,Z1926,Z1926⟩,Z3341,(R (R Z4861 u42 42) u106 106)⟩,⟨⟨Z1023,(R Z6216 u104 104),Z1023,Z1023⟩,⟨Z2302,(R Z7552 u104 104),Z2302,Z2302⟩,Z3609,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5538 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1461,(R Z6586 u108 108),Z1461,Z1461⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z3934 u42 42) u106 106)⟩,⟨⟨(R u1 Z398 1),Z5731,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1771,(R Z6859 u108 108),Z1771,Z1771⟩,(R u121 (R u107 Z3060 107) 121),Z4528⟩,⟨⟨(R u7 Z723 7),Z6020,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1981 7),(R (R Z7169 u108 108) u119 119),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388,(R (R (R Z5092 u42 42) u84 84) u106 106)⟩,⟨⟨(R u88 Z1104 88),(R Z6280 u108 108),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2347,(R Z7618 u104 104),Z2347,Z2347⟩,Z3651,(R (R Z5275 u42 42) u106 106)⟩⟩,⟨⟨⟨Z161,(R Z5576 u93 93),Z161,Z161⟩,⟨Z1565,(R Z6640 u108 108),Z1565,Z1565⟩,(R u62 Z2789 62),Z4230⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z5772 u42 42) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1822,Z6946,Z1822,Z1822⟩,(R u62 Z3191 62),(R (R Z4588 u42 42) u106 106)⟩,⟨⟨(R u65 Z849 65),Z6078,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2052,Z7314,Z2052,Z2052⟩,Z3498,(R Z5126 u84 84)⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),Z6390,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2427 u43 43),(R (R Z7754 u28 28) u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3737,(R (R Z5427 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5469 u42 42) u106 106) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6460,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨Z247,Z5636,Z247,Z247⟩,⟨(R u88 Z1643 88),Z6741,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u121 Z2953 121),(R Z4404 u93 93)⟩,⟨⟨(R u80 Z577 80),Z5831,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1895,(R Z7026 u119 119),Z1895,Z1895⟩,Z3317,(R (R Z4803 u42 42) u106 106)⟩,⟨⟨Z926,Z6146,Z926,Z926⟩,⟨(R u107 Z2241 107),Z7495,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3569,(R (R Z5188 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1390,(R Z6546 u28 28),Z1390,Z1390⟩,(R u116 Z2642 116),Z3875⟩,⟨⟨(R u71 Z326 71),(R Z5703 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1724,Z6812,Z1724,Z1724⟩,(R u57 Z3020 57),Z4468⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5990 u28 28),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1934,(R (R Z7132 u28 28) u104 104),Z1934,Z1934⟩,Z3355,(R (R Z4866 u42 42) u106 106)⟩,⟨⟨Z1047,Z6240,Z1047,Z1047⟩,⟨Z2310,Z7572,Z2310,Z2310⟩,Z3615,(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5544 u42 42) u93 93) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1472 u30 30),Z6602,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2723,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u65 Z422 65),Z5741,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1789 u43 43),(R Z6873 u119 119),(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4560 u42 42) u106 106)⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80),Z6036,(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u78 78) u79 79) 80)⟩,⟨(R u7 Z1990 7),Z7209,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3425,(R (R (R (R Z5105 u42 42) u84 84) u93 93) u106 106)⟩,⟨⟨(R u88 Z1113 88),Z6354,(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7646 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3668,Z5287⟩⟩,⟨⟨⟨Z166,(R Z5586 u93 93),Z166,Z166⟩,⟨Z1579,(R Z6656 u104 104),Z1579,Z1579⟩,Z2839,Z4322⟩,⟨⟨(R Z517 u43 43),(R (R Z5777 u42 42) u106 106),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1829,(R Z6961 u28 28),Z1829,Z1829⟩,(R u126 Z3205 126),Z4646⟩,⟨⟨(R u65 Z856 65),(R Z6086 u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2083,Z7337,Z2083,Z2083⟩,Z3505,(R Z5142 u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6404,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2432 107),(R (R Z7763 u28 28) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3754,Z5435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5454 u42 42) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z6418,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R u107 Z2444 107),(R Z7782 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3763⟩,⟨⟨(R Z191 u84 84),(R (R Z5610 u42 42) u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z6680 u104 104),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,(R u57 Z2939 57),(R Z4356 u117 117)⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1848,(R Z6977 u104 104),Z1848,Z1848⟩,Z3228,Z4666⟩,⟨⟨Z877,Z6106,Z877,Z877⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7358 u28 28) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3521,(R (R (R (R Z5153 u42 42) u84 84) u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5483,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1358,(R Z6474 u104 104),Z1358,Z1358⟩,(R (R Z2581 u52 52) u58 58),Z3858⟩,⟨⟨Z292,Z5652,Z292,Z292⟩,⟨(R u1 Z1666 1),Z6758,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2958 121),Z4422⟩,⟨⟨Z586,(R Z5849 u117 117),Z586,Z586⟩,⟨Z1919,(R Z7049 u108 108),Z1919,Z1919⟩,Z3323,Z4830⟩,⟨⟨(R Z964 u84 84),Z6184,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2264 u42 42) u43 43),(R (R Z7527 u28 28) u108 108),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3579,Z5214⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5524 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1427,(R Z6558 u28 28),Z1427,Z1427⟩,(R u120 (R u116 Z2693 116) 120),Z3880⟩,⟨⟨(R u7 Z335 7),(R (R Z5712 u42 42) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1760 u106 106),(R Z6841 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z3045 121),Z4490⟩,⟨⟨(R u14 Z659 14),Z6002,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1968,(R Z7141 u108 108),Z1968,Z1968⟩,Z3375,(R Z5060 u84 84)⟩,⟨⟨Z1076,Z6260,Z1076,Z1076⟩,⟨Z2320,(R (R Z7592 u28 28) u104 104),Z2320,Z2320⟩,Z3632,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5550 u42 42) u93 93) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1555,(R Z6616 u108 108),Z1555,Z1555⟩,Z2732,(R Z4162 u84 84)⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z5763 u42 42) u106 106),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1797,(R Z6896 u104 104),Z1797,Z1797⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4570 u42 42) u106 106)⟩,⟨⟨(R u1 Z814 1),Z6052,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1997 7),(R Z7251 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3443,(R (R Z5114 u84 84) u93 93)⟩,⟨⟨Z1129,Z6370,Z1129,Z1129⟩,⟨(R u126 Z2382 126),(R (R Z7678 u104 104) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3703,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5459,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6432 u104 104),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2475 u64 64),(R Z7798 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3783⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5615 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1606,(R (R Z6700 u108 108) u119 119),Z1606,Z1606⟩,(R u57 Z2944 57),(R Z4372 u93 93)⟩,⟨⟨Z550,Z5818,Z550,Z550⟩,⟨Z1871,(R (R Z6997 u28 28) u108 108),Z1871,Z1871⟩,(R Z3233 u64 64),Z4732⟩,⟨⟨Z887,Z6122,Z887,Z887⟩,⟨(R u107 Z2232 107),(R Z7383 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3530,(R Z5166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5495 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1365 u28 28),Z6484,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 Z2602 116),Z3862⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z5666 u42 42) u106 106),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u1 Z1677 1),Z6772,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2962 121),(R (R Z4431 u42 42) u106 106)⟩,⟨⟨(R u14 Z602 14),Z5956,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1923 u117 117),(R Z7085 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3328,(R (R Z4839 u42 42) u106 106)⟩,⟨⟨Z973,Z6200,Z973,Z973⟩,⟨Z2297,Z7546,Z2297,Z2297⟩,Z3595,(R (R (R Z5225 u42 42) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5531 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6576,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u120 (R u116 Z2698 116) 120),Z3885⟩,⟨⟨(R u1 Z389 1),Z5726,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1764 u106 106),Z6850,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4515 u42 42) u106 106)⟩,⟨⟨(R u7 Z719 7),(R Z6012 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1975 u118 118),(R Z7154 u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3384,(R Z5067 u84 84)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z6274 u104 104),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2344,Z7599,Z2344,Z2344⟩,Z3645,(R (R Z5271 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5562 u93 93) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1562,(R Z6634 u104 104),Z1562,Z1562⟩,(R u62 Z2777 62),Z4196⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R (R Z5768 u42 42) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1818,(R Z6922 u28 28),Z1818,Z1818⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4582 u42 42) u106 106)⟩,⟨⟨(R u1 Z830 1),Z6070,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z7279 u108 108),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,Z3456,(R Z5122 u84 84)⟩,⟨⟨(R u7 Z1146 7),Z6380,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2404,(R (R Z7740 u28 28) u119 119),Z2404,Z2404⟩,Z3729,(R Z5423 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5466 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1277 121),(R Z6446 u119 119),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7822 u119 119),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3820⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5627,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1637 88),(R Z6727 u108 108),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u121 Z2949 121),(R Z4392 u93 93)⟩,⟨⟨(R u80 Z573 80),Z5826,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1888,Z7010,Z1888,Z1888⟩,(R (R Z3258 u119 119) u128 128),(R (R Z4774 u42 42) u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6136,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R Z7388 u104 104) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3564,(R Z5176 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5504 u117 117),Z35,Z35⟩,⟨Z1377,(R Z6538 u28 28),Z1377,Z1377⟩,(R Z2634 u52 52),Z3868⟩,⟨⟨(R u7 Z314 7),Z5685,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1698 65),(R Z6802 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z2996 121) 126),Z4450⟩,⟨⟨Z615,Z5976,Z615,Z615⟩,⟨Z1927,(R Z7128 u28 28),Z1927,Z1927⟩,Z3351,(R (R Z4862 u42 42) u106 106)⟩,⟨⟨Z1032,(R Z6218 u108 108),Z1032,Z1032⟩,⟨Z2304,(R Z7556 u119 119),Z2304,Z2304⟩,Z3610,(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5540 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1464,(R Z6588 u108 108),Z1464,Z1464⟩,(R u120 (R u116 Z2709 116) 120),(R Z3996 u93 93)⟩,⟨⟨(R u65 Z415 65),Z5732,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1777,(R Z6865 u108 108),Z1777,Z1777⟩,Z3071,(R Z4540 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z6026 u119 119),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1984 7),Z7182,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3390,(R Z5094 u84 84)⟩,⟨⟨(R u88 Z1105 88),Z6284,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2348,(R Z7619 u108 108),Z2348,Z2348⟩,Z3661,(R (R Z5276 u42 42) u106 106)⟩⟩,⟨⟨⟨Z162,(R (R Z5577 u93 93) u117 117),Z162,Z162⟩,⟨Z1566,Z6644,Z1566,Z1566⟩,(R u62 Z2790 62),(R Z4313 u93 93)⟩,⟨⟨Z493,(R (R Z5773 u42 42) u106 106),Z493,Z493⟩,⟨Z1823,(R Z6949 u28 28),Z1823,Z1823⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z4624⟩,⟨⟨(R u65 Z851 65),Z6080,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2053 u56 56),(R Z7322 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3500,(R (R (R Z5128 u42 42) u84 84) u106 106)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),Z6392,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u107 Z2428 107),(R Z7756 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3739,(R Z5429 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5471 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6462,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z3833⟩,⟨⟨Z259,(R Z5639 u117 117),Z259,Z259⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6742,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u121 Z2954 121),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u80 Z578 80),(R Z5833 u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1897,(R (R Z7027 u104 104) u108 108),Z1897,Z1897⟩,Z3318,(R Z4809 u117 117)⟩,⟨⟨Z938,Z6148,Z938,Z938⟩,⟨Z2259,(R Z7497 u108 108),Z2259,Z2259⟩,Z3570,(R (R Z5189 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5517 u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,(R Z6548 u28 28),Z1391,Z1391⟩,(R u116 Z2643 116),Z3876⟩,⟨⟨(R u71 Z328 71),Z5707,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1734 u42 42),(R Z6813 u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z3022 57),(R (R Z4473 u42 42) u106 106)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R Z5992 u28 28),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1937,(R (R Z7133 u28 28) u108 108),Z1937,Z1937⟩,Z3357,(R (R Z4867 u42 42) u106 106)⟩,⟨⟨Z1049,Z6244,Z1049,Z1049⟩,⟨Z2313,(R Z7588 u28 28),Z2313,Z2313⟩,Z3616,Z5256⟩⟩,⟨⟨⟨Z88,(R (R (R Z5545 u42 42) u93 93) u106 106),Z88,Z88⟩,⟨(R u126 Z1541 126),Z6604,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2725,(R Z4138 u84 84)⟩,⟨⟨(R u65 Z424 65),Z5746,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1790 u43 43),(R (R Z6874 u104 104) u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4562 u42 42) u106 106)⟩,⟨⟨(R u80 (R (R Z807 u78 78) u79 79) 80),Z6040,(R u80 (R (R Z807 u78 78) u79 79) 80),(R u80 (R (R Z807 u78 78) u79 79) 80)⟩,⟨(R u7 Z1992 7),(R Z7217 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3427,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R u88 Z1114 88),(R Z6362 u28 28),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u62 Z2362 62),(R (R Z7648 u28 28) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3689,Z5290⟩⟩,⟨⟨⟨Z182,(R (R Z5588 u42 42) u106 106),Z182,Z182⟩,⟨Z1586,(R Z6660 u108 108),Z1586,Z1586⟩,Z2842,(R (R Z4330 u42 42) u106 106)⟩,⟨⟨(R Z519 u43 43),(R (R Z5778 u42 42) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1831,Z6965,Z1831,Z1831⟩,(R u126 Z3206 126),Z4648⟩,⟨⟨Z864,Z6092,Z864,Z864⟩,⟨(R u57 Z2100 57),(R Z7353 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3509,(R (R (R Z5149 u42 42) u84 84) u106 106)⟩,⟨⟨(R u71 Z1172 71),(R Z6410 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2433 107),(R (R (R Z7765 u28 28) u108 108) u119 119),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3756,(R Z5439 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z6424,(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R Z2451 u79 79),Z7784,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3776⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5611 u42 42) u106 106),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R Z1603 u79 79) u93 93),(R (R Z6686 u104 104) u119 119),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,(R u57 Z2940 57),Z4364⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5785 u42 42) u106 106) u117 117),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u116 Z1854 116),(R Z6978 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z3229,Z4668⟩,⟨⟨(R u26 Z878 26),Z6108,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7364,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3522,(R (R (R Z5155 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5484 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1359,(R Z6476 u104 104),Z1359,Z1359⟩,(R (R Z2582 u52 52) u58 58),Z3859⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5653 u42 42) u106 106),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u1 Z1668 1),(R Z6759 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2959 121),Z4428⟩,⟨⟨(R u80 Z589 80),Z5856,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1920 u117 117),(R Z7058 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3325,Z4832⟩,⟨⟨(R Z966 u84 84),Z6188,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2265 u42 42) u43 43),(R (R Z7530 u28 28) u119 119),(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,Z3589,Z5216⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5527 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1430,(R Z6560 u28 28),Z1430,Z1430⟩,(R u116 Z2694 116),Z3881⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5713 u42 42) u106 106) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1761,(R Z6842 u28 28),Z1761,Z1761⟩,(R u121 (R u107 Z3047 107) 121),Z4494⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z6004,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7146,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3378,(R Z5062 u84 84)⟩,⟨⟨Z1082,Z6264,Z1082,Z1082⟩,⟨Z2334,(R (R Z7593 u28 28) u108 108),Z2334,Z2334⟩,Z3633,Z5266⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5559 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1556,(R Z6626 u119 119),Z1556,Z1556⟩,Z2735,(R Z4166 u84 84)⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R (R Z5764 u42 42) u106 106) u117 117),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u107 Z1799 107),Z6911,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4572 u42 42) u106 106)⟩,⟨⟨(R u1 Z817 1),Z6056,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2016 71),Z7259,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3451,(R (R (R Z5117 u42 42) u84 84) u106 106)⟩,⟨⟨(R u7 Z1141 7),Z6374,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2388 126),(R Z7735 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3706,Z5306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5460 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6434 u108 108),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7799 u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3784⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5616 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6708 u119 119),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z2946 57),(R Z4380 u93 93)⟩,⟨⟨Z555,Z5821,Z555,Z555⟩,⟨Z1876,Z7003,Z1876,Z1876⟩,(R Z3234 u64 64),(R Z4755 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6124,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z2233 107),(R Z7384 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3531,(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1372,(R Z6492 u119 119),Z1372,Z1372⟩,(R Z2611 u118 118),Z3863⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5668 u42 42) u106 106) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u1 Z1678 1),Z6773,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2963 121),(R (R Z4432 u42 42) u106 106)⟩,⟨⟨(R u14 Z603 14),Z5958,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1924,(R Z7097 u28 28),Z1924,Z1924⟩,Z3333,(R (R Z4849 u42 42) u106 106)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z6208,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2299,(R Z7547 u104 104),Z2299,Z2299⟩,Z3596,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5532 u42 42) u93 93) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6580,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u116 Z2700 116),Z3886⟩,⟨⟨(R u1 Z392 1),Z5727,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1765,(R Z6852 u108 108),Z1765,Z1765⟩,(R u121 Z3057 121),(R (R Z4516 u42 42) u106 106)⟩,⟨⟨(R u7 Z720 7),(R Z6014 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7158 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3385,(R Z5071 u84 84)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R Z6276 u104 104),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2345,(R Z7613 u104 104),Z2345,Z2345⟩,Z3647,(R (R Z5272 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5564 u93 93),Z141,Z141⟩,⟨Z1563,(R Z6636 u104 104),Z1563,Z1563⟩,(R u62 Z2780 62),(R Z4200 u93 93)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z5769 u42 42) u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1819,Z6926,Z1819,Z1819⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4584 u42 42) u106 106)⟩,⟨⟨(R u65 Z840 65),Z6074,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2031,(R (R Z7283 u104 104) u108 108),Z2031,Z2031⟩,Z3489,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R u7 Z1148 7),(R Z6382 u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2423 u43 43),(R (R Z7749 u28 28) u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3733,(R Z5425 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5467 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6448 u119 119),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2509 57),(R (R Z7823 u104 104) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5628 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u80 Z1638 80),Z6735,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u121 Z2951 121),(R Z4394 u93 93)⟩,⟨⟨Z574,Z5827,Z574,Z574⟩,⟨Z1893,Z7016,Z1893,Z1893⟩,(R (R Z3259 u119 119) u128 128),(R Z4780 u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6138,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z7394 u108 108) u119 119),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3566,(R Z5182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5505 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,(R Z6542 u28 28),Z1388,Z1388⟩,(R Z2635 u52 52),Z3873⟩,⟨⟨(R u7 Z317 7),Z5691,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1704 65),(R Z6808 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3018,Z4462⟩,⟨⟨Z625,Z5980,Z625,Z625⟩,⟨Z1928,(R Z7129 u28 28),Z1928,Z1928⟩,Z3352,(R (R Z4863 u42 42) u106 106)⟩,⟨⟨Z1044,Z6224,Z1044,Z1044⟩,⟨Z2306,(R (R Z7557 u104 104) u108 108),Z2306,Z2306⟩,Z3613,Z5239⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5541 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1469 u30 30),Z6592,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4010 u42 42) u106 106)⟩,⟨⟨(R u65 Z418 65),Z5736,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1787 u43 43),(R Z6869 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4548⟩,⟨⟨(R u80 Z803 80),(R Z6028 u119 119),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u7 Z1986 7),(R Z7184 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3422,(R Z5096 u84 84)⟩,⟨⟨Z1108,(R Z6292 u119 119),Z1108,Z1108⟩,⟨(R u62 Z2351 62),(R Z7622 u119 119),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3663,Z5285⟩⟩,⟨⟨⟨Z163,(R Z5580 u93 93),Z163,Z163⟩,⟨Z1569,(R Z6652 u119 119),Z1569,Z1569⟩,(R u62 Z2792 62),(R Z4316 u93 93)⟩,⟨⟨Z514,(R (R Z5774 u42 42) u106 106),Z514,Z514⟩,⟨Z1825,(R Z6954 u104 104),Z1825,Z1825⟩,(R u126 Z3198 126),(R Z4636 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z6082 u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2054 u56 56),Z7326,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3501,(R (R (R Z5138 u42 42) u84 84) u106 106)⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),(R Z6398 u119 119),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2429,(R (R Z7758 u28 28) u119 119),Z2429,Z2429⟩,Z3741,(R Z5430 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5472 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6464,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),Z3835⟩,⟨⟨(R u14 Z261 14),Z5641,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z6743 u104 104),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u121 Z2955 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z580,(R Z5834 u117 117),Z580,Z580⟩,⟨Z1898,(R (R Z7033 u108 108) u119 119),Z1898,Z1898⟩,Z3319,(R (R (R Z4816 u42 42) u93 93) u106 106)⟩,⟨⟨Z940,(R Z6150 u104 104),Z940,Z940⟩,⟨Z2260,Z7506,Z2260,Z2260⟩,Z3572,(R Z5192 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5519 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1392,(R (R Z6550 u28 28) u104 104),Z1392,Z1392⟩,(R u116 Z2647 116),Z3877⟩,⟨⟨(R u71 Z329 71),(R (R Z5709 u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1738 u42 42),(R Z6814 u108 108),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u57 Z3029 57),(R (R Z4474 u42 42) u106 106)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5996,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1943,(R Z7134 u28 28),Z1943,Z1943⟩,Z3359,Z4877⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6248,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2316,(R Z7589 u28 28),Z2316,Z2316⟩,Z3618,(R (R Z5258 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5546 u42 42) u93 93) u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z6606,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,Z2726,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z431 65),Z5752,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1791 u43 43),(R (R Z6880 u108 108) u119 119),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u116 Z3106 116),(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80),Z6046,(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z808 u72 72) u78 78) u79 79) 80)⟩,⟨(R u7 Z1993 7),Z7221,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3428,(R (R Z5109 u84 84) u93 93)⟩,⟨⟨(R u88 Z1116 88),(R Z6364 u28 28),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z7654,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3690,Z5296⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5598 u42 42) u106 106),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1588,Z6664,Z1588,Z1588⟩,(R Z2848 u56 56),(R (R Z4332 u42 42) u106 106)⟩,⟨⟨Z522,(R (R (R Z5779 u42 42) u106 106) u117 117),Z522,Z522⟩,⟨Z1833,(R Z6966 u104 104),Z1833,Z1833⟩,(R u126 Z3209 126),Z4650⟩,⟨⟨(R u26 Z866 26),(R Z6098 u119 119),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u57 Z2102 57),(R Z7355 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3512,(R (R (R Z5150 u42 42) u84 84) u106 106)⟩,⟨⟨(R u88 Z1210 88),(R Z6411 u28 28),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2435,(R Z7772 u108 108),Z2435,Z2435⟩,Z3757,Z5441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5457,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1235,Z6428,Z1235,Z1235⟩,⟨Z2454,(R Z7786 u119 119),Z2454,Z2454⟩,Z3778⟩,⟨⟨Z194,(R (R Z5612 u42 42) u106 106),Z194,Z194⟩,⟨(R Z1604 u79 79),(R (R Z6688 u104 104) u119 119),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R u57 Z2941 57),Z4368⟩,⟨⟨Z546,(R (R Z5788 u42 42) u106 106),Z546,Z546⟩,⟨(R u116 Z1860 116),(R Z6992 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3231,Z4674⟩,⟨⟨(R u26 Z879 26),Z6114,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u121 Z2126 121),(R Z7366 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3524,(R (R (R Z5156 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5486,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1363 u28 28),(R Z6478 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2584 u52 52) u58 58),Z3860⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5664 u42 42) u106 106),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u1 Z1672 1),(R Z6760 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2960 121),(R (R Z4429 u42 42) u106 106)⟩,⟨⟨(R Z596 u108 108),(R Z5859 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1921 u117 117),Z7062,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3326,(R Z4834 u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z6194 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2267 u43 43),Z7533,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3591,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5528 u93 93) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1439,(R (R Z6568 u28 28) u119 119),Z1439,Z1439⟩,(R u116 Z2695 116),Z3882⟩,⟨⟨(R u7 Z341 7),(R (R Z5715 u42 42) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1762 u106 106),(R (R Z6843 u28 28) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z3048 121),Z4506⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z6008,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7147 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3380,(R (R (R Z5063 u42 42) u84 84) u106 106)⟩,⟨⟨Z1083,Z6268,Z1083,Z1083⟩,⟨Z2336,(R Z7594 u28 28),Z2336,Z2336⟩,Z3642,(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5560 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1557,(R Z6628 u119 119),Z1557,Z1557⟩,Z2740,(R Z4170 u84 84)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5766 u42 42) u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u107 Z1808 107),(R Z6913 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4574 u42 42) u106 106) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z6062 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R Z7261 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3452,(R Z5119 u84 84)⟩,⟨⟨(R u7 Z1143 7),Z6376,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z7736 u28 28) u104 104),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3725,(R Z5418 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5463,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1248 57),(R Z6436 u108 108),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7803 u104 104),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3789⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5625,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6725,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z2947 57),(R (R (R Z4382 u42 42) u93 93) u106 106)⟩,⟨⟨Z561,Z5823,Z561,Z561⟩,⟨Z1879,(R Z7004 u104 104),Z1879,Z1879⟩,(R Z3235 u64 64),(R (R (R Z4758 u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6130 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7385,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3534,(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5499 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1373,(R Z6534 u28 28),Z1373,Z1373⟩,Z2613,Z3864⟩,⟨⟨(R u7 Z305 7),(R (R Z5670 u42 42) u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u65 Z1689 65),(R Z6775 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2964 121),Z4440⟩,⟨⟨(R u14 Z606 14),Z5962,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1925,Z7101,Z1925,Z1925⟩,Z3339,(R (R Z4860 u42 42) u106 106)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6212,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2300,(R Z7548 u108 108),Z2300,Z2300⟩,Z3608,(R Z5229 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5537 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1459,(R Z6584 u104 104),Z1459,Z1459⟩,(R u120 (R u116 Z2703 116) 120),(R Z3918 u93 93)⟩,⟨⟨(R u1 Z396 1),Z5730,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1766,(R Z6858 u104 104),Z1766,Z1766⟩,(R u121 (R u107 Z3058 107) 121),Z4524⟩,⟨⟨(R u7 Z722 7),(R Z6016 u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1977,(R (R Z7163 u104 104) u108 108),Z1977,Z1977⟩,Z3386,(R Z5072 u84 84)⟩,⟨⟨(R u88 Z1103 88),(R Z6278 u108 108),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2346,(R Z7614 u108 108),Z2346,Z2346⟩,Z3649,(R (R (R Z5273 u42 42) u106 106) u117 117)⟩⟩,⟨⟨⟨Z160,(R Z5565 u93 93),Z160,Z160⟩,⟨Z1564,(R Z6638 u108 108),Z1564,Z1564⟩,(R u62 Z2781 62),(R (R Z4216 u42 42) u106 106)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z5770 u42 42) u106 106) u117 117),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1820,(R Z6928 u108 108),Z1820,Z1820⟩,(R u62 Z3181 62),(R (R Z4586 u42 42) u106 106)⟩,⟨⟨(R u65 Z843 65),Z6076,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2041,(R Z7310 u28 28),Z2041,Z2041⟩,Z3491,(R Z5125 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R Z6386 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2425,(R (R Z7750 u28 28) u108 108),Z2425,Z2425⟩,Z3735,(R Z5426 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5468 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1296 26),(R Z6456 u28 28),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u57 Z2512 57),(R (R (R Z7845 u104 104) u108 108) u119 119),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3824⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5630,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6738 u28 28),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u121 Z2952 121),(R Z4400 u93 93)⟩,⟨⟨Z575,(R Z5828 u117 117),Z575,Z575⟩,⟨Z1894,(R Z7022 u104 104),Z1894,Z1894⟩,(R Z3260 u128 128),Z4800⟩,⟨⟨Z922,Z6144,Z922,Z922⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7491 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3568,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1389,(R Z6544 u28 28),Z1389,Z1389⟩,(R Z2637 u52 52),Z3874⟩,⟨⟨(R u71 Z325 71),Z5700,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1712,Z6811,Z1712,Z1712⟩,(R u57 Z3019 57),Z4464⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z5984,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1931,(R Z7131 u28 28),Z1931,Z1931⟩,Z3353,(R (R (R Z4864 u42 42) u106 106) u117 117)⟩,⟨⟨Z1046,(R Z6232 u119 119),Z1046,Z1046⟩,⟨Z2308,(R Z7568 u28 28),Z2308,Z2308⟩,Z3614,Z5241⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5543 u42 42) u93 93) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1470 u30 30),(R Z6600 u119 119),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2722,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R u65 Z421 65),(R Z5739 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1788,(R Z6870 u108 108),Z1788,Z1788⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4558 u42 42) u106 106)⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80),Z6030,(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u78 78) u79 79) 80)⟩,⟨(R u7 Z1987 7),(R Z7205 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3424,(R Z5100 u84 84)⟩,⟨⟨Z1110,Z6350,Z1110,Z1110⟩,⟨(R u62 Z2356 62),(R (R Z7623 u104 104) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3665,Z5286⟩⟩,⟨⟨⟨Z164,(R (R Z5583 u93 93) u117 117),Z164,Z164⟩,⟨Z1574,(R Z6654 u104 104),Z1574,Z1574⟩,Z2836,Z4320⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5775 u42 42) u106 106) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1827,(R Z6955 u108 108),Z1827,Z1827⟩,(R u126 Z3199 126),Z4644⟩,⟨⟨(R u65 Z854 65),(R Z6084 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2055 u56 56),(R Z7333 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3503,(R Z5141 u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z6400 u119 119),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2430,(R (R (R Z7759 u28 28) u104 104) u108 108),Z2430,Z2430⟩,Z3753,(R (R Z5433 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5481,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,Z6468,Z1341,Z1341⟩,(R u121 Z2542 121),Z3837⟩,⟨⟨(R u14 Z267 14),(R Z5648 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1659,(R Z6744 u108 108),Z1659,Z1659⟩,(R u121 Z2956 121),(R Z4414 u93 93)⟩,⟨⟨(R u80 Z583 80),Z5837,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1899,Z7040,Z1899,Z1899⟩,Z3321,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z943,(R Z6168 u119 119),Z943,Z943⟩,⟨Z2261,(R Z7522 u28 28),Z2261,Z2261⟩,Z3574,Z5211⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5520 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1393,(R (R Z6552 u28 28) u104 104),Z1393,Z1393⟩,(R u116 Z2649 116),Z3878⟩,⟨⟨(R u71 Z332 71),(R (R Z5710 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1744,Z6823,Z1744,Z1744⟩,(R u57 Z3031 57),(R (R Z4476 u42 42) u106 106)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5998,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1957,(R (R Z7136 u28 28) u119 119),Z1957,Z1957⟩,Z3372,(R Z5058 u84 84)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6254 u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2318,(R Z7590 u28 28),Z2318,Z2318⟩,Z3619,Z5260⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1553,(R Z6610 u104 104),Z1553,Z1553⟩,Z2729,(R (R (R Z4150 u42 42) u84 84) u106 106)⟩,⟨⟨Z440,(R (R Z5761 u42 42) u106 106),Z440,Z440⟩,⟨(R u107 Z1793 107),Z6893,(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R (R Z3120 u108 108) u128 128),(R (R Z4566 u42 42) u106 106)⟩,⟨⟨(R u80 (R (R Z809 u72 72) u79 79) 80),Z6048,(R u80 (R (R Z809 u72 72) u79 79) 80),(R u80 (R (R Z809 u72 72) u79 79) 80)⟩,⟨(R u7 Z1995 7),(R Z7228 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3430,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨Z1119,Z6366,Z1119,Z1119⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7673 u104 104),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3691,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5606,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1597,(R Z6672 u119 119),Z1597,Z1597⟩,(R Z2850 u56 56),Z4340⟩,⟨⟨(R u107 Z523 107),(R (R Z5781 u42 42) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1836,(R Z6972 u28 28),Z1836,Z1836⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),Z4654⟩,⟨⟨(R u26 Z873 26),(R Z6100 u119 119),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z7356 u28 28),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,Z3517,(R (R (R Z5151 u42 42) u84 84) u106 106)⟩,⟨⟨(R u120 (R u88 Z1212 88) 120),(R Z6412 u28 28),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨(R u107 Z2438 107),Z7776,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3759,Z5442⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21438 ok21438)
