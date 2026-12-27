import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s20365 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981886979388538938) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 137998776188950) (lf 3154468903) (lf 3154468903)) (lf 57181383442500) (lf 125351439925259)) (node (node (lf 2214731785) (lf 8412724209487914467392) (lf 2214731785) (lf 2214731785)) (node (lf 106115288719541) (lf 138000521052208) (lf 106115288719541) (lf 106115288719541)) (lf 974931) (lf 9150404810258172526636)) (node (node (lf 18143888236565) (lf 8265123241897275113548) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 855765299369590804) (lf 55531042054213) (lf 55531042054213)) (lf 7919747134) (lf 9150404814656219037748)) (node (node (lf 125906229502117) (lf 1035947768177016922) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311307530437) (lf 12348932200) (lf 119311307530437) (lf 119311307530437)) (lf 3285391) (lf 8043645207327418089526))) (node (node (node (lf 4630585349) (lf 8412697184591615311930) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607917) (lf 16845176858) (lf 132504104607917) (lf 132504104607917)) (lf 61029808136231) (lf 8486322014807327686684)) (node (node (lf 46732801187861) (lf 14227767368) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581241) (lf 138001460822078) (lf 1581241) (lf 1581241)) (lf 2056403) (lf 1080958476085690412)) (node (node (lf 6375612447) (lf 14227947604) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 101166076461092) (lf 40136939708425) (lf 40136939708425)) (lf 3260675) (lf 1035926877187407924)) (node (node (lf 12416589991) (lf 1117018059967381604) (lf 12416589991) (lf 12416589991)) (node (lf 136354476007636) (lf 972885278631592004) (lf 136354476007636) (lf 136354476007636)) (lf 1008900880973791243) (lf 112162400469046))) (node (node (node (lf 319495) (lf 954868679756546112) (lf 319495) (lf 319495)) (node (lf 12550824099) (lf 134701180829732) (lf 12550824099) (lf 12550824099)) (lf 66528037642313) (lf 8486457122796149047324)) (node (node (lf 117110136348821) (lf 1026940568519524424) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738356244535) (lf 16845176926) (lf 35738356244535) (lf 35738356244535)) (lf 7986798647) (lf 11543593004)) (node (node (lf 15101075617) (lf 1080980466318524500) (lf 15101075617) (lf 15101075617)) (node (lf 42336164282380) (lf 972878685991010346) (lf 42336164282380) (lf 42336164282380)) (lf 3293455) (lf 9150539922645040398388)) (node (node (lf 58827831894059) (lf 138001058430984) (lf 58827831894059) (lf 58827831894059)) (lf 15101305045) (lf 12885426187) (lf 12214681654))) (node (node (node (lf 81000833945388945089052676) (lf 8412670166292385923136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307680295) (lf 1103478677137915946) (lf 34638307680295) (lf 34638307680295)) (lf 62129856929895) (lf 9150611967044938924060)) (node (node (lf 14563844233) (lf 131948912394312) (lf 14563844233) (lf 14563844233)) (node (lf 106115691389089) (lf 972852293282758664) (lf 106115691389089) (lf 106115691389089)) (lf 2056411) (lf 9150611975841031946284)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (node (lf 12470404363979179180050) (lf 972881985465417790) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3195179) (lf 9150611980239078457396)) (node (node (lf 26391299309580) (lf 1130496974353940492) (lf 26391299309580) (lf 26391299309580)) (lf 1153045214430691488) (lf 15033171979) (lf 9150611981338590085174)))) (node (node (node (node (lf 548883) (lf 1080966172667084858) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 137998776516630) (lf 7449468967) (lf 7449468967)) (lf 125909316706469) (lf 136347495776267)) (node (node (lf 1812111379) (lf 1035933474525855808) (lf 1812111379) (lf 1812111379)) (node (lf 12953526455) (lf 138000521347120) (lf 12953526455) (lf 12953526455)) (lf 679987) (lf 9150422824656682041388)) (node (node (lf 17594132414476) (lf 9150593979034708475980) (lf 17594132414476) (lf 17594132414476)) (node (lf 125908377182403) (lf 101165807435802) (lf 125908377182403) (lf 125908377182403)) (lf 17249018081) (lf 864790089333997620)) (node (node (lf 10846928735012479320070) (lf 1117012562409242714) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9002984002601856041108) (lf 104458571268158) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 774704900767711243) (lf 9150449851752004452406))) (node (node (node (lf 4630814725) (lf 9150566947541339553850) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 138001058627616) (lf 3691421747) (lf 3691421747)) (lf 135255434215590) (lf 864776895194464284)) (node (node (lf 14295408787) (lf 1035944469373550664) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 134703328591940) (lf 1531963) (lf 1531963)) (lf 1728691) (lf 116559775957036)) (node (node (lf 4228112407) (lf 8486484175180238897236) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745221) (lf 855774096536354852) (lf 57730333745221) (lf 57730333745221)) (lf 3178761) (lf 7822338320538517733428)) (node (node (lf 11879620745) (lf 9150666050922397696102) (lf 11879620745) (lf 11879620745)) (lf 50033349713947) (lf 12080021515) (lf 116560447045686))) (node (node (node (lf 9740205138888510980100) (lf 1026926274868215872) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 1130496976098770982) (lf 29140480991253) (lf 29140480991253)) (lf 58830516477995) (lf 125354795368476)) (node (node (lf 1252017190627065862) (lf 1026943867054456904) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4228341815) (lf 101164197134344) (lf 4228341815) (lf 4228341815)) (lf 136356019617974) (lf 8486484153190006341676)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (node (lf 15906480269) (lf 7231979454286396899370) (lf 15906480269) (lf 15906480269)) (lf 3277079) (lf 126455917625396)) (node (node (lf 90068884532267569981440010) (lf 137997836697608) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14832803997) (lf 981896874993221643) (lf 8412697182392592056374))) (node (node (node (lf 112711552966797) (lf 119859653066816) (lf 112711552966797) (lf 112711552966797)) (node (lf 531454995955236886) (lf 134701583482922) (lf 531454995955236886) (lf 531454995955236886)) (lf 7449960495) (lf 1116978477548781596)) (node (node (lf 828750302433935496) (lf 8043735291414593568844) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1153027620231119008) (lf 828750301761896460) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2056413) (lf 1080958476085968940)) (node (node (lf 10773132750418740527108) (lf 136354877866086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698569923) (lf 107764488126532) (lf 14698569923) (lf 14698569923)) (lf 3211569) (lf 9150666023434607001652)) (node (node (lf 97318390292621) (lf 1130507969470382092) (lf 97318390292621) (lf 97318390292621)) (lf 7181492323) (lf 16643981323) (lf 1080963973644107830)))) (node (node (node (node (lf 1335429) (lf 8412670162993851039802) (lf 1335429) (lf 1335429)) (node (lf 62126769446957) (lf 138000118136858) (lf 62126769446957) (lf 62126769446957)) (lf 9003074083391570215076) (lf 9150359765465805717532)) (node (node (lf 5570256915) (lf 1116998268758081600) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 16845832286) (lf 16711622839) (lf 16711622839)) (lf 2007267) (lf 864785693569187884)) (node (node (lf 121506840682637) (lf 8855473095452583051340) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182341) (lf 104459913379866) (lf 125908377182341) (lf 125908377182341)) (lf 17248821441) (lf 864790091615698996)) (node (node (lf 12282290339) (lf 8855473106447699329120) (lf 12282290339) (lf 12282290339)) (node (lf 53332287332425) (lf 104460584566846) (lf 53332287332425) (lf 53332287332425)) (lf 918820090991050763) (lf 981884780365283382))) (node (node (node (lf 10000375941) (lf 8855464078357723643962) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 137999447474208) (lf 3959873587) (lf 3959873587)) (lf 66527500755045) (lf 954848888547246108)) (node (node (lf 10537312389) (lf 14630469704) (lf 10537312389) (lf 10537312389)) (node (lf 34088820228122) (lf 16442523718) (lf 34088820228122) (lf 34088820228122)) (lf 2007253) (lf 8486457131592242069548)) (node (node (lf 35736342749213) (lf 8486511196778003169364) (lf 35736342749213) (lf 35736342749213)) (node (lf 50032947060803) (lf 101166210678822) (lf 50032947060803) (lf 50032947060803)) (lf 3326217) (lf 8855355988668131672116)) (node (node (lf 101166882275492) (lf 1103463281693196296) (lf 101166882275492) (lf 101166882275492)) (lf 50033282596890) (lf 1116991671687872519) (lf 8486457137089800208438))) (node (node (node (lf 106507) (lf 112163071557696) (lf 106507) (lf 106507)) (node (lf 3557064724) (lf 1103489671985922086) (lf 3557064724) (lf 3557064724)) (lf 58830449360938) (lf 136349911810076)) (node (node (lf 10805764233) (lf 1117015860944044104) (lf 10805764233) (lf 10805764233)) (node (lf 12886466742) (lf 7231979435594699227144) (lf 12886466742) (lf 12886466742)) (lf 8121139304) (lf 8412724198492798189612)) (node (node (lf 11208532131) (lf 136354072559706) (lf 11208532131) (lf 11208532131)) (node (lf 1974477) (lf 855777395071238186) (lf 1974477) (lf 1974477)) (lf 3178785) (lf 8265123228703135580212)) (node (node (lf 12483657899) (lf 137997836943368) (lf 12483657899) (lf 12483657899)) (lf 1576312652513886238) (lf 1080976068271767563) (lf 9150566945342316298294))) (node (node (node (lf 918828892453707908) (lf 12885770304) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642742935) (lf 138000118562858) (lf 105015642742935) (lf 105015642742935)) (lf 7584202856) (lf 7084369473998944649260)) (node (node (lf 972878685320413320) (lf 9150539935839179931724) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5033746499) (lf 101164465848332) (lf 5033746499) (lf 5033746499)) (lf 2007277) (lf 7527091336166825705524)) (node (node (lf 125905692565667) (lf 8486511200076538052698) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933972369477) (lf 118759604551750) (lf 48933972369477) (lf 48933972369477)) (lf 3227975) (lf 8043618185729653817398)) (node (node (lf 1062946280693907620) (lf 134699570495500) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 15369789635) (lf 1080983764853276683) (lf 7822284280641524072506)))) (node (node (node (node (lf 1597603) (lf 119859250413626) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795126800) (lf 138001863180314) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 61029942616103) (lf 9150395794262824747036)) (node (node (lf 945853788350218387) (lf 1008918473160097864) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 136902151184565) (lf 1130511271360757822) (lf 136902151184565) (lf 136902151184565)) (lf 2023651) (lf 11543314476)) (node (node (lf 120956816359564) (lf 119860995244116) (lf 120956816359564) (lf 120956816359564)) (node (lf 1026937276964839556) (lf 101165808025632) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 3195139) (lf 12080185396)) (node (node (lf 126456052375714) (lf 1035953265735155812) (lf 126456052375714) (lf 126456052375714)) (node (lf 136904298930389) (lf 104460987383870) (lf 136904298930389) (lf 136904298930389)) (lf 1026906483658555403) (lf 100062672257078))) (node (node (node (lf 13221666949) (lf 9150620990736868098106) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 1103475378200330276) (lf 12148170899) (lf 12148170899)) (lf 66527500755017) (lf 1035913683047874588)) (node (node (lf 14295408773) (lf 868424) (lf 14295408773) (lf 14295408773)) (node (lf 137451705688242) (lf 16845094986) (lf 137451705688242) (lf 137451705688242)) (lf 8121147495) (lf 119858310889516)) (node (node (lf 10625612834976808796176) (lf 1026937270387376212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175328519691862294538) (lf 855775195645329446) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3162383) (lf 8265096207105371308084)) (node (node (lf 101166882259080) (lf 1103475376321282056) (lf 101166882259080) (lf 101166882259080)) (lf 15101305051) (lf 102261695397895) (lf 119858981978166))) (node (node (node (lf 1155085) (lf 9150503900445091135552) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 137999850127398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906676941) (lf 9150566931048665137180)) (node (node (lf 14564139159) (lf 1117018059967332424) (lf 14564139159) (lf 14564139159)) (node (lf 4362584112) (lf 7969876220142187741192) (lf 4362584112) (lf 4362584112)) (lf 1153058410315284664) (lf 9150593961442522431532)) (node (node (lf 11476983971) (lf 131956428636256) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 101166881767472) (lf 1728595) (lf 1728595)) (lf 3211559) (lf 8855446060660679245876)) (node (node (lf 26941055131685) (lf 1130491476795719692) (lf 26941055131685) (lf 26941055131685)) (lf 53332622901280) (lf 1026937269984591883) (lf 9150593966940080570422))) (node (node (node (lf 9961448981879765155846) (lf 8486484164185122619456) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 9076653869361651925142) (lf 138001058758704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16175177905) (lf 8264961094718503436332)) (node (node (lf 85231410240267290920763402) (lf 126457528238156) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 855760902396821516) (lf 1613893) (lf 1613893)) (lf 7986864191) (lf 8264961099116549947444)) (node (node (lf 15369347237) (lf 8486529214475047567450) (lf 15369347237) (lf 15369347237)) (node (lf 48384216547396) (lf 118759604682840) (lf 48384216547396) (lf 48384216547396)) (lf 3342675) (lf 9150422830154240180278)) (node (node (lf 3288719403) (lf 137998775828502) (lf 3288719403) (lf 3288719403)) (lf 1876069) (lf 123152416636939) (lf 864793390150582330))))) (node (node (node (node (node (lf 286725) (lf 1008908577555415098) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 137998776221718) (lf 4228243499) (lf 4228243499)) (lf 57181383442468) (lf 1080989262411497483)) (node (node (lf 3288473609) (lf 9150593972437638709312) (lf 3288473609) (lf 3288473609)) (node (lf 12416639157) (lf 138000521216048) (lf 12416639157) (lf 12416639157)) (lf 974899) (lf 837764093523214380)) (node (node (lf 18143888236557) (lf 9150566957436944203852) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 101165136855062) (lf 55531042086981) (lf 55531042086981)) (lf 7919616062) (lf 837768491569725492)) (node (node (lf 125905692565637) (lf 8855473103149164445786) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311307415701) (lf 7969876249829001691198) (lf 119311307415701) (lf 119311307415701)) (lf 3252619) (lf 8412580088802280210486))) (node (node (node (lf 1409392645) (lf 8486484160886587736122) (lf 1409392645) (lf 1409392645)) (node (lf 16174817457) (lf 16845226010) (lf 16174817457) (lf 16174817457)) (lf 16510673122) (lf 9150404801462079504412)) (node (node (lf 46732801122309) (lf 981901273039798344) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711688377) (lf 138001460871230) (lf 16711688377) (lf 16711688377)) (lf 2056371) (lf 1116987273641525292)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745223) (lf 101166076510244) (lf 57730333745223) (lf 57730333745223)) (lf 3293443) (lf 98963160629300)) (node (node (lf 11879637129) (lf 9150666049822886068324) (lf 11879637129) (lf 11879637129)) (node (lf 1794139) (lf 107759522349124) (lf 1794139) (lf 1794139)) (lf 94565113888779) (lf 8265060179407863906358))) (node (node (node (lf 581639) (lf 12885491776) (lf 581639) (lf 581639)) (node (lf 12550824083) (lf 137999715745828) (lf 12550824083) (lf 12550824083)) (lf 13282196226605860028488) (lf 9150539909450900865052)) (node (node (lf 117110136283269) (lf 1035947767908483144) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592315) (lf 16845226078) (lf 4362592315) (lf 4362592315)) (lf 16712130791) (lf 131952938975276)) (node (node (lf 123158188531868) (lf 1117009263874359380) (lf 123158188531868) (lf 123158188531868)) (node (lf 5167939596) (lf 101166479032362) (lf 5167939596) (lf 5167939596)) (lf 3162391) (lf 119858847760436)) (node (node (lf 58827831861283) (lf 1103489669972656136) (lf 58827831861283) (lf 58827831861283)) (lf 15101305037) (lf 981890277923356683) (lf 131953610063926))) (node (node (node (lf 81000834017446539126980612) (lf 8486457142587358347328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 1130500274902138922) (lf 34638307581975) (lf 34638307581975)) (lf 7584211051) (lf 1035913683316555804)) (node (node (lf 14564139157) (lf 136347495776328) (lf 14564139157) (lf 14564139157)) (node (lf 106115691323553) (lf 828743704692031500) (lf 106115691323553) (lf 106115691323553)) (lf 2056379) (lf 1035922479409578028)) (node (node (lf 29140078338083) (lf 136354743648356) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698586323) (lf 104465953439806) (lf 14698586323) (lf 14698586323)) (lf 3244331) (lf 8855473082258443518004)) (node (node (lf 24741830492172) (lf 1103478675124649996) (lf 24741830492172) (lf 24741830492172)) (lf 1859683) (lf 15435874315) (lf 1035927976967716918)))) (node (node (node (node (lf 548899) (lf 1116994970222919738) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 137999446966298) (lf 7449600047) (lf 7449600047)) (lf 1099008066820260036) (lf 1117024657037197323)) (node (node (lf 5570207763) (lf 8855473088855513284672) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 16443179078) (lf 12953526455) (lf 12953526455)) (lf 64877763379250) (lf 864785691287486508)) (node (node (lf 15944663597068) (lf 8486529206778466173004) (lf 15944663597068) (lf 15944663597068)) (node (lf 125908377247941) (lf 93463454760986) (lf 125908377247941) (lf 125908377247941)) (lf 17249018049) (lf 7527136372163099492404)) (node (node (lf 10847144907794593103878) (lf 9150666044325327929434) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9003002017000365523092) (lf 972881979022819390) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 810733698323546123) (lf 918834384642572342))) (node (node (node (lf 9463472261) (lf 8412724206189379584058) (lf 9463472261) (lf 9463472261)) (node (lf 3959857203) (lf 1130507970812559392) (lf 3959857203) (lf 3959857203)) (lf 16510673062) (lf 105563585773596)) (node (node (lf 99516339626131) (lf 116555346772040) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 138001863524420) (lf 34638576050203) (lf 34638576050203)) (lf 9224480056518695862450) (lf 8043735273822407524396)) (node (node (lf 6375596055) (lf 981901274113589332) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 101166210400294) (lf 48933166948361) (lf 48933166948361)) (lf 3211529) (lf 8043699249423435006004)) (node (node (lf 12416491657) (lf 1117024657037197418) (lf 12416491657) (lf 12416491657)) (lf 51683154083914) (lf 1026919677798285323) (lf 8043735279319965663286))) (node (node (node (lf 9740205138888510980100) (lf 1035933474257174592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557179428) (lf 1130500274633703462) (lf 3557179428) (lf 3557179428)) (lf 60480320979018) (lf 126454307012636)) (node (node (lf 12282159251) (lf 1035951066443415624) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 972878683709308936) (lf 106115691405495) (lf 106115691405495)) (lf 2039929) (lf 981879283881033772)) (node (node (lf 2886000675) (lf 126458467762266) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 855777392386883626) (lf 121509793800333) (lf 121509793800333)) (lf 3195163) (lf 12080463924)) (node (node (lf 102815948431523) (lf 1103500665089097736) (lf 102815948431523) (lf 102815948431523)) (lf 14832738461) (lf 1008918473160097803) (lf 8486484158687564480566))) (node (node (node (lf 94568470126724) (lf 123158187999296) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015777091751) (lf 138000118366250) (lf 105015777091751) (lf 105015777091751)) (lf 7449927727) (lf 9150666010240467468316)) (node (node (lf 972878685320429716) (lf 8265096220299510841420) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1153027619828400288) (lf 765688907433328652) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 2105589) (lf 1116987273641803820)) (node (node (lf 11611185315) (lf 16107044970) (lf 11611185315) (lf 11611185315)) (node (lf 14698569875) (lf 107764488159300) (lf 14698569875) (lf 14698569875)) (lf 3244337) (lf 837769591081353270)) (node (node (lf 95119232770189) (lf 134699570216972) (lf 95119232770189) (lf 95119232770189)) (lf 7181459523) (lf 1008926169741606919) (lf 1116992771199942710)))) (node (node (node (node (lf 1597573) (lf 8486457139288823463994) (lf 1597573) (lf 1597573)) (node (lf 62125695672337) (lf 138000520839194) (lf 62125695672337) (lf 62125695672337)) (lf 1099008066820014244) (lf 810733699665920028)) (node (node (lf 10134659219) (lf 9150666030031676768320) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 16443179112) (lf 16711622839) (lf 16711622839)) (lf 2007251) (lf 8855301941074556616748)) (node (node (lf 87971467526284) (lf 9150621000632472748108) (lf 87971467526284) (lf 87971467526284)) (node (lf 1026937276964839618) (lf 118753564753946) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1157561459784024256) (lf 9150449850652492824628)) (node (node (lf 15503515811) (lf 9150621011627589025888) (lf 15503515811) (lf 15503515811)) (node (lf 66526963769429) (lf 972881979425620030) (lf 66526963769429) (lf 66526963769429)) (lf 10469212171) (lf 1008906378532159542))) (node (node (node (lf 11074117765) (lf 9150611983537613340730) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 134700912672800) (lf 12282405043) (lf 12282405043)) (lf 57731273498697) (lf 10469572636)) (node (node (lf 12147990677) (lf 15033172040) (lf 12147990677) (lf 12147990677)) (node (lf 32438948806682) (lf 16845176902) (lf 32438948806682) (lf 32438948806682)) (lf 2007221) (lf 954857686116761644)) (node (node (lf 35736342732817) (lf 1008922871877861460) (lf 35736342732817) (lf 35736342732817)) (node (lf 58829040083011) (lf 101166210727974) (lf 58829040083011) (lf 58829040083011)) (lf 3178765) (lf 9150503893848021368884)) (node (node (lf 96768164659336) (lf 137997836304392) (lf 96768164659336) (lf 96768164659336)) (lf 137453719216338) (lf 1116991671687872523) (lf 954863183674900534))) (node (node (node (lf 221195) (lf 8043699256020504772672) (lf 221195) (lf 221195)) (node (lf 99517816152213) (lf 134701315047462) (lf 99517816152213) (lf 99517816152213)) (lf 16175177957) (lf 8265123215508996046876)) (node (node (lf 12416458903) (lf 1035953265466703944) (lf 12416458903) (lf 12416458903)) (node (lf 12819316918) (lf 855758702299824136) (lf 12819316918) (lf 12819316918)) (lf 8121139288) (lf 8486511174787770613804)) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (node (lf 1974497) (lf 972870984309342250) (lf 1974497) (lf 1974497)) (lf 3178789) (lf 9150566944242804670516)) (node (node (lf 102266125508770) (lf 134699302109192) (lf 102266125508770) (lf 102266125508770)) (lf 1843297) (lf 1117004865827602443) (lf 8412724203990356328502))) (node (node (node (lf 139275) (lf 131954281152576) (lf 139275) (lf 139275)) (node (lf 135802505322663) (lf 134701583761450) (lf 135802505322663) (lf 135802505322663)) (lf 62129789796400) (lf 819749695013699628)) (node (node (lf 50029725442067) (lf 119860458373196) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 101164465897484) (lf 14161584323) (lf 14161584323)) (lf 2007261) (lf 7822239241346715402292)) (node (node (lf 125906229436579) (lf 1008926170412744794) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933972369429) (lf 12348801094) (lf 48933972369429) (lf 48933972369429)) (lf 3293511) (lf 8412553067204515938358)) (node (node (lf 1062946280693907596) (lf 137998105427980) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15369789603) (lf 1117012562409111559) (lf 105565599039546)))) (node (node (node (node (lf 106663500726404) (lf 123157785346106) (lf 106663500726404) (lf 106663500726404)) (node (lf 11216124835161333678096) (lf 16844898330) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 57731273252903) (lf 819740898920677404)) (node (node (lf 1220629) (lf 1026932871938015304) (lf 1220629) (lf 1220629)) (node (lf 1515701) (lf 138001460543550) (lf 1515701) (lf 1515701)) (lf 2023635) (lf 981879282807144492)) (node (node (lf 990879889489035404) (lf 123159530176596) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736542807803314182) (lf 101165808074784) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3219847) (lf 981883680853655604)) (node (node (lf 11879637157) (lf 8855473108646722584676) (lf 11879637157) (lf 11879637157)) (node (lf 15101272277) (lf 104460987465790) (lf 15101272277) (lf 15101272277)) (lf 85769020735499) (lf 1080963973643829302))) (node (node (node (lf 13221798021) (lf 1080966172667363386) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 1103478676735262756) (lf 12550856883) (lf 12550856883)) (lf 66528037642341) (lf 1080949679992668188)) (node (node (lf 14295670933) (lf 16107044936) (lf 14295670933) (lf 14295670933)) (node (lf 137451705688234) (lf 16845176906) (lf 137451705688234) (lf 137451705688234)) (lf 8121147447) (lf 123156845821996)) (node (node (lf 12953329821) (lf 9150611997831264501844) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 855775196047982630) (lf 1679437) (lf 1679437)) (lf 3211535) (lf 8486457135990288580660)) (node (node (lf 1400875) (lf 1130496974085505032) (lf 1400875) (lf 1400875)) (lf 14832853205) (lf 102261695397899) (lf 123157516910646))) (node (node (node (lf 42334217707533) (lf 116561118134336) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098977826827436180) (lf 134701315325990) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15906676909) (lf 8486511165991677591580)) (node (node (lf 10805747849) (lf 126450951569480) (lf 10805747849) (lf 10805747849)) (node (lf 4362584096) (lf 882780300735184904) (lf 4362584096) (lf 4362584096)) (lf 9445854497302812229816) (lf 8486529189186280128556)) (node (node (lf 12013887651) (lf 136354475212896) (lf 12013887651) (lf 12013887651)) (node (lf 6107603027) (lf 101166881816624) (lf 6107603027) (lf 6107603027)) (lf 3227943) (lf 9150593965840568942644)) (node (node (lf 26941055131661) (lf 1103472078054785036) (lf 26941055131661) (lf 26941055131661)) (lf 6510329888) (lf 1080980466318344203) (lf 8486529194683838267446))) (node (node (node (lf 1140957193) (lf 981890278997311552) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 1130507971886301232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 17248952497) (lf 8486322023603420708908)) (node (node (lf 85232590957989897477251082) (lf 13691076684) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412128323) (lf 101165002080276) (lf 46734412128323) (lf 46734412128323)) (lf 7986733119) (lf 8486322028001467220020)) (node (node (lf 12148056197) (lf 1026940568922259546) (lf 12148056197) (lf 12148056197)) (node (lf 48384216547348) (lf 118759604731992) (lf 48384216547348) (lf 48384216547348)) (lf 3277151) (lf 864791188845625398)) (node (node (lf 3288719399) (lf 1130491477466808342) (lf 3288719399) (lf 3288719399)) (lf 57731139264581) (lf 1080987063388209163) (lf 9150449853951027707962))))) (node (node (node (node (node (lf 548869) (lf 1026922976333332538) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 137998776385558) (lf 7449468971) (lf 7449468971)) (lf 55531914428452) (lf 1117018059967332363)) (node (node (lf 3288604689) (lf 1026926275271098432) (lf 3288604689) (lf 3288604689)) (node (lf 12416639157) (lf 134701986414640) (lf 12416639157) (lf 12416639157)) (lf 811091) (lf 8486340038001930223660)) (node (node (lf 15944730714125) (lf 8486511192379956658252) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 101165136986134) (lf 117111747289283) (lf 117111747289283)) (lf 7382745150) (lf 837768493851426868)) (node (node (lf 8412526040113556504708) (lf 9150621008329054142554) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9003002018649834406084) (lf 882809986878046270) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3187075) (lf 8486367065097252634678))) (node (node (node (lf 2483134469) (lf 981886980462428218) (lf 2483134469) (lf 2483134469)) (node (lf 131954281685164) (lf 1130496975696117792) (lf 131954281685164) (lf 131954281685164)) (lf 135255434215590) (lf 837755297430192156)) (node (node (lf 10537312403) (lf 1008922871206674504) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 134703328313412) (lf 16711688377) (lf 16711688377)) (lf 1859795) (lf 112161729380396)) (node (node (lf 4228112411) (lf 136353669906516) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 7231979450987862016036) (lf 48933166964745) (lf 48933166964745)) (lf 3318163) (lf 1080962874132201524)) (node (node (lf 12416508041) (lf 1080990361923174502) (lf 12416508041) (lf 12416508041)) (node (lf 52232909905995) (lf 118754235842630) (lf 52232909905995) (lf 52232909905995)) (lf 1116987273641295879) (lf 8486421108292781178934))) (node (node (node (lf 1122313) (lf 981890277923422272) (lf 1122313) (lf 1122313)) (node (lf 6863008549520194945170) (lf 134701181108260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 61030076801099) (lf 119857237147676)) (node (node (lf 7822230220957683957892) (lf 1080983764853276744) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592311) (lf 16442572904) (lf 4362592311) (lf 4362592311)) (lf 16712130743) (lf 136350985551916)) (node (node (lf 1335331) (lf 9150666041026793046100) (lf 1335331) (lf 1335331)) (node (lf 15906480325) (lf 101166479114282) (lf 15906480325) (lf 15906480325)) (lf 3211543) (lf 123157382692916)) (node (node (lf 90067113590792198824411146) (lf 134699301781512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101304989) (lf 105560230330379) (lf 136351656640566))) (node (node (node (lf 95118293049477) (lf 954868681233039424) (lf 95118293049477) (lf 95118293049477)) (node (lf 531458844581576742) (lf 138001058709546) (lf 531458844581576742) (lf 531458844581576742)) (lf 7584211047) (lf 8855473069064303984668)) (node (node (lf 14563942537) (lf 1117024657037197384) (lf 14563942537) (lf 14563942537)) (node (lf 869299194036617376) (lf 101164465209356) (lf 869299194036617376) (lf 869299194036617376)) (lf 2105595) (lf 8855473077860397006892)) (node (node (lf 55528357404707) (lf 15435907174) (lf 55528357404707) (lf 55528357404707)) (node (lf 14295916739) (lf 104465953521726) (lf 14295916739) (lf 14295916739)) (lf 3309867) (lf 9150620987438333214772)) (node (node (lf 26391299260428) (lf 1130500272888872972) (lf 26391299260428) (lf 26391299260428)) (lf 6913040483) (lf 868363) (lf 8855473083357955145782)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150503897146556252218) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 137999715434522) (lf 1450033) (lf 1450033)) (lf 1099008066820260004) (lf 774704902646890524)) (node (node (lf 1812127763) (lf 9150620994035402981440) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 16845832262) (lf 136902151184567) (lf 136902151184567)) (lf 2023669) (lf 105564659515436)) (node (node (lf 17594132365324) (lf 9150611993433217990732) (lf 17594132365324) (lf 17594132365324)) (node (lf 117111747289221) (lf 107764488110106) (lf 117111747289221) (lf 117111747289221)) (lf 17248952545) (lf 105565196386356)) (node (node (lf 10847144912193109417990) (lf 1026943867457142880) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9003002018649834291348) (lf 104460584534078) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 819740897712504843) (lf 954863182198407222))) (node (node (node (lf 11074084997) (lf 9150593969139103825978) (lf 11074084997) (lf 11074084997)) (node (lf 3557187619) (lf 1103489671583268896) (lf 3557187619) (lf 3557187619)) (lf 135255434215590) (lf 8043645193033766928412)) (node (node (lf 117108525670547) (lf 1080980466318344264) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820293674) (lf 134704670638150) (lf 34088820293674) (lf 34088820293674)) (lf 2040053) (lf 8265096202707324796972)) (node (node (lf 6375858207) (lf 8855419056655101018196) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 972878685722574886) (lf 57729259970569) (lf 57729259970569)) (lf 3227913) (lf 8265060178308352278580)) (node (node (lf 12416589961) (lf 1103458883646619656) (lf 12416589961) (lf 12416589961)) (lf 51683154083866) (lf 98963160465419) (lf 8265096208204882935862))) (node (node (node (lf 1188989885118226438) (lf 1080969471201968192) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3557179412) (lf 138001058676774) (lf 3557179412) (lf 3557179412)) (lf 60480320978986) (lf 10469851164)) (node (node (lf 12215050386) (lf 123152416637000) (lf 12215050386) (lf 12215050386)) (node (lf 105565935583414) (lf 101164197412872) (lf 105565935583414) (lf 105565935583414)) (lf 66528440295513) (lf 8855419034664868462636)) (node (node (lf 3422904355) (lf 14630600794) (lf 3422904355) (lf 3422904355)) (node (lf 1062970472097415308) (lf 7969849217236121141290) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3244315) (lf 131953475846196)) (node (node (lf 102266125508770) (lf 137997836861448) (lf 102266125508770) (lf 102266125508770)) (lf 6510338139) (lf 1026932871938015243) (lf 981884781439172662))) (node (node (node (lf 112160656171140) (lf 125357211287616) (lf 112160656171140) (lf 112160656171140)) (node (lf 105015777091735) (lf 138000118399018) (lf 105015777091735) (lf 105015777091735)) (lf 1974385) (lf 8855247897879028072492)) (node (node (lf 972878684649324680) (lf 8486457149184428113996) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1597507) (lf 101164465569804) (lf 1597507) (lf 1597507)) (lf 2105581) (lf 9150666019036560490540)) (node (node (lf 12148056227) (lf 16643981418) (lf 12148056227) (lf 12148056227)) (node (lf 981901281160872082) (lf 107764488323140) (lf 981901281160872082) (lf 981901281160872082)) (lf 3350935) (lf 7822257256844736544822)) (node (node (lf 97318390243469) (lf 137998105133068) (lf 97318390243469) (lf 97318390243469)) (lf 7181459491) (lf 1008926169741606923) (lf 9150666024534118629430)))) (node (node (node (node (lf 1335443) (lf 8855392020763685584954) (lf 1335443) (lf 1335443)) (node (lf 62126769446929) (lf 16845832218) (lf 62126769446929) (lf 62126769446929)) (lf 1892455) (lf 8043591149838238384156)) (node (node (lf 14161191059) (lf 954875276826345544) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 16443179118) (lf 12953526453) (lf 12953526453)) (lf 2007219) (lf 9150449846254446313516)) (node (node (lf 120957017759892) (lf 1117004865827848268) (lf 120957017759892) (lf 120957017759892)) (node (lf 954875284410613892) (lf 101165807747104) (lf 954875284410613892) (lf 954875284410613892)) (lf 3162371) (lf 918833285130944564)) (node (node (lf 15503646887) (lf 1080987063388291168) (lf 15503646887) (lf 15503646887)) (node (lf 66526426865737) (lf 972881980499361854) (lf 66526426865737) (lf 66526426865737)) (lf 981870486713761803) (lf 1026920777310076982))) (node (node (node (lf 13221601413) (lf 1035930175990972474) (lf 13221601413) (lf 13221601413)) (node (lf 12550840499) (lf 137999447605280) (lf 12550840499) (lf 12550840499)) (lf 66528037642343) (lf 1008892084880998428)) (node (node (lf 14295474325) (lf 15301640264) (lf 14295474325) (lf 14295474325)) (node (lf 105015911276715) (lf 16442572870) (lf 105015911276715) (lf 105015911276715)) (lf 2023543) (lf 8855392013067104190508)) (node (node (lf 53330676293661) (lf 9150593983432754987092) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 7231979452087373643814) (lf 58829979623499) (lf 58829979623499)) (lf 3195149) (lf 116560312827956)) (node (node (lf 101166211170440) (lf 1103472077786349576) (lf 101166211170440) (lf 101166211170440)) (lf 16779018459) (lf 1008906378532012043) (lf 8855392018564662329398))) (node (node (node (lf 352267) (lf 8265060184905422045248) (lf 352267) (lf 352267)) (node (lf 1098979476296319140) (lf 137999849930790) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16175177933) (lf 8486484144393913319452)) (node (node (lf 14563942551) (lf 125351439925320) (lf 14563942551) (lf 14563942551)) (node (lf 1581121) (lf 855758703373565960) (lf 1581121) (lf 1581121)) (lf 141303956054201) (lf 1008900881645305900)) (node (node (lf 12013838499) (lf 126458870415456) (lf 12013838499) (lf 12013838499)) (node (lf 16175079629) (lf 101166881488944) (lf 16175079629) (lf 16175079629)) (lf 3195173) (lf 8486511179185817124916)) (node (node (lf 12483649698) (lf 137997836992520) (lf 12483649698) (lf 12483649698)) (lf 53332690018337) (lf 14227767307) (lf 1008906379203444790))) (node (node (node (lf 253969) (lf 136352327729216) (lf 253969) (lf 253969)) (node (lf 7010591510958326464662) (lf 138000118693930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7584202800) (lf 100067101294636)) (node (node (lf 50031738724379) (lf 123158993305676) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 7231979437793722482700) (lf 15235326147) (lf 15235326147)) (lf 1941725) (lf 100067638165556)) (node (node (lf 12148121765) (lf 8855446081551400173658) (lf 12148121765) (lf 12148121765)) (node (lf 46734814781461) (lf 12348883014) (lf 46734814781461) (lf 46734814781461)) (lf 3342663) (lf 8486340043499488362550)) (node (node (lf 1062944631225090188) (lf 1103489670777962516) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15504007363) (lf 1117012562409111563) (lf 8412580091001303466042)))) (node (node (node (node (lf 872488965) (lf 126456320278586) (lf 872488965) (lf 872488965)) (node (lf 12953460909) (lf 16844931098) (lf 12953460909) (lf 12953460909)) (lf 61029808365607) (lf 100066027552796)) (node (node (lf 29139004465171) (lf 1035940071326974024) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622837) (lf 138001460576318) (lf 16711622837) (lf 16711622837)) (lf 2023603) (lf 1008900880974020652)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964805) (lf 765702102915039268) (lf 48933166964805) (lf 48933166964805)) (lf 3227907) (lf 1008905279020531764)) (node (node (lf 12416508069) (lf 9150621013826612281444) (lf 12416508069) (lf 12416508069)) (node (lf 16711885013) (lf 972885277557702724) (lf 16711885013) (lf 16711885013)) (lf 1080949679992307723) (lf 1116992771199664182))) (node (node (node (lf 73735) (lf 1116994970223198266) (lf 73735) (lf 73735)) (node (lf 12282388643) (lf 138001058660388) (lf 12282388643) (lf 12282388643)) (lf 62129454227529) (lf 9150503880653881835548)) (node (node (lf 99516339626117) (lf 16643981384) (lf 99516339626117) (lf 99516339626117)) (node (lf 137451504287914) (lf 16845226058) (lf 137451504287914) (lf 137451504287914)) (lf 974951) (lf 125355869110316)) (node (node (lf 15100813469) (lf 1035944469642133588) (lf 15100813469) (lf 15100813469)) (node (lf 5167988804) (lf 972868785286086694) (lf 5167988804) (lf 5167988804)) (lf 3244303) (lf 954862084163272756)) (node (node (lf 32438747504683) (lf 1130500272620437512) (lf 32438747504683) (lf 32438747504683)) (lf 14832853197) (lf 1116994970222804999) (lf 125356540198966))) (node (node (node (lf 42334217805837) (lf 8043735284817523802176) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098979476296204436) (lf 134701315375142) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15906480301) (lf 9150593952646429409308)) (node (node (lf 12416458901) (lf 1080990361923141704) (lf 12416458901) (lf 12416458901)) (node (lf 4362469408) (lf 972852292208869384) (lf 4362469408) (lf 4362469408)) (lf 1121531563521802424) (lf 1026915280154820652)) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 5704933443) (lf 104465953243198) (lf 5704933443) (lf 5704933443)) (lf 3260711) (lf 8486529193584326639668)) (node (node (lf 24741897609229) (lf 1130494775330652172) (lf 24741897609229) (lf 24741897609229)) (lf 6510280736) (lf 1117009263874179083) (lf 1026920777712959542))) (node (node (node (lf 2214731789) (lf 8855419045659984740416) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 134701986136112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 140753663525040) (lf 819749697295401004)) (node (node (lf 85232590957989897410068490) (lf 131955086458956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 828750302298767380) (lf 46734412161093) (lf 46734412161093)) (lf 7449862207) (lf 819754095341912116)) (node (node (lf 15369412773) (lf 8855464095949909688410) (lf 15369412773) (lf 15369412773)) (node (lf 46734747664404) (lf 12348883038) (lf 46734747664404) (lf 46734747664404)) (lf 3318163) (lf 7822284278442500816950)) (node (node (lf 4228259887) (lf 1130496975025029142) (lf 4228259887) (lf 4228259887)) (lf 57731139264549) (lf 1117015860944044039) (lf 954865381221662778))))) (node (node (node (node (node (lf 286739) (lf 1035930175722291258) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 134700241584150) (lf 4228243495) (lf 4228243495)) (lf 57181383196708) (lf 131948912394251)) (node (node (lf 1543675923) (lf 9150611986836148224064) (lf 1543675923) (lf 1543675923)) (node (lf 136901614297269) (lf 138000521297968) (lf 136901614297269) (lf 136901614297269)) (lf 811059) (lf 837764095804915756)) (node (node (lf 18143888187405) (lf 8855446073854818779212) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 972859989193064470) (lf 125907840311491) (lf 125907840311491)) (lf 17249018097) (lf 9150422829054728552500)) (node (node (lf 1368103) (lf 1080983764853407834) (lf 1368103) (lf 1368103)) (node (lf 9003002018649834406036) (lf 882809987549134910) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3219847) (lf 864791191127326774))) (node (node (node (lf 2483200005) (lf 8855419042361449857082) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 1130500274231050272) (lf 1466419) (lf 1466419)) (lf 15503999142) (lf 9150422815860589019164)) (node (node (lf 12147925139) (lf 1026937269984591944) (lf 12147925139) (lf 12147925139)) (node (lf 2039993) (lf 1103500669115629636) (lf 2039993) (lf 2039993)) (lf 1859763) (lf 9150503889449974857772)) (node (node (lf 6375596059) (lf 8265123246295321624660) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 855774095462613028) (lf 57729259986953) (lf 57729259986953)) (lf 3326211) (lf 1116991671688036404)) (node (node (lf 12416589989) (lf 1117019159479009382) (lf 12416589989) (lf 12416589989)) (lf 52232909840411) (lf 1116987273641295883) (lf 9150503894947532996662))) (node (node (node (lf 1188959098322862084) (lf 1008911876090298432) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1482805) (lf 137999716040740) (lf 1482805) (lf 1482805)) (lf 61030076604459) (lf 123155772080156)) (node (node (lf 10256632915856606773254) (lf 1117012562409111624) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592303) (lf 16845226088) (lf 4362592303) (lf 4362592303)) (lf 16577781943) (lf 8265123224305089069100)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (node (lf 13758931085) (lf 101166479163434) (lf 13758931085) (lf 13758931085)) (lf 3227927) (lf 125356405981236)) (node (node (lf 90068884478223274941366282) (lf 137997836664840) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14832804045) (lf 1080969471201902603) (lf 8265123229802647207990))) (node (node (node (lf 112710479093893) (lf 9150539929242110165056) (lf 112710479093893) (lf 112710479093893)) (node (lf 531458844581576726) (lf 1130507971483648042) (lf 531458844581576726) (lf 531458844581576726)) (lf 7449960551) (lf 9150620974244193681436)) (node (node (lf 14564139169) (lf 116561923440716) (lf 14564139169) (lf 14564139169)) (node (lf 1153027620231119024) (lf 76970780213260) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2056429) (lf 9150620983040286703660)) (node (node (lf 55528894341157) (lf 131956831289446) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916691) (lf 104465953570878) (lf 14295916691) (lf 14295916691)) (lf 3178801) (lf 1116991671688314932)) (node (node (lf 97318390292645) (lf 138001058463756) (lf 97318390292645) (lf 97318390292645)) (lf 7181475939) (lf 16643981319) (lf 9150620988537844842550)))) (node (node (node (node (lf 1204357) (lf 8265096210403906191418) (lf 1204357) (lf 1204357)) (node (lf 62126769446959) (lf 137999849668634) (lf 62126769446959) (lf 62126769446959)) (lf 1099004218327990436) (lf 8486276978811053899804)) (node (node (lf 3422773267) (lf 1080969471202246720) (lf 3422773267) (lf 3422773267)) (node (lf 1515703) (lf 16443179082) (lf 1515703) (lf 1515703)) (lf 2056437) (lf 8043645201829859950636)) (node (node (lf 88521223348365) (lf 1035940071595622476) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 12348801050) (lf 125907840311429) (lf 125907840311429)) (lf 17248952513) (lf 8412580087702768582708)) (node (node (lf 88859811120685952352403462) (lf 1035951066711900256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777753) (lf 104460987187262) (lf 1777753) (lf 1777753)) (lf 864776894657298443) (lf 12214403126))) (node (node (node (lf 13221568645) (lf 1026922976736215098) (lf 13221568645) (lf 13221568645)) (node (lf 3557187603) (lf 137999447310368) (lf 3557187603) (lf 3557187603)) (lf 62129454243941) (lf 9150449837458353291292)) (node (node (lf 117110136283283) (lf 1117009263874179144) (lf 117110136283283) (lf 117110136283283)) (node (lf 34088820293658) (lf 16845094982) (lf 34088820293658) (lf 34088820293658)) (lf 2007269) (lf 8412670155297269645356)) (node (node (lf 1318945) (lf 9150566961834990714964) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 101166210596902) (lf 57730333745161) (lf 57730333745161)) (lf 3293449) (lf 918833287144243252)) (node (node (lf 828759099600830600) (lf 1130480481410842632) (lf 828759099600830600) (lf 828759099600830600)) (lf 51683154018330) (lf 1080962874132037643) (lf 8412670160794827784246))) (node (node (node (lf 1122437) (lf 1116998268757803072) (lf 1122437) (lf 1122437)) (node (lf 29140413874196) (lf 1130507971215212582) (lf 29140413874196) (lf 29140413874196)) (lf 60480320782378) (lf 131951865233436)) (node (node (lf 10134659209) (lf 1080987063388209224) (lf 10134659209) (lf 10134659209)) (node (lf 12886466746) (lf 101164197462024) (lf 12886466746) (lf 12886466746)) (lf 66528373178456) (lf 9150566939844758159404)) (node (node (lf 6644129827) (lf 131956025983066) (lf 6644129827) (lf 6644129827)) (node (lf 1843405) (lf 855777394668585002) (lf 1843405) (lf 1843405)) (lf 3277083) (lf 136351522422836)) (node (node (lf 11544125602) (lf 134699302060040) (lf 11544125602) (lf 11544125602)) (lf 6510338079) (lf 112157300195339) (lf 8855419040162426601526))) (node (node (node (lf 112161729912964) (lf 126456722931776) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015642841239) (lf 1130522265135022122) (lf 105015642841239) (lf 105015642841239)) (lf 62129856913457) (lf 9150395803058917769260)) (node (node (lf 972878685320429704) (lf 8855392030659290234956) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5033730115) (lf 972878683977744396) (lf 5033730115) (lf 5033730115)) (lf 2105565) (lf 819754093060210740)) (node (node (lf 15369281699) (lf 136355548954736) (lf 15369281699) (lf 15369281699)) (node (lf 1744981) (lf 107764488405060) (lf 1744981) (lf 1744981)) (lf 3162439) (lf 102266795671606)) (node (node (lf 792728653582860428) (lf 137998105296908) (lf 792728653582860428) (lf 792728653582860428)) (lf 15504023779) (lf 1026940568519524363) (lf 864793387868880954)))) (node (node (node (node (lf 1597587) (lf 9150539925943575281722) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 138001460477978) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 61029942616135) (lf 8486313007608072929308)) (node (node (lf 12013723795) (lf 13690830920) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 16845832302) (lf 12953526453) (lf 12953526453)) (lf 2056439) (lf 954857684640268332)) (node (node (lf 120957017759884) (lf 9150666036628746534988) (lf 120957017759884) (lf 120957017759884)) (node (lf 1026937276495052932) (lf 972878685319921696) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3187075) (lf 954862082686779444)) (node (node (lf 127005875298467) (lf 1117015860944126048) (lf 127005875298467) (lf 127005875298467)) (node (lf 66526963769417) (lf 104460584730686) (lf 66526963769417) (lf 66526963769417)) (lf 1008892084880637963) (lf 1035927976699035702))) (node (node (node (lf 11074183301) (lf 8855473085556978401338) (lf 11074183301) (lf 11074183301)) (node (lf 12148170915) (lf 1130494776941264932) (lf 12148170915) (lf 12148170915)) (lf 62129454243913) (lf 1026906483658915868)) (node (node (lf 12147925125) (lf 15435874376) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372998078634) (lf 16845226054) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 991351) (lf 9150539918246993887276)) (node (node (lf 53330676293649) (lf 8486529211176512684116) (lf 53330676293649) (lf 53330676293649)) (node (lf 12175328511995280900106) (lf 855775193363628070) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 3244301) (lf 8043735278220454035508)) (node (node (lf 101166882275464) (lf 1103473177297993736) (lf 101166882275464) (lf 101166882275464)) (lf 16779010258) (lf 12482723851) (lf 9150539923744552026166))) (node (node (node (lf 614411) (lf 8486421113790339317824) (lf 614411) (lf 614411)) (node (lf 1098979476296319124) (lf 137999849963558) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16175177901) (lf 8855419025868775440412)) (node (node (lf 14563860617) (lf 1080989262411497544) (lf 14563860617) (lf 14563860617)) (node (lf 35738356162593) (lf 882780298453483528) (lf 35738356162593) (lf 35738356162593)) (lf 1153058410315284696) (lf 8855446056262632734764)) (node (node (lf 15235063971) (lf 15033253984) (lf 15235063971) (lf 15235063971)) (node (lf 16107962572) (lf 972878686393663536) (lf 16107962572) (lf 16107962572)) (lf 3162407) (lf 1008905279691817012)) (node (node (lf 1417261) (lf 137998104739852) (lf 1417261) (lf 1417261)) (lf 6510329944) (lf 981901273039798283) (lf 8855446061760190873654))) (node (node (node (lf 385055) (lf 8265123235300205346880) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 134702523875376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7584153648) (lf 8043600165833586163756)) (node (node (lf 50031738740763) (lf 125358016593996) (lf 50031738740763) (lf 50031738740763)) (node (lf 124258908405955) (lf 855760901323079692) (lf 124258908405955) (lf 124258908405955)) (lf 1153058959936815324) (lf 8043600170231632674868)) (node (node (lf 11611185285) (lf 9150593986731289870426) (lf 11611185285) (lf 11611185285)) (node (lf 48933972254741) (lf 12348932166) (lf 48933972254741) (lf 48933972254741)) (lf 3195211) (lf 837769593363054646)) (node (node (lf 1062946280693858444) (lf 137998642298900) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15504007331) (lf 1026943867054456843) (lf 8486367067296275890234)))) (node (node (node (node (lf 2483101701) (lf 136351925076026) (lf 2483101701) (lf 2483101701)) (node (lf 16174686381) (lf 16845094938) (lf 16174686381) (lf 16174686381)) (lf 65428391780391) (lf 8043600157037493141532)) (node (node (lf 46732801122323) (lf 1117004865827602504) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711622837) (lf 138001460740158) (lf 16711622837) (lf 16711622837)) (lf 2056419) (lf 1035922479140896812)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (node (lf 57729259987013) (lf 972878685588357156) (lf 57729259987013) (lf 57729259987013)) (lf 3252619) (lf 1026919677798449204)) (node (node (lf 11208532105) (lf 1080989262411546724) (lf 11208532105) (lf 11208532105)) (node (lf 16711950553) (lf 107759119417412) (lf 16711950553) (lf 16711950553)) (lf 1116978477548142603) (lf 7822338321638029361206))) (node (node (node (lf 188423) (lf 9150666026733141884986) (lf 188423) (lf 188423)) (node (lf 12282388627) (lf 1103489671851704356) (lf 12282388627) (lf 12282388627)) (lf 66527500738633) (lf 116558702215196)) (node (node (lf 117108525670533) (lf 1008926169741606984) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 134704670769240) (lf 1564735) (lf 1564735)) (lf 974903) (lf 126455380754476)) (node (node (lf 123708011454621) (lf 8855473099850629562452) (lf 123708011454621) (lf 123708011454621)) (node (lf 5167988748) (lf 855785095679164458) (lf 5167988748) (lf 5167988748)) (lf 3260687) (lf 8855392017465150701620)) (node (node (lf 58827831877675) (lf 134702523547656) (lf 58827831877675) (lf 58827831877675)) (lf 14832853149) (lf 1116994970222805003) (lf 126456051843126))) (node (node (node (lf 80999653353768227677749252) (lf 8265096213702441074752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 137999850258470) (lf 1499191) (lf 1499191)) (lf 1080994217999302828) (lf 8486529180390187106332)) (node (node (lf 14563942549) (lf 1117019159478976584) (lf 14563942549) (lf 14563942549)) (node (lf 106115691389105) (lf 74773770584072) (lf 106115691389105) (lf 106115691389105)) (lf 1153058410180837560) (lf 8855464070661142249516)) (node (node (lf 8338730055520019054755) (lf 15301689444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704933395) (lf 104465953275966) (lf 5704933395) (lf 5704933395)) (lf 3309863) (lf 8855464075059188760628)) (node (node (lf 26941055082509) (lf 1103475376589717516) (lf 26941055082509) (lf 26941055082509)) (lf 15101272225) (lf 14630469643) (lf 8855464076158700388406))) (node (node (node (lf 3288473613) (lf 9150566950839874437184) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 138000521019440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 974947) (lf 8855256905078282829868)) (node (node (lf 1286173) (lf 136353133035596) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 101165002768404) (lf 55530505183301) (lf 55530505183301)) (lf 7919747166) (lf 8855256909476329340980)) (node (node (lf 15369281669) (lf 9150612001129799385178) (lf 15369281669) (lf 15369281669)) (node (lf 48384216432660) (lf 12348932190) (lf 48384216432660) (lf 48384216432660)) (lf 3342697) (lf 105565330604086)) (node (node (lf 7449485359) (lf 138001058545686) (lf 7449485359) (lf 7449485359)) (lf 57731139018789) (lf 1117015860944044043) (lf 12482838586))))))
set_option maxRecDepth 524288 in
private def p20365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb52030c10f13ce125c24f842d027201cc0ff826d0ae6292453589bb0106298c4f0801d0a2e0c945378a6d01aa278450884a109d2138408b8a250206018433183350ca9018608e810300f2018429c85850a65298e1368a6293a30d1c30bc03500dd15ce27181d113a2306a136c4e509c60b3c169826d01a20baa2b7c60f0c2e059c32f455789c6118c41a452589c613844c1883701ea1992067c4e901a2033c08a4517803a0014025818b0a52002c28b856f063500162ab855f0a2e149429485730009298e08789d113ce04e403981ff149226ec0418a110942138c169825f031a29c4525c55b024e30624e8c4e303a20b4c0f5826d035d159e03c85390a7a145c28f85290ae20016002804a85ab138c16782d305aa097c10d85670a2e14e42ab8079031a27424ffc26d0361279e020804314a9274607b8a0e8ad305140ea407d8296062a039c10f0272292c03e856900e627fc531814b142627442ac851b13ce2a0a4e8c209008227424f3c57713cd28f619d806e944f06fc41b49e589ca138c251849704f60bac1664569821e292c09c807d13fe298c0a589e50412010427182d304be06242ad8a130a3e14f42b4807893ff138c0e881eb059e0b4c14481b093cb014c509407d89c601f416949d183161064543407d821e04e45258c1b1826298c0a582090082097c0c4855b0a3e14f44f280510946125c4e8807900fa289c60b89e500a201e403d80d11379279e5408a7f088e0bc41d3833893a3284c2b4c1271505043e271810f05a609c44e8410f827227fc08784e30ad20b8416782d304e229e44f382d5147915a627284e30ad20bac167456989c615a251ec05503b601fc51e49ff821e306c60984e314ca15a613582d2842f017c10b85358a6a161c2b4410f93fe067408749c7938e01e260ec5830a8d222e44784671115302627384e508f92f262c1853c938f14fc5e480c6821f27fc2a1813909ca138c16782d305aa0bac138810f03ae271c4e8c9d1143e04ac4fc49d18246049c50249c7938e29e2002c0050635271e2508a3d0106139c27284e1033e06544d989c708fa27444e6846f082e260a51ec1ff180a00fc0218a008943014c02a8a10821f054401984e70946128424f848f00de043c12b8099030a006c183840a93ff150c09c84e709ca138c25184a103e2302416782d305aa09ac13882eb021e026451e8a6513fe29e450a82050246014c250849f007e301404189c1005601bc00d834705ed28f653c8c1d1479043e0878bfe983b07645324c15807e007c0408c01808e01e460085288a9f16042a74c0989c60644169454389c628d209cc4e709c604e42a18a09182a07c451ac15903a928262a18a4714be051c020813903ae138c504807500ee302451a82e315120b4c1678bcb84be0b545e54c198b06304629e8078941304e45048a8909c608741674a098a86291c52f81470272075c511805313aa021451a82e1152d27560fd804109c601e4602853d05aa147c166855b04be06222a1cc1d1446306412f8c2313aa00f409c81ed151207ac53a81f9183e145c2a18557180e297c1388a091822048c0634c1f983a04e40f68a891846275404181eb14ea07e40eb84e30ace085c16a82ce9833307c51a84e318320b32611c1ab152d2f2e10b8bcb031130862c28556983f04bc60e813903da139427182d3059e0a241754c1589c630541674c1d89c60b3c09c8c151837139c27181f303ee054c0ea4bf58b0a15ba171c4e305c60b3a09cca97182629d427182e1146a04e454482df059a097c136826b1412297c01f814b0402069c0d68189148e27542ab801f0102157628b8529008d0b8627182e1059d04e66098a7517ea076452381db13e600cc51a813901fe01aa2a8c0790a7a147c2a380c8827307e402a84e305a60b3c13582d514be021460480410272154428b853900f115262a485810ab92fd62708bf50d7130661708a96982f0a3c13d4c1585be2a5a609c4e303a12fd65fa8ac2982302345114bf597ea0e9c5114c0f89c60b3a5facbf50d7a1b04606c3e70895302e2af80790a4a1502604c11d1445301e0a58188980b085c601c0790ace30062c2853897eb2fd427182d297ff00c40354bf597ea139424b848f052213625fac2bf17ea127c24784e7081a1a8c5ff86e7158e139c27284370dda11f40d48ab7064e27525ffc49f092e2ff60ca842497f712f42804bf982fa2f3a5fbc4b709a12fd625b850097e712dc2814bf1896608cc12b4bef895a141c26c44d7895a141c26b4bed895a0a4c26e4beb82ae006a5f4c0b317cf12b411a829f04ad2f9609a82da97c70a6c5ef4be1897e140a5efc4b1046a02ec12b4bdd895a135a5edc4e305720aec12081ce97b3127c2488bbc97af126424883990a12135a5eac4bf058a099200bc00f002e0c520aac15502a60af25e9c2bd17a3054c0e74bcf89660a5412a44df8a12137a5e6c2191797155c2c28566857b138c15e4bc98b0215225e3c23504a9055e0aa815709552f1628584de9787130c26e4bc1895a137a4e6c9c9074e27325dfc4b302fa104a5dec3cb09ed2eee19a83aa839b05640e64bb9866a113a5dbc33507612ed604a81148927126c249850905260e7c26d4bb38976134a5d8c36506ce006a5d7c4d30906092a5d6c23105820ab25d5c15903312ea6421839710d52e9e3c783970f75) (ReplayFast.packedGroup 6 0x158452c80f314e2111c155814b039103ce00f8a591586014c092803d041601e41d480f3150609842378ac084c3082c03c853d0b06156c271833703ae074c0a287050312107c20e826081e714ec2c385190a721614299801f00a600f427181e903a207544f781d7028a0074031805f066203cc006476f88362b1a2a6c1391545008601e8ab700422aaa031c01d00c5007e1d38abd003e29b4102812700a600f42a680790102020c5178a8105c620ba2a6c3a7157a007c5368205024e00f4271853d0b06151c2ad8203153a0b4c12f854d0ede295a00fc3a7003e020c03d8a8103d227b2417c4fd1539153601e8c06803f0e9c55e812700a600f4271854303aa295c0a98209148601e400f854c8ff30b7c548476f84e2031c3b7414f8a86053a2bec4fd0af9053e0a78a66829b0aac223814c8edf28141d38a02831b063453382051545053e0a78a748cc7012c0e18a2289f327b44f983a70673111c19c420389fa2af20c6c203031900860108321009105360e484f9075205322b3c327007a159a0a7c4fd14e105360a7814d091507f633181fd14cd081e10382090416293a103ca5f040e2a8a388c4fd14cd01f6210807c84c3098424547059816062a36ec2c50edd1576162855c8d0b00f4342456b842615aa026c03d00991a1e51b8685803e011a2ddca750b76291a331c20303f229ea2bec447157106361058a7481ef03dc0c6455d89c2138c16187708a9b157429c4263811a048c02a82ab04c603e40638c1d0a9915962be85648b77054c2dd465582a607ca2bac56d0ae907a627181e903a116ee27181e703a516e61098536818f0234063457380aa07122afc2c305b109b60f6826c8a830b8c50942d58a8201e20e3c22b0499012e16a81c7009615cc2af8a0e8ae7285c27284e30a8615cc2dc868705861a4414482e68b73139c2dc4573942e139c2b985b983e2067450a457389c615cc343455f838e0b542728187037a0b5450b84e30abe1fe416286550eed157e16a8a170946125c2af852f851e09da0e3c04b0a5e138c0e382cd0ab30b7c50a41c7809614bc247849709ca156410e82df0446304c3748a11038e065426c8a210dc610d437541c7941e08040e38465141115660258c0f0a5f14bc50b82c30a5e285c2dc821d0abe087c25184970b76065413b8559144116ee2508a228b73285c297848f0946127c24b84e705860b24348867d04460a24374827703360654510840d0dc610bc36e4573859219f22afc2c905861e1a2acc49f091e069c273840d0ab2068424b8691110a087c447842f084a22222acc21d0546088c37486dd08761baa297c4e30d0e087c10e883b0ff20b54247849f09ce138c50b82c50eee28540d382911442103441e843b105d012e16a852f0096123c251849f09ce138c50b8a15034e2834206882f02ce1c145e782830ff20b143bb4557858a0b62297ca1514260b5450b81fd09c6012c2dd85b903ae074450881d9141a06745078a21029607242b185830ab601f420c8a2285ab0b5450a41bd85420b9a025c5590096075c27181d11421012e0eb81bd05920b0c2ab8a150ae606740d389b3141e2884509803d0106301c0ed855f13ae15f4019852f00de0d1c50c832d0042012a2abca0d142a123c24f84e7081a198c3c387dd02ce155a331c28905061c440b388848cab0a3c50a460f886213422acc2af046208ac2ac4573835a06ac50981d91419156650b84e3059e28542abc289052a1bf2296c23105920aba292c22b055d070e0e18a108a3f0d6c245451b841a018228bc22b04950b8617089f9023a27ea274c4e303a207540eb814513a9084e2c1852c821f00fc4e3406180c2043c16a821289432224232888a85ab138c15082d485c3047c0918a0a8427084c4f242d5851e0b32109c4e30946125c170827b05a501860878213021e0b540308a56866f300c10c406180c204e4210841915650b56030810f02720b54507841914410b5609c82d500c2043c2508447066e2962250c13900c20afc20f850300c204e416a8447066f139c27284e1074e119423e898685ab018409c810f14921084535426d806601aa109c4e303a20754169816b13fd071e02a8041029601f40e385590b0e158207bcbc90ab5033e09f82ea80e7010403e4061827201cc08784e709ca127c24b842d00c209b406780f708fa0b5207bc1d903ae01544f381ff09c211bc2ab8213037e260419b807901ee288219bc05513ce14ec29e851b0a3e15dc2ad807d14aa295c51b82f1066e00cc51e42d589c6289c4d240cf80c2015408789e7027201cc0ff80cf141e052c03e85590a3615840e381c3888e2872067c4e700c206ec0e181f102c205e4136810f13ce125c24f842d027201cc0ff8c09094213a429280cf05a913a62378aba8943138c270844711b620d44c089a5133203d423784070cc60bfc034890e85ab295c4e4807d01062f320e1c06100aa043c24b849f085a01cc09c84e309c21b2434286e30386111c52b8a1d01ee03d44ea860f0106033c4e6426d80c2015408789e7092e127c216813900e607fc60d82d50942076c03f826c894301544ee89d713b201f4042811d18150b5603982d5010601fc06889ae85ab306c030810f092e127c21680730272279c0ff82d503b61afa16ac05513ba275c4f78a4b00f909b60ff84e309c21b2434286e308c6)) (q (ReplayFast.packedGroup 6 0x17c29b8213008d0c6e17a82f309550b8e114824a85c3141c5e0421780fe00940ef821684fb0d6c17e837884eb09d424e827c842f014410b404380821c12002c04300090b7e08f8c1485772ea443a406380a2018a024c03d009103e602980f881fb014c07e42b980860c6a02fc05100bd032601f80c884b7160c12d42578b0a095a131c56d04c50ade2b6857e855716042bd42598b0e0962138c5870aa9098e2bc8360801b149c00642618a46003212ec5210019096e28e800c84b3146400642578a2a003212ac4ad09bd082e2568bc2841312b45e24207895e1032102c4b304b1080e259825a83fb138c15c41e989620e1a0e4c4e10769071627083b2838712bc205418f895e104a0c6c4af081d062e2578410831312c41c6414f89620e220a6c4b10709052e258838a828b12cc12b41258966097208ec4b304a903ee25684d881ef12b426e40f3895a136a063c4e30575024627182b6811f13841db40898986135a040c4b3178d000600089bc80fb11740f840798002270203bc22b091501d6065809880c312fc245404b8752122a010c0410315007e29f8078800f01041314001800e018400f804b00ea01dc0038001007a138c5078a130042304c0ea81d7059e0b4c0a28bca8097001c025806189c60b4c13580011429012e02580830102001c00085411415012e00f80011426283c0008a1d00ae001c2748020803f001c00084e30ab20b3a003c001142e001c0008a1a800f012c00f82070002288c50e8a0f000e108402b80011426020c2b38a20803f000450b801f0097150c010c0010cc5007e0008a1b0002001c10380010096138c5118a0f143a070c02b81e903aa275c0a2807b01e500265fa8528800f04b450f4001800e018400380010102063a003c00101060244003801f09c2127c24b80090a9a2a7454d84471542108c20b89808013007c00384e109c60aac412857d003e002427184e1091e127c24b84e509ce066c0d0840d158e108c26c8821104610c44144009800e007c004854d153a111c527854d09c2127c24b842d153610844c0400989c6138400f80070556209424f8497085a208c2338a5f0ede2ada003c00101060244000807b04c2053c000807b05c2072400f849f092e10b41988421000e13f41938ac0800f13844614001811e01840c6802101ee014c01e8125011e00042a181fd00f214ec2c38577003e047401080f700a600f4092808f0002150c0fe80790a76161c2bb85610a96007c15580fd01f60024003808901fe07140eb81db03b2014c10184f909fa01ac4fb8037148d00860c680010a86299c53a80f700a600f4092808f03fa01e429d85870aee13f4101400181ee014c01e820700f214e429d85850b0e14a42a5802100fa2a6c07b8053003e0aac07e8001008f00f4023407d80422a6c20e80f7040e01f4010814b14e901f609284e3018d008607b8053007a081c03c853d0b06156c29d85870ac2152c29c85850a5204940a680210556293c03e854c8043125c24f842d003e014c27084e3104a03f407d8823000e022407f8467038a27dc01081d703b600e403589f2829b125c24f842d040e03dc092801f00a600f427084e3029a293c533854d08422604382814508c6074c0eb8336829b03dc029803d040e01e40c4814d1491062607b8053007a081c03c853b0b0e15dc09284e30312031e0ea80c703a1062653a87110405031e0a281d7018d04960478061011e0242063c053007a01e429e85830ab6007c602818904be1572048ca7b151213f4541408f8122023c092820b05c603da047c0910a86138c047820905a6097c1388053007a29ac55b820500f214f42c18547018d0826047818d956e2a6c0a5c4fd155d023e04784e305a6097c00f8139031a023c04884e305a609c42a1801f00a600f44fe8205140601e40a5841f0a75063602984e1011a2534234810e811f02442a18053007a023c0c680790a76161c2bb80910a86080a047c0910a86007c029803d031a01e429d85870aee023c533811d8a9a052c54e408f80a600f403c853b0b0e152c00f84e109c6023c08e4203803e014c5618a7102962ae2063c0c71401052e1788338823b13f40a540f7824a049c54f409181220b8c08e809109c60b3c16f80f71519063e27182cf05be0b8c51440f7812204e427182cf05be293404884e305a6097c029803d0412108407b8078823b049c08e8a308123024454f81270122293c029803d153a2a6c103854d05e2108403c853d0b0615c418d8327154102461038331093e125c216841d024a014c01e80790a7a160c2ad801f09c2138c048842110460aac16484fd14e215a40c74091824a014c01e80790a76161c2a5801f09c2138c561814b011f080c155882501fa112427d8091011e122a20fc5870aed107652c84fd14bd0cc655784fd156d0b8652481e913b909864f481e914cd082e271811d05c228ac13882d2839329d40f489f2829b14e42c28529007a138c0ea81530d0d03ce01e80f2829714e42c285290d0a16ea079c4210e09007e00f8ac3093e125c2718ab901e60204041807b14622a0c4f782e3153e07a4538844705562abc2118ac1082e20d2079c01f157203cc54f801f00c2138c3fc82ce81e7007c5618053007a049410580790a76161c2b080f30a86053453840f3803e2b0c0298125007a082c03c853b0b0e) (q (ReplayFast.packedGroup 6 0xe544674c17857e140260ac3ef181d043609a810c8e7f1cfc518873898270d6c2a84c0b98162502607c4c30845302e232893c91bb118c23388dc9813118c233893e980f0e5c4504ae195c21d12602c3cd14b1151e050810c875b12b42a340ef86b60eb2002c00501dd15b6256856c95672acc4704c03814227a2600c153040d2fd64af8a4b12d52f361c888b8979702844fb4bc9861e2f1e0c1818a8c9b0dfc050864c978b121c1264bc3890a0de25d6c46517f52e96050824c97430f8c2284b9f814209425cec2c305b52d160bc818e95fb0e441c988d895f70c044454ae3887a290a570c3910e312b7e10e81bc95bb0e441c988bc95b702841bf4ad98912093253cc39107261c9a2b9c4310ae529b653c8a6c9463118c51840fd824e03f226bc3c109ad243e218890e94330a9450c4ad7885e1602291c2950a45018e03d8062943b014c02b8a1c958f08d40484601816628da2e8c1c509520af22d5c3e908a1104e20985aa8b9f05041f045cd86060d02209c41d00ae0154209845308b216b62e7844f0ba1104e20985cd08aa180c300854380ae015422744138a86104c22e85ac8b5f08ec13b45a3854e2f02209c4130b4516b620985ce8b572b1c2d784530b5a104c2d54ac780ae015422785ac95870a9c07d4ac18986283255ec4a904f50e1611a81fc800b0e1407840038006001255dc30311152ae61e081e8956f10f421b844113392ace232846311b52abe1f7842283cf0af40f38bd28e3f1c7c45380a10c6d237e217843d0876237a447c8d9111e234a109c01d04252aae1fb801a82b305640e7421380f6084a551c15b03a90a7e283829f01f529c61e2850d14e12a860a88198953f11942804573897213422a8c2290915047e08f80850aa10b562b9856505a92a761968aa495370f1c1858a918ab6052a546c453145d2a26073811a950f06fc5d64a8388ca0b145fd4a81826a0f7253fc32306522b5a536ca6d173a0cbc5cf4a6d865629b253dca79155a0cac5524a7986420c9c1928ba094eb059c1284073840201ca18ecadf063a2b6a538c45709ed29be56e8ad9063e2b82536c32d174929ae241824c826f0fbc1034043826e010a215c50f1499109e2158499084d051e00e8c008043051c010400b86b60de2004c167080d000e00580030011299e22981c294cb13141468a0a94c7116c27b4a5f897a119427f4a59858a2f8252bc3bf09ed295622d81810a7b14f408e41fb87de10a2010c1fb008500160028020949f08ec0fe40fd874e03f2526c4e309ed292e21d8bf69493144427b4a47898a0a440794a43860228f61f38400946f0a145f84a31875612142254375890a0dd4202403189ea045c08a803100dd28be1f781c2945710cc514c3e50801289e11c80af04050eae1e683aa944b0b1416d4a23806a01c2510c20d08e5287e2618a0a943705d40924a198a160e740794a17872e134a50acb4515e2076c5ac4a13873e15f2260c4c107d2122a508c3bf0391283e26180fa941b0a84505c50b01f528261cf80f2940b05041754a038462280616489b293ff0504174468585921a124fec45309ed27ee09d811682072bf457d810315c527e625d84d093ef08a412649f3813604624f7c1670a2d27b61f3840293d30e4c26e49e7866a112a4f2c3bb09ad278604d824c93bb0cd422842af84620aba4ecc35b079a2eea4ebc1a905d5275625984f6855f03d415743ad879a0eb24e6c13b05d127261e289c7827a045a4e0c2c105b526f61ad837a9377119c5fd49b3837e0ab20adc15b02ba12aa4d7c4ab02ba0af216ac05503f20b524c0c0b70249243e21f843b11b9223e21a84390862235a445c3e70809222601d83609077084416c483583b215ca2a8c03f0aa120be01d801a904b05240ee85728a6b131c25542198a6a08623fcc05d06851dbe2268711857e1c160dd80908d0f11fc27f4685837e118c5a84663859616ee11d80908b0f0f2c034811a8b0b0e7c12a458382820f041f0458187ca100a2bfc21d05d515f615182088af70a7c2bcc0b3028915de0ba811c8ae302ec14b81448adb142c27b4569878213da2b3c4630a01158624e855d853e05122adc4a50385156615f82e88aab014c02b83ae8a970a8c17380fb057e12d428045478a0e13da2a1c05100aa15060b381e28633121c20243138626004c18c453f97ba1264103453d894e062a29dc3bb06c607a229cc363029514de0288055089114ce03481188a53143c111847c8a4f0e4c269452382fa0492290c50d09ed147611482c504cd14662528207038600ec17983148a2b0c2c0c5444f88c6113a27ec511027e0ba227dc3bf038913e6113824c89d30fcc00d43af879a0eba273c4b709a5137e287822305d513761bd848109a5136e05f814a89b30fcc1f8801a89af0d8c0e2448f871e134a23dc38f08f302d40f4444984220782216c0a10215107e0be811c856708ac159441d80ae014419f441380ae01542064411852a0492207c21d05cd04260298051026a0422206c3e708a10ec61ad83b088170ef40e243b7806a01b21dac3c50235002615c8009009100ae015806c876711741a643a9841209540a141578956055c00d83f103090e361e484f687170c6c18a4389846604721c3c47b08f213da19cc07b06710e1604980cc86c30c6c18b4339803a011a19bc22b05590cc611882ae8427) (ReplayFast.packedGroup 6 0xfcc66b48419082217a647c97706b624d2603c37d12692ee65dc87270eb60e443a04bb9977229e41cb871697731c741ca873890830e5c4204add8f5a0e543c9499393262b74603892491f700541b688fa9327246c647895a891f264c187830719e20fcc22c8cc482e733e418584e3079205cc5dc835682e733e41888309091e08d4060820302e633c2247c9e5091e345c3a24d1d879202d468dc6170231346666b873f0579345e68a8d1107ad345638c83970e9d344e1f48461089934461e6874299f302d41e4814b094a06340bf8cf89a1b08d45e94cfb848607f2678c24319ad33ae276820684870904121801a99c302d41e4811919ae0044037448f93ca123a646c463097e13fa4c2c335075523ee25784e304820fcc2554705866a28c22a5c3c919e1123e2a5830b091e1c1447d8357079212bc2718453177210ac4a883cd0756329c19a891310b2323452c87a691f7152c247894d05f20f241e688fb06860f6c02c812f022d23ee18588fa8e0b152c185848f0e0a2614618c4e7072e22c23b7c3e908ce1dbc5fd498587560cd42738397112d1c1625b8cea8a9730c467d8705129e253423189510d7211d4106821110d2142c2a54705879212bc2718453151a2ee4215898513120fa423389bb057e1c146704c319862123a681c2bf089a06ec0634c31879a0f241ed83d7025e0e3c08a814d013612a412681fd090630c267dc3c919f6139a649c4c703f706540fd4c7d866a31b25dcc4530759156e2638c7c891f156c5dc8d03091d30e624d838117b9123e1e4848f19e225da4b8cc290f8d123e2ad8975079212dc5fb843512e20fbc0c6817f02de123a5dccc390616255c2ad8bb89873255c2ad89931773256447a8a6b88c60cd46868bb890ab215461487a2932711640e18c93031d233619a833c8ab70f242718453075a156c4bb88bf132625c409b8c8d02c20b8c3e34705889a08ec382455b94d60f2446684e308a60eb42ad8335121222644c98905026e32340b082e30f45264e21c8bf68ab7138c22983ad1a22156c3ec82e318de264a2adc4530ab60be461c813702c2139c1258229174d34462718453075a344464689929a23156c17c8c8d187331b461c4c8d8476114c5e9813698730cf4482455b88a6156a466c4e30792114c1d6899709ce30e44664a6b88a60c2c6468d108ab7156c5354d1188a60c2c5e9818e9a1f30a43d54451895e116465643ab879a0eac242848108a233342814d0d93e633360dd8ccc8b5f131411d809102b216ba517c459061628ba678c39d19e127ce231844b08fe14020f2c21103c9078e12781e300b227ca685c09b025e045264bc211192d34260b0818c9a0f084423a4d0587de0632681c30b06ad34060ef825099ff0f3452f4cfd99fa10ec22088d499fb267c21f88e099f70e3c6784cf982de2ec267bc30b19eb11640e14cf3879a140a3eacc750fa933c605a818899df0e742be4ced88ae2932675c4d3072e22e2674c6eb19cf31d43f54ce5879a25222d7c2930b5d338e0b38cc099c31f44162887e99bf1f4463a86ce99bb0f341eb4cdb879a256a66cc3f30385335e0e782bc99ab2ecc3774cd3896211541e3842a99a312740fe4ccf999e031a548c0b51521123e5d8848e999f06ec22844cf871e133a666c2bf018d29ae0a6814b071e026c5354cc1849e33042024ccb85f228f2247c48f0299332621f84d0998f0fcc662c16f040d29ae53584d299870fcc0b8820698d30a3c6344cc185f2026c0a5499398da264a65fc9f71766026c1c781e8997b00dc0a54cbb8a0e2b0a65cc4ad09c608ec26284aa996f10fc4504c87841a321a65ac35b12a132ce09d811a99630f9c2a88678995f0ddc18cc319049532ae1c88caa995b138c5de4cab86020de2654c03b062d1d566368754994f119c25e84fe994b0bf41c8800a98d306546344c9f8376327a651c16713d9328624684910845327e11382bc993b12742538422993708ec33182cb098a0a340ac827683cb0b7464d81e489d3063c103830f09d1285e25b8a169937041c1284c9984460b9a64bc13505b932561c986349927129c5e94c91898e09ea647c3951165323625381c297fb131c5fe4c8b82ce2e7a644c5071901321e09782dc8df72ecc37d4c858866290a641c395176532062628c7f852203ea63ec1950a5d31ee0b3824a98f331b439d4c77806601c2030c22900c131d60b382e294eb059c53a84e706ee222a639c49d141931c6181840d0682077455d45d1877e1742637c161026d31b61f48467089531ae11d82cb03f931a626385ae98cf059c55d4c6580ba078a631c05d068131861148c5698bf04d45124c5d843e07c262dc4b909a5313e10f8c4e98b3028456c4c5782c2092a62ac1b9005607da629c36b03892b6656c837c89bb028426e4c51895207f2627c17903e1313616287aa98972ecc37b4c4980a601442164c478a162b7a622c28f0361310e056801a988310ec21f8724987f0f345f94bed898a2fb261ec43b087a238a26dc3c7061a136a61dc39d03d130e61cb8956986f026c0e3497988ce25e261ac4b70a4d30ce16182ac98630afc2814c2f825e0b6a616c4ad0a1213da615c21f03ed30a625f8c27858a1402612c195084d308e0528118980302840e3473f82ba300239bc7370e7e1cf260fc3951171307621a8bf698370e4c4ab4c198726)))) (q (q (ReplayFast.packedGroup 6 0xf242a58c390dfd1c5655d81670e851c2e19a8c708de703040a2469194221bcc34883cd0de2296452f83d7071e1f044b2829304151a4650886f30d221ae2379c8690de221c2343c3cd0d0e1bca378c3cd07ce118c37846f3879a1bc668185048d270be4202469184fa2532338c3cd129d019e03380230d7a008c50884e3079617fc0338ce510da1a4412086710a060b143ee469189c60f2c2ff886d095a08ec26282bd088a06ec05a811900b211244b0467199ca090428182c509fe118c3ef4241897e1ef2033ca1109c60f2c2ff84ad0de6284438583cb09c617fc03382bf03fa031c11381bb04820b140f1867d0cfe0cf623184a084831bc40f186710d263234348406794221c2c27183cb0bfe008c19e824102ce019c38a8a590f81090650882410a0612fc33a4241879a1ae2033c70b0796138c2ff833d00ce2fa40b387d10482061438a8b27056a2c7452c87b90756111c2824715879a0b8c3dc433d8de221cc19e8be10f0d0cf6378833c8e1712b4385823b098a0a4c222839d01ed1c2e38582bf17b51c2e5f486f51a22140a37ac4bf0de9078e0b381e28dff02d461d46f38476131414982bd17a611140ac80b5044a09ec08a80d1035d1bc61e688688bff11541d645f589c626bc66b40678162019c08c44a187ce1132247c4330b0111a6180800a888b138c66b82bd002a00641b6815a87d70c0c00543d985f2299a14cc2350532049a011ca11004505ce15f81bb158d055611a8089853615e2021c17d0319008e02180230112116411a8d18824f2f4c08e408982e6010c01182351a61010e247808911ea05cc0448043024e2fa43944127811223cc04481550086049c1c88be90e160f3452c8d3704761bc2093c04317d21c52044c04302e62fa4093871d0eae1ce43a882fd066a002c3aa838f14d602243ac41278e860cec1ec81270e790f6665289850e45055602181730a1611445f481550e3a1cb439c875105fa2b84005415594ca0554378872b0e5e0f3437f8c8d0e6105563a18155194a1cf419a873707b231e20aac723066a28c4636872507b21c82021c173048e0fac021850b08a205521f6c2a309bd0f6622984c3026e0f3c505415590be34c4113824d0496026c0b08207031a13d468d404394220fb41f58173088a17d4234841507de130c250815507b217fc02184630de61a3c42288531a4e0e441a1837908ea12140ed844c8de730a4683867680871f3c36685f110fa08a402182e28bff24b442e84631a1d0f661d583cd066a0f644778c8d0f3d11a62fa844507da0fac24786f308d217fc42ac4bd08ce0fa468185008bff260c3e588790be7118c614446987560f3419a8ca710ae29643d243cf87de06742144043985229645ea8a2502c611a41e78042888b0fb41f581730bea111425084c307de21541ec898710f61b2c2ff87cc87b30d6c1e685f309da13d45ee838f06f6342c1ec415587de116467c815489431bcc1f544458bea1bcc22284a1130e21ec365885f0bff08442ff44a1879a1282379c1730de521564958865180a1eca3e8c2d103f91e8e25e88b68bfb084423944a18bfa12fc52c84a109fd17f63f48a5f0fc511163e687e919fe1f8a1a0c1dd06810fb61f583ed0dfe1f4464d85fd08c611145358a110f8e12fc152850114160afc668444582e60fac1f6850b08a21bfc3e885fd08c6326c47587a3097e323428082bf1422031c48081bb088a0e9c22745fd87d60fb428584510dfe1f4456085fc8fa32654506849d098607f44c782bf175917f650885fc8dff114c6398d188bff08a417182dd049a0584097809b040e13d408a43ed891e0fac4ab8a1102e617fc23186f310aa29ac1f646f38476131466b801911f517fe2fa89588bfb25d44838c7d132117d642f84530be73464103822718ad11161ad8bb711e90fb64b8887687d72844011433d88c6141213ec21108c611d20c9cbb30dfd049e4c2872881f3064c21440f188a604da051c453031d016e15080f08047123c01181731772016c39987270e8209f43a9405b8046123c0b98d331772016c62580a304fa3352051cbb30de1016e01181731a662ee45d986f2804734cc247802280970bf4692402382e60cf40118c350096231c3e889890be617d4367890307220bf4114837906fe0d0c1eb848506ba0d7c051805b079e092c0b181dd04b611342348c10809703bc0258ca513b2238a025c9150f4e0eac25f83cd0452012c22284fe804705cc19e80ff055222643ec890911a217fc2fe8c8f12ee265c69a822905fa12fc5dd848b066a0d04603812707da0fac011809f01f2153c12e489991460e5460d8add113222fc19a8a6b045231b4467824b1196114c63748a397661e8c3c9827d0f8d0cf619e89271146285c49749279a4634b219ec8eb126a1eb4452892712660cd425d84d317ee0ca419e4d3786b6002c1bd82f90136217c5e98cd70316004427a8d2e9a67123c6994d359212323c4bb8bb7132d34ce0b9823b1a63217c5e98cd70022006418a818c9a5f01bc08c4d2d928626144784d2b88c611c2694c01100320c52693c84505fa214a692c4d309020de229ac4af0a69348e2738397112a228c4c288aa8a6b0fbc29a4d219326139a678c17f031d05560e18207060e05546784d1f860e062a68bc397126133e61e5845900ce0c3c1a64cc58fb20e443ce485f894e) (q (ReplayFast.packedGroup 6 0x4f4011850d078a0f821a2c023078a05743438691068a16bc254822703d227843a745af82ba1a4467085af00460f1405a8189068e046a1a2c69102ba008c1e284e3185a117c36a84a9068a053236ac0230a121a4452387d08d93008c2848a468d8f12f44b446ad8ed219bc1e887268d4b1bc4375469180460e6c0ae468f886626a2343c15d0cfb08d40608bd30405124e1ad894e88d30a5426f415d89ce0572155c715023905760ae8493055611a21d5c303075519e609f80308557008c24a850d055608ec11a86fd0cf219f467483e70d1e0d6c34380610d011a3e3678c6712051a1e00583030d4911a60ae849308d119f639987670cde1c2c3a946798d6e19e43a04469847608d411384a900460f143a7867d038a25b41f3844508d20224245467d844e31ec35b467998ea1eda2d7c13d0045147e24e8bdc8927008c24e8509073e2f7223dcc750f190fae37681670ed10f4621e84630d2105761e8815d124a28444a883eb11fd057601183c509c630b422f815d027e0fb20aec02319ae0af43e8815d092632e21e8c02307a20d544b6896f124a2b8c45e446993162b8c4634445897e1f121a4c349022d0f461e88445124211a445c444589c6008c1e285ff07a211ec22284691175111623d8ae3088a130c34c8067116d11161d184ad088911ee2718023078a17fc49184630d521a4421e88a087a3138c01183c50bfe0f445088a0d0986253423d851f13063214462451f8a3e1b2434d842f1485147e23180670d2210f4461447b8d5624b40338ac112510f462718023078a17fc3e885af057e28441e886b91076253a1e8c87d10f61a3c2318691087a21121d5c301113d02261ad892480cf10bc23086908047019c011808912a509061f4844c81130224033802309ce0e5c45a41e3813607a2044c6f500cf019c044823503c61d5c36a823b0fa9078e04484a904820f2423d84e703c509061e888530756019c044823b0d0e090435686790d8e12ec1ad8cb084830e9412043d187560f9c0338089047608d411386f90e7212ec343851f0ea1019e04484a90e7a0f2423d80890e5a0f44033823b044e092c0b3867c80cf0f4439680670dd61cf41e4808909521caa1e8c72d011208d403383d10ecd1cf63968089047608d41d5885307261ace39e87b318ea1aca1e8c23b07a11c2621f87088e6304ec36b472d8e621cb41e481e307ce022411d82270952338c42b879e8e63022411a81e300ce3454273472d8e5a078c044823b044e31ec398879e8e5b078c044823500ce1d5427346878dfa02220f1c0670d8a078c1d583c907ce022411384a919c5078e04482350d0d02260f1895703c61aec432808910ba0f2439684e691331294214487987ea2aaa432c06703c6256a42ec1e310ba255a42fc167080521760f180890756246c53a86ba90a7139c1d5408983c602243a24737860a052a0f1c1e30e6e0f344294857872e1a62429c4b70a061f0615f81fc8e5b0e3c0b382511116026c396467d976619f23cfcbb30ce91bce23186f28f0f0a243acc50f19311d5653c87348e6f1cdc3948c3103c51cde0f184b71422134c1c989188e630e4c354472b82ce1a4e128824b0136121c349814a83c71cac1d583c900ce02243a783cd057a06ec0fe82bf0a061b1424181e28e5b0be40c4472b8756019c4a8872986c613ea38ac16d02f6006a1d5c3ab0deb019c01189628757019c1d586d902aa1d6c0b389970dea222c18088d08daf0a8426f46cb83760af2343c0670e9d0eae03386c51422019c37a81550e2a089c11d86f10dae0d6c1f386cb09160f2c1d58687097e111c0f187008e2b019c4b680670dea0554508876f0e521c543658913057a131c0ac842502ba335a38ac06702aa284438a4729930a2aec0b387528d971b5c38586ca8e2b0af40dd81fd057e0f2c4a883cd0a06120c0f1874e8dfb12a427d46f580ce2492379c43b0d211bc667387668daf337c3a946cb8e661a9663a87a68d2327b423981d90941152e0bd820285ab07e416a43d197661bf21d2c16711160ddc12842ab88aa32b214cc2870de5019e033802312a6019c14c8956803f007c15583d0853328441f380670a96326c1d28299128e1aec3dd874511ea059c25f8229066a122c638835912360f2466042998532152a1d2c0671422152c64d8be90796138c2ff894707ce1eec3a28959097e08a42318c8d09160e94606454b80ce2fa42a586bb0e8a23d40b3888b05fe22ca2a5c06717d20f2c2a585af057e0f2c27185ff10d6256441d86ba8a97138c2ff886b0a961b5c2f986788a97152c2318c290f75152e3eb8c750eb1090663a87ac80cf008c0338c9b0a961cac1208ce50e59152e03386f50e561ca43488c9b0a161a941e6854b0e291a963e68c750d951a4664d84e30de21a4439889850d4a31d43d047318d72246463388f28de30f9c64d87310de2248c3e1835b00c11cc635c894f02ce2b04397cad712951ca61e487288deb019c5f48a111a22326c37a872d8a16140c2a5c2bf0a951cae03384fb09362832394ca1909361bfa38acbe10f811a461e585fe8a970a944e640679422008c033854b129223dc4c2895e8a97019c348854b0e2a1ca41e6898514b21f04644896a8e531c541e68a590f42131447e850718fd1c56428898510e1152e5f4869100ce284435c88f3129e141c4a687151232) (ReplayFast.packedGroup 6 0x9142298cc704f2070c1f880a5062a006a052c45304f2070c1f884a7094a008c66380030426091400d80a513260c3a18ac3cb18a5032e065827a861f026406583a1059a139c3aa872d08f62e4a13cc003048a114c6638307003602941e5834702310916229830f19e1084e1e584530a1e2f640e1834713f5000e2298cc7095e000c0bc821f189e063c10381f7093e129c24c83f1006a0e2c39e86e884030fc418481c282af063c10383f10629001e1e48d2e8007114c66384af08a6001c1e4800308fa13940b78bb10402063c0e1814b094e1264056815684033474003416f88a60c44678400388a6000c09b81a9034e01e400383c9101d000e229882d0446000c0b7818f0386066c0d3882882df000c41681d1000e0c44184822308a61bd4167816f06120c4400d828f019609d40cd8207094e126413c416f87e605bc0c8815e8007001c100817f00de1d6c00383c908a62a440038309040205bc0bf8003071e1aca001c007040205fc03781a7033606a441681d104260e040014213895e088c100816f0352069c03c84090992066c41682cd03a203fc25584fb048a025c42086f28403001c229818f040e185c25283f303320802069c0e701a508061e480b503d20d2408d80d381ca06d2003c453000e034c23e8cd919e2070c1f88201014a006a100c4ef1a5d034e2298007031e069c0cd822303861264253882d0daa114c003818f0446070c24f8161105a2a3428c84af0a42211c27d80d3096e1112017c4b70d8d001e00389d11391001e0038201105a185c017816f03aa0a3c4c983a10faa139c362402f88a611f427284af040e129c24c838b005e0a3c0dc4201800e20b430b81d1042606a40cd81a70742264c001cb7916e22d045778acb165a0c9c20d807b0402000a109c45301fe12bc103849f094e12641c5802f0425001e4168007084e05844c987b30d59109e2578453026e081c24f84a709320fcc1c5802f033206ca003c017105a12bc003817f02de06a40cd81a7062a091403c831b084e1322069c4d30889001e41686170446114c28c84af026e081c24f84a709320fcc1c58199005e06d44c981d109f60b3407f877d01ce034c003421387420a3c4c98aef04262d040ee8b1e8d5b139c3b386ac908f2ee4171867c800f001c420c4e70ea920b622984af0ea31a94011473d84861d4233ec73d0cf91b3618886cc8ea30f245d88751003520a625384990da9203e25783868fe307540fa475b816a04f40894753936625b228dc85b072a210a000c51b00011a962718520888b055435287530eb60b0c22247e988a6081a3eacb4116ae076c57747b388a6146427d46a58d4a205a3cfc03b03851df6058811282a7054c0e9400797262c1c59e8b13000e2d4a393c23502891b3e0df82b28d471a8c4018395101d1a8e1c98726888b1a8c1e684450a06120c25e89b3134d1a8e35386cf0d461ada391c7230cdd1d6e3ad851710591d9e125851704521de23aaccdb12a11d4e3a9851710511cf656e83970e791a8e65286a28d4b1d54352837884ff09dc06c827e8a3b12fc28e472d8e5a1a523abc36b09f51d5604489508ea31acc056873f8132035408a473d8f1a1e4c1c9879c8dbb11ec36e473985861daa396c7890ff6280c4484727872e1ff2391c707037e1d9a385c207094e0472055c0ab00351bf634e83930d2d1be611b823900351b3618486cc8deb08f411f801a8de72d0c5978b03161e001c5b146f18a1a11f2366c0c10d991ba639f81d48dbb1fec16487888dab0b3c13b46cd944e080c11b801a8d9320f423388388d670f245d8801b015a07a2290c3c50a411ab6399875b0e821d4c652872682ab055444146a5902e203417e880a84272b2c1098aee8d0f02cc092467f85861b7233eccc50f6d19e633c884f10ce0e44441467990820e541c988468cdb2d845ab82d7162d147e3f882c90ef911ee16282c30ef1111640b8829101a20b4652880a87670f1461643a5896e11121a4c3c9151207a21a2c3cb0765055642c887f10ce3294427400982ba0e3c004802300c30f14288813f07c100260118355068a2fd40ae838f00c20d140aa8023078a180436489ab187a1d9c05a818905f20024375434582ba01840aa8023068a0e3c5fb890f098e065405a8899157105560ae834902aa0dc628f896c869305740308601068a19e41d286f312450d160ae8061068a1b141c786c8868b01840aa860106921ab20aac15d071e1b24030c02306aa0574011834500c20dc43608687071e0f140aa437182ba0d14030867d17ea008c1b88bf718ea10fc21d879a86e30e3c1e28c4102ab02d4665818880c30d140ae815508f628440308a4b0dd101861f386a5096e19b433f843b072a0f9c51e837100c119fe3668c130cfd19b6525866c8d4b292c35a447b82aa0d140ae847b0d660e543918c7514961fa223dc47b074b1bcc1ca83a50e4911ee25b847b18822fda23dccc908f519e635483950d31147e60f892087a324641ca88b0868b05541a286a507a21a5437685f30d010f4635286ad18ea1fb41e8879c8693328c4b7843d117901860308672868b05740118509071e147c3e8415d868a138c01183c502ba12c428884f70cf2138c01183c50962144427b813f06910d1627383448d2310c421d87628d0f10fc21d86a08b5f2c645ac82d716c90d1601183450d22))) (q (ReplayFast.packedGroup 6 0x148611882c10976148403f826691b31e6c21d879c914b115c45248af866a30321d5c8af075623624c7c78f0e3218cc5e588a0815702f405549018302116c385480f852e1e8628889fe878711641e1898e819f1444067467588ce128229cc3bb0a7118765cd8b3b08362e3a2b8c06908ba07da267c45b0765104605987268183030440784a90289001e2b8841104721c54003861d099e19d421d8441116919d64b0843f1175133e0038a5d073a18742678675087a25ba33aca5d073a22f230ec2a117e22f7c3ac44cf94ba0e744b1400794ba0e7426789630ae212a41c5841102f60a8450d800714ba0e7432886c5117a240447f44cf882205ec1508a1b0ae212a41c5800717e2133c25d87bd0f1e1e8433a89010c39133e2678a5d817615c425481e9078e0a5c5ef8315052e2fc41ab875985a61d6236bc12f0dad001e05d800694b7116454d418987920622529cb9b1722111c5a74a4b907e10f44054a4799fa268461e89aa948712c44c98abe94630e844c98b78944f014402b8ae694330154028805715d528265d8814a876f02e40a741f3946a07ca1b5c36b076d27f609e83c502290ede1b4801a86970d2c1db490b913a23b4180890a8d530e5435446c797021b1c59849fb893a129c21249e7897a33ca4b8c0f50a59241e0bc821f014621f643e81f68a93005c483452585fa0e441bf83dd020e0d0a24ac135138104060808b9c86630b0c29242ad893a125425184a9154501fe19882ad00fe15240394097812e0332496c4a7093a28d421240b9815202e400d404d81060132004c3f9001105761fc815c8e6f143c4b8438b878e1cda10cc39b0715048e49681b6811b00dc5f5407f8246023202fc07f0432017a4f0c49b1579276621888da93ab083423b438d88ae0e324e6c9cd0045136e22c830b0402299c25283f3101e136c62149cd88ba32b24e4c4af13f90f3e26183cf026d065e0cb815e89fb142407d428d851a13f223cc39b08f126be04d81149353119423849a389862f724cbc39f054e09524cac4af14c515a62588568828f0c2c546407b80f626a423389aa80f7118c23289a6807b014401e807b028d263e28889d4850f0a1c1c4498b823a1274079498587aa0b6a44cc899080525ee180837e92f3119c12048a58a0e229218bc015003234a42748316807300e41b048fb85360d9e1e080bb03d212a41b2836711f525c622b87b292bf0a1c5f8468f8cfe1dfa18dc31b156e1a3c21f843913351a3e55b89a307f22adc347494d85361a1a2b4c50d0ad124ce4bc897a921f115c0bb8c2a911f1be41014285831a129c101420584660a1405b8204805b00dc01680ec905f05d43fb47f5871e11e23c2c2f906891e0e27784ed00d60d3218dc88f121e237c472422f863620ba081c457043e08ba064c0c902051dce3b9878305921fd23b9c2c505861dca3bac785058a0b0c3ba492d954206e2493cac51562108452d490780720312481c9030832106c55a490394ba105c529490185fe1fe239cc2c50e71168e28385a291f71c5410248f38022006418b48ef87d2279a475c223037123460ca81b6822f0f2c08b48cf858226ca20fc2850466107a2a3c05d0a8d231e19a840c918b05f407848a5843e11f2230c45d1779110e1f482b685cb0fa423082b7837e1132024c01d0886012415b853081a30b9406882749147318410344e988b213a244fc195043e31123afc4570759102e1b4840a8b73116c1888bc6888b0fcc0b88444845f05d40f8409d845e027412640638b72018a348c6910eba10d43af4899890e092a441c8a5014218d243ec347076d1f560a086d686ef1f5443e8bf70faa12bc25684b1124a258c1bb8a3c90fb12b4258837090f71974050893480b704ec02d486782c2145a3eac09b095a12c425988670e9e24940508651095a12c44c9813d0fa9219e04d84f3095e12b425884b310ce0ddc1ca8993116a1c6421d80a1117618cc09e811b00b20d541a1889690cf12bc2588cb712390e36258838c90cb072c15e485d88b6215e0c0813690a705e4427c45b040d211e1e3830b02992106116824c8f6712c427083bb09ed0e06231844c85e3116c1c040c98f660324178482988b2063a407c3c902951fde14183888fab13cc08a47b3820e0bc23c2c7f705921e12024c07b00911df6144819503610bc6574810115c903260828b08811b023406442b985e20ae2294c4bb0f1d09a622d81c28083114c294403f807e0104134476788ae07c23adc0bb02491cb601d81848dff0a740be811d093a129c67580fa85eb0a6c17a46f38df2006c053814485eb114c0be8cc7177e081c10282f50072029c00d412984ca09a409480c88dd313841df83ac853308cc14c46d583760cda0dec2230a1e06f2140c28117e110ae22b842a8d8f108420c8b748223044427b425d85de00a412e4479879211e2356c3bb197d160e253849904f5148611882c104c9088622b850f044211f21a2c069068914561e486fe899311745e4447b88b62d12222c4590a29109e22d8cc288131314284829314110e2e288858285bb340416e438182f204da1a4c0cd0472051218ac39b15710c3e60d88ab072e24ca052c3cd17c1000e229800302fa0a6c385400388a6000c052806902f230aa052c00306aa029213cc2c30a01084e5368a6e814b000c1e58453014a0c2c54840a58006) (q (ReplayFast.packedGroup 6 0xf4429686370c93296416289848c6f1a7463a871c8a5b1a2c63a852c89a318dc26888c88c8f01d45d3463180860f440de82bf17e6279445843d1887e11041e8863105e22582318c63100860ed41e88043087e11042738961145e0ca447e86c30ff2193a07cc49b01f10ed61cd80b5076a0622318c3d1088218c4273463f82fa2532291c18d0a462fe41848237015d18c61cb89588b9f05f43ad4559879202d4290c13b02290f461e8860d07a20bc411f43d1808614841e88a8d0622114c142c201198e0a12290c3d100860fbc67b84e7072e132c54682f900061aec32387f911e9146e1628ab6847f08fc03a843f1766285c3e943d18086064c1e889e9047d0f4621f8193065208fc35e8355087e23dc3fc864883272ecc21f80750f79010e38482f10e12146c0be894d0a36064c1e8870907de010c0be813708b2225417c85210d2d146e0c983d100ea1e3438b8c6103260f4434b871700ea1e3411484bb0e12341409b82f909ea116428d85590b9e093404d83b48ab3225434b878d0976134c3fc85591409146e17c87170d2e146c2e784d3071e01822e7c8950a431fe4318451b912a134c12687f90686281404d805919650f4628d81930882248a0c9c1930e1205f40c9829b0e12341409b84f505f2047409284a901360dfc1be835b038a0f420c9c1930a421c622acc4cb0cfa0c3c33c86fd00462a1c35145218b9e1c242ac81930c7e01d420a85210f1e08a4171824d02c2026c68283b5827a27441da4521899619f433c80230a421a8a2e7c19300ea173c66a463f80ea263a0c9c63f00ea146c2208395032518fe1ca85cf8e122ebc0b0863e8ab3139c1c78709099615642e7870f00c22ee2387cc610e1d173e03a85ce8e1f341409b84f508b20be456c809b1a35173e2658aaa8ab3139c1ca84cd0a361c2403a84cb0b9e1d2c5dc87250a22050415085590acd173e1ca85cf02c21aa65cf82e30c35173e1ca8393071e341409b82f909da13d456c85cf110518fe3908d048a371c24178870901e205f427384cb0e12146c0788161151a0be4001807513260d5438d86a90c7e1fe4473451b8e122314387870901e20584265800300ea1d8c1ca851b072a132c5028b9f17711d8e3848a8d0e430be4692471b8f1a0b8c38b470f80821c2603a84cb0e1e099c21f84410fbe1c245d9470f80ea139c3788709887e0e5448e46f18996264c3ea851b8a360e3c378878e8e0705d453a829b020624b408e46f5940620c2378c2c511b1038e06f80e305d11ac641b843910111a8621c84350d411a6e34b84390d611a0e1838cf4806f00cc01b811a89d31164274427b84f61c9421c8762831b05f40c6408d8792116452d8829015a023213dc4350e9101d603a827b086a110445b4625878a292203ac27b00ea189421c88ba8c4b01d44b3436b86d6071213dcc9304f50c5611d876e850b2ec418a418d831a0a141f883f3015d0c5605c83148387003c1888625011b080425781c3094a127c24c808c80eb0d4c13d8453198e1a0c100816f176202e437a807500351a0e2658d208c6b232c31c88a918061c82314c3951a2d0ede10081c3094a0fcc1db4625831e081c18884d889d3063c18384e88c2708041858a5b03860fcc05c460d843e115c378453387d208ac0f1c4b918b6122c126838f06b2078a13dc533087209ec45a453384f630944ae427b984a10c421f88b681cf0b2c3c340d5806a046a061c0e701aa09ea057c0c3015d052e27a84ef08f90236046814a8a5b1c2438744d797ca18ca11fc397087e254a057c0af0035032e11f80ca89a32f94424420582f6081221dc2a110150f561e5853284cf1e744fc843b1169099616480a481eb22f403fc4d101ea1e3c03f826504ce0f5426b89e512e2001c38d8c7504421a6a26bc2c9119230fc4f288c087ab201440180070e0631d4341873710022a4425d8cf284cf03d410c807e84cb134446b80f50f1e01fc31b80070c26088463a860c80ff1e3c26880f511ae0f5431984d7116a08c416484bb04ce09942b9807e89af1ff43518141179611a438143d597661e3a07ac8d709a21ce44ff8ab509ae139c3128ba907aa0b6c09a852d01ea279445f43d5897618d44e083d50a0518963f7862517ca200a26bcab50e722ecc1c78ab9154218a426b897110892a861e0850d071e2a844e04ab9878214343f78ab795420b6a55ac7390ed6186c3bd8ab517ca1e4a55ac4e7071e14341e08b9d154304bc1f049ff89a2139c4ff8992940b325431849ff8e72146c1c788d985b604bc28682d9041a0f8427a847c91af235c39884d091af1ce43c788d911ae12ec5d9838f016a14ec472c503116322c41e688b291b31e3c46b89931765235e268878f078a14345d9838f027a0f8208bc069022d1e763ce879490171444502479d91b22fda268c4d111ca1e7440582c9097e159c47144d189a227fc25b843b15420b2446b8567148d2aae1c780610cf92a8646c87948e731ce43bd873905921fba0adc15b03a52a6e3908c750d3d2a4615f81bc91f70e6c47d40078176001a268c52909a12a264458a46887710ec45d40f981f22ec24ffc9ff101529e62528bfc93d30f2405a813d02291c7e464871f13d129d611a829b0aed29be2b88c870b0d29ae22e856c8d471a8c4054a6395fa232252ec167113127fe402843b101107d622e806903e9) (ReplayFast.packedGroup 6 0x3e401fc17d0fd2129c17a400d8152010c0b5800d01521c62006c0a900c212c40218075099600341e4803f0c1a000c03f814f085602d411480ad07d2078a05ac0750f2a10c43cb403f815201d40068061016a0f2425884530ea2010c01f87990f2e14cc3b540b580c200341e480a9008601d40a780b508621e5411484c106b232fa006c00d057600340548061008601d430680f102c610c411084d082c70884056414f8086276446a40ad9196212c32484e6807f32fc25282e302c21fa2006c0a9117202a40b781c3045201840c980ad09720dbc5d9824d09820e3c04d808b06b200fc171814f02c2009c17c8a230fd20fcc0e78a19112e1a640b1800d068216aa006c3350666098c00641c380ea02a43c7416f82de064e05684310152018403a84cb00fe23543ca82290326226c2608c7d06b21ab4460419386aa334c26840ad8152018402180750f2e236c34f8639045202d422980ad113a064c1c7824d013614ec46183b7066a0be463141938152010c03a8bb30f2d02b603a8043015205bc05a40a98872110402180a912cd0236185808c8153018405489e900c202a41e48043047e114c10081c309b602b41c78cc70d6502b61e481c3040210e403a8cc7003602b43ab8a0905f22ecc3f187a5119a1f2a054c0a9057603e2054c06101f202a422983c103860a12054c0f90872010c0b780a906520e5c32d86d30ff22412054c06101f2010c5d980a882df114c30980608153114c100843900ea18843f1867b02de331c00d80a90c261e9402e87f9067e0be419a85390f9503e6021843f08722572030c04300ea132c030819301f2099c13d82c1097605e418783730492083410e8393086a238442688dd18510e4e02182c10aae212a124c45b04910c3e0218bcb058103e60c980610086132c07c860d061e22a42188003114d0c3e2658003008601d426584b7061e10c43ca8a6317650c3e29388ca81f301840c9804301f222a421882bb114d03e6030860d01f10aee22b890681f3018422b8193008618d4218821f01f21c7a0c9c043088210e44b380610086132c187819305750c3e22b8439087e0e4c1878907126d0e4e22b8439087e241c3ae430f88ae241c1ca8439087e137432f42bb88ae10e421f8937043e05e4124c57103ee01940ab419380060e540c940f9968a05e443e406180c2010c07c816b916e10d445d40f980c2139c03a86f0816b1e5c54d88d280c30184021843f088210e405a839506520e5c49b869b127e24c4257845306aa1d4447687f90c8102d621c804300ea1bec02180b5088201d421c8bb30fc902d621c843f00c2138c0218075016a143407c83c5139205aa0bbc2fd121502d621c8061008601d405a8bb30f6102d65d980230169018615d817707261c641c7804304920b04187822909762e941b9806107a210d435088e10a3621321e8c8db0d3e146c42543738c7210d431d4249899a01d4265807f0006092434b87fd0f1a280c45542498d52058405187e905f20f8c56c83730492122a1c9c17707a10c3e3588435100d0b0603a8797086a1e6a0bbc2bb008601d4220843902ee0e54194873b0d36204c3d8893f127a0d5447687f90c82146c398886281f3010c5d9843900ea03e215dc04300ea132c15d807f09a61bf45dc867d0d460c3c160851b0cf21cc425d8c19072610d4465451b8452233a160c4cb177201d433e8229140a18d44d98ba5086a0b0445680410cf1134e15d83d197660f4225dc8a9086a22b21e8c04300ea316c3cb42bb808610e431481778872010c03a81770df610e4220804300ea2ecc3d887e5175e34940b082f9014505de21c843f00ea05ae5d987da81f31ec405ac4dd0c41010e02180b500ea0f44265885d0e06099a021c3d1008602d407c82bb09760f24269816102d605dc5d880750a3632fc38c451b8f2a1a4c37744d387a2010c05a80f9057612ec03a84cb04ce087c22b81f103ee072c0328bb10a521fd426944bb8792116c21381c304021cf215dc3d1099601d402180f9079202d403f83ef08b6109c0e1884f04020584359838f17660aea07cc0b505e203e215dc6ef0a2e1daa07cc07500860f4405a80f10976132c133845700fe138c2b480f909a60aec4f286368313090c43240f987a202d403a84cb0442099a078c4cb04ce115c03f84e30ad2186c3c982210ef604d41ed83cd0a3502d61e8804300ea132c07882670a4602d40be8558816b02d402183b50a4502d61e884cb00ea010c29183c901e2099c1f785290e32134c1c78ba7197e02d40c4831101f1148e021863111f618c429183d101e2132c021807504ce28bc29684bb09a60e3c15d80bb0a7618de16288b117e515663668d048a47010c2ac804307a201d426580f104ce148c318c6370c8e0f440b086308c8f0f440218075099603c413383ef1a0a04dc18884f50e3203e465f463780860f4403a84cb01e2099c517852d8f3219cc30d878b00ba0cfc19a851b93ca1e42078c51b01e205f41e880430a3628bc0788161151a0be426580030c6201d4296463185c61c62296c6730c361fe43c5451b8c62010c47d863707a218c4273838f0a1a010c1e080750f1e14b428d88488a5b01d402183d10c62143431b84e7071e1e3c1e0851b0a5918de3ea863187a201d4265807f0086008c27386310c8e13445f1863689a3212416284d08c6f))))) (q (q (q (ReplayFast.packedGroup 6 0x402d82650dfe09ec105823102c205b4100821a855f05ec4c0429f91a626ec46a427b80b61bfc13d80eb000209941c782cd053e05b40bd81530402057c05683d684f7016c000826504f61bfc166829f02c205b40bd820104361ce445880df1731086e247877504350a7e02d827b024a04740708237050109ee13d816d02f61bcc1fa8c0e84f7000409280e1044a06e2132c05b06ae099405786ff17de126424d817b02da0c4c17b86f2814b123c13d80a506021012140c1990369099602d811d093a2fbc1ab4231823a127407b421b84e611fc140414582e601ec4468c290fcd038e41987e1134208c40a2405b843605ec0be816d02c2000405780f502e61b74071805b0403102c379405b80b6025c57d89350f6e24bc132881681c7086c0b681d302e6000436e80af02fa03d416683130402264c5c18b4d07160a54071829785fa0c04486429585fe0c04478421b823a089c00081730dba086a11cca031341086e40f87530d89080605783a0828b20cc4d986e081e7086c35b40af80020b3405d875b028a05b4254849d047205cc07986dd015e080414a8c770eaa2c445808af7020a1942079c39d03d213bc079429587760712041c17d01050a06281827307ca018213dc48507ca0dec05242738806064c2818be1097a1efa129c21f08ae315210dc9431366205a109c7750b021dd4219877283df32d41bd41e78816006a0c9c193024507461d28502837b0c0c4a240a584f624c405289288327064c030842f19c9064e030842f12a5063655181ee8303236c5d688e081d703ac36f415f8fa620ac4c686850da103ae3ef86f5133d033e370843d0dd902ce0df8626812f19844bf883312e21f8202dc2af0fd5001e1098a6d14fe0602000c05b07120a5402d8001000e033c0d48686800f000400380b3052a00041408145047204ec06680ea80b7000402d850b012d016e02d8001000e144404b4007800e0e8202dc05b000103b60e8815e80b702cc02d4097827602cc04b4001800e000206fc8dd15650326064841908362dda064cb2b082e2cca041c4530e1500060648297000203b414b850f03520c3c1738bf10e4e0b4a000c297019223ac0648083052e094c5fc87d5037a11a4111816d01be06dc00083a91326064c0f3827306c2063400682131179064e14b822304a615dc4688bd30325020e14b850f028a127414f809702820e840414097852e025c17440ed824a036c26f408397e203b2023c083043615ac02340c9862e032414b838906820dc440581a9023a049411c809b01c22de41a58a4709d2238c1c5836e86830c5c1c4829701920ccc1d08341179e049406d83490e1613b417581a3069627ec5bc89ab11c610dc4d34349852e032418b833307120e841a4434181920c5c1c4834112d90e2e4a182fd12290e2614b8209141603842b0431781920c5c1b9c17312d90c5e14a80c91416287c53286ff093a04740b681e7041a22e418b896a8693291c5bc40ed869203b2157c669107a0abc4c4436f86fe250a1b0c29516f10d2e14b8341024a0e2404080e1001a132c5bc899305a6203a1a0c297001a132c0d4880b14610cfe22c83070a7903260b980c8863b131c2974097828a025c07441e7833206da0c0ca6d0639048e338895881c720440df86ae8193038c09188bd02820a5c40581230a22079c19f865108c6032454b80b7078601b447f8af303020174362433f924a2b8c4b14203837e1ada0f3c12312dd060614b8a5508b606041018995069634a404087f082470a5c405851108120e7c4c581a90245038e14b80e312de0e844c9846316f5038e14b82090a163204285829701c62f9c11a808101be079c17540e38a160a5c19f849d028a0b4c071433f8a160a5c07d433392422f344ab426d85fa1fe2064c12504da032218bc477087a10dc4cc430f81b6275a17ac30105832f0c20042b589c20efc4ca4101866204040e342038406060452a811d016e0ad2101c18108ba080c16084a71a3d0b060c08203111e129c26442b5860e1be2156c5fb02121672142c9d50ae109ee3d687b113ce1eaa137c99f15062662133c453177d098e185882884bb0fc4341424980a6289a11fc2b50559025e137809684030d941c5401180220c5a0fac05704b907b62868cec800f0a542e7800683c70bdc24d8428838707540fa419385361d620c6c4b30072152c1b0416b82d61ed2057c0af0e2a04920b7c29b0df205ba0b9c00d17ed044e29083cb027601bc089416f8de60054155416b92821ad4501881482c702cc4fe414f83da01ba093c23514ea049a091c29b0282001207cc2f918b103c604d8538816b087421d40ad99ca254a055c065121d01fe40887af12721abc543886080c3252c1e689548097088c09140438c2e046a01fc04302f605b401f4043823a049405e86f8807f02ac37c8144801b010c21a800d007e22ea021c00d008622da006c043007e132c18d800d00960a6c480404b808600fc00684cb063618fc220803f0872010c37284cb06360034332807f1322012c47d893e8097110401f843900860034265831b00c224441ca804a80ff110421c8061122214943fc893f05f20632030c44100ea10e43f2817d10520c2c641893e807f003401f80610086003403a84cb00fe053c45b83e908ce26ec0b9844c8153040c0ba821f17560a6c0d84061801a) (ReplayFast.packedGroup 6 0x10bc3b240c38196013c0b14037898e129c43c80c3006d058e43c8bfc82b70e741054153947a101c514874b02ce1b8a0a7c39d17d9049e4f6874a823b07c451a81ae82072b3402e8af081db0b4c1744093843a0a8404940d5935e071a068cb8d08422ce203bc35900ed03061898b6e817b0f9442f40bb84461df2040c3f7010102de15380a8816312b452140a781620352049c13b05d5020e2338442810308f40cb407f895e081c24f84f680cf0a2c068406384860f243598bb100360e0c39f405d80c60ce201cc033029d00ae362805d11fd0006259802b0002138c11a80c10506131c0ca8c9117e21fdc049816d045e01fc1554035887a0bd2000c02b000203041198195059e0c72017c0350fe100ae017829d0dfe00ac01c80c1053232242628a37050e026c05e816102da047407b838f00ce02040b4837b06b6124c397893281032e040c98b7e807300bc37f802b096603044178233098a020405d82051902139401c8782810300bc4af80c0805f00bc060882f1a1a1fda033c3cb06d500be0b1802f01820a0c081802b02a6026c033816d02f60d544c982010105019e0a9809b02c600bc060882f04660a0c081802b00ce264c05380b70106079c0c88081093203b2041c1ef1249019e1aa802a805f040c00080c1105e05ac0b0817d00f6019c041802f04f1020e41c883315ae20fa015c08305361804015411d898a13f2041c29b024e020a075c7a30a01037e0cf827481070a6c015808301be05ac0b6817b06d613bc640408382060a6c015882f01d6107c0b5816100e2047404140eb93ca037e14d802b01be3224204835681bf0a6c015882f020605ac0be815b01be03ac45e84330cce244c3fc86e682d70a6c3fb802a82c702ec0a9415b81be22f417f88fe82a70a6c5f8802a80e301c41d54145837a245a041c90d0cc21b8463280831341019e449888700ce2232092cbff069902061198277000202041674103818201d603a8bf681eb11942fe40df934224344ce8c7d12fd030614d802a80cf22440338694815f05cc36e40a9873a0b8202dc07100b610e40bb4083906606fc370403f819a03a2015c03f02c600aa01fc02b082200ac01f80df010615dc081892d0151020e000802b01be020c00180f502e61b7416680c105f2049405781530d9228ac0a24153973610cc0a2883882472e6c5c7832715a9030600c81d3000205cc16680c104ce020c07a86dd015e264c1d08b8302462d320a2c6e7134e280c3f34123860205ba075ca29147a269a06fc019000200ac1ab814502b6097409182f902a6063407580df02ea10f421989a50dca20dc50187e482a71dd43b9815308661ce2091c357005600640ad825d028a00040c081c3024603ae0b580ea824700041ab82cd0302051412e840b02462e5c5c283ff07f609ca091c123175a01820e1c25d059a2e6c2058193173106361668b66830300040364175880e0584343416f9286080c40b416b88c6221413787dc82d33024605415b82ea070a0a9c77314521dd20a2c02b024b32742bc40f38832105c59b40e389c2295a057c8330fc208e4370409786fe0dd41bc408397de12742bd407f87ea078a036c68f059219fc3f9405b887210fc49b402b824e016c2bb84a710a6016c2bb849d005603dc02d857700da016c64e857680db08dc50d817501c20a02015c05b02ea1d6c01582af02de102c0b980971436026c03680f480e7118c4a2406d924a0c0403f402b80b605d4129805b1436026c0ba875b00020b3418980f5010605cc038802b063601ec5d1402b8aee08dc24e84a3095205d415784b3048e1054015806d164900ae015818c80db075c03681d515ea2d24012814902d2154c1388c210a5601cc19c8b3503462b42015c02b0371020e3b980a5030225ea038c295052e24ea02dc05b01c6161404180e300b60d54000805b015e054c18980f5000205cc36e82af00e2016c05782cd052a2e1c57a816f00320bb40e98b4901e6058444586eb122a0174334411d911625b2079c17300a21b741668247023a2c9411383fd004a07740a480f30b4a1a040b484bf0aa6122c1af825681c70abc0a280e302fa0cfc0b740e380b61614000817300b61b7407180af02e61b7407a812502c225b44f68afb087a05aa092c125023a026c11380f306020df42428401148e292c4d980ce828b000416682af00e2051437f817d023a127411b817303a61b74557807b15f22d4459481dd17f61b9a0a2c05b0b0a00040a281538ee605cc071414580b600040a9815b04aa05cc03d86dd17f605120c0c6dd072a02920adc153055e01c402d80af0002082c0b986dd059a03d4189829515ea056c0b0815f9512101a0adca990966049408e8b25013612a4113849d02b603cc5a4837d03ba1214067840082a7016c0578001073e03d40b9829512da28f421e8a4b019e224c54387ec815f0e6c1b340a58a3e0b0c162876c80ff32d41be405b800202bc02d86ff04ca054c1708bef08aa0e3c24b849d096a130c1d6855d023a0ef404d8161014a01fc4de8948814b029439c88e4814b084c05241538002016c37f827b041606043b9829f015e016c37f818101d600043b982af04ca09ec10582cd046205b40a9820102be01fc1c88b9507ae0f34499418180b60abc000826504f6082c10d8739046205840c0888b05f21e0c5e0421b855e)) (q (ReplayFast.packedGroup 6 0x64405c81e881df126407b40e387220bd202bc05703ba077c53040579472076c51d40558cd6118c334405381360f52028c17303d6015c029805101c604242d0405180a2015422480e3000203bc07882670e8903c62f482a701c6015c12485fb01e202dc2d18bef18ea246c1c7849915b60f642fb40f18bf632242da40e3932e17a202bc0ef00ae1634071858f00a616242f48c890215015e07780010b16038c2c780530b1203c417182110b3a015c02a816102ce16643f48ba10b3503c6077805301e21622085c5370b39014e0ab85e10bd21424085805300ae01542f2844f0b56178c1a989a30be20e641d885da82af042c077805300ae055c1d7859482af042408580e300a6015c1d785c2821717a40778a1d021607ac0ab82690a8617e41dc8273185909a620e81090b21055e0f585e901de2874134859b0c0e1d7c1dc815684d309242f4826901de2874029805700a2015413b875f08ae0ee41dd8597123610b420685ab0e8a17dc42b85e284ef287402b80550bf60ee420689950c0509a628385090bf5092607781090b2507ae07185c0821717a450e80e300ae01541de85ff0216171422785c6821717a41de80ef143a117461685ff0216150c2cd8157821217e2085c2ad01df03bc30480ef04f203bc08580ef02ae169c077805700aa18242068605032610742e9415781de014c02a826904ed03be071899701de008c2db815700a6015415840ef81de09220abc5c1058616da077ca1d00d2014c02b827b0a0e115c1c686e902ae03bc2e583af0b9103be13f80ee82af2874283838d08ae0194034805300ae015458581eb02ad09fe029805704fe17b41d8891a84ff015c02885550b9a175a077c05301de17da13dc069083a09ea077c5d901de17ba13dc05700aa16b213cc3530a86182a078c05100aa0782071c0e30bd2177c2be839d00a6015c1d885d481c703c4000850b095a09e413980e30b2509e628584130f6616a462485d484e7000420940f181e228442cf40f181e2042e00085b281e3014c02882790b4e10b42ee810b04e603c213ccc490bba015c02a87370c16113c3044277856616fa139c2f900ae014402a85410c0a318c18585d284e301845be426f88a61d42134c1d70045099e084858a84cb18f442c8135121105ae034816a84bb19540fb41898312006a0d5c50f0719037e0d580de84af2d545ae82d71629094e0008748848b10cc01842438a2e206a0fcc1f9029220d211ec2d90a2e08340b086d503e108e6162855705b6085410d423787de213a11ac4e30ad908ce0b9876882bf0fe40af423181422e7c56c816105f220a2117cad905f23424128421b845229641718bd502420082109c4630e9507960b381e484131fa424c8cba840b130c28380fb08a60f3a101c2c3112500ae01586508403273c0fdcab106422aa2086c2dd0219062e3cf8206827304e438040c987e2062a00cc0c90d8d004e00c8013030903ae34880ea83df0a8c560804a824f2264093405f83be07fc237805e83cf141c50741e3864e00c20eac1df00b9065e16181968387207c4928c010e9d064e0e180690796308c0c941c3860e0fc413441bd866a27ca0dac51702c20b6419b820d03761d9a0c1cc37185e161a06acb9d025e03520b1cbc5089904e631180a10f6d026625284a7013103ae0b18760819705cc3f640bf82ea19ba01bc0bf176100c60c1803101d6210c0658041116900c601b88b7117611940da81bd02721a6401888b900460fa415b87fe80630f140758843027e142c06588b5095e03543ff8a4d08a200c209cc1bd036a00dc45b88bb08ca03ac42180cb116a070c26784e302721ffc146854d05921e3a0e1c0eb108606f428580cb116a06d415a8037116e22ec4588a5e837b22ec0de88bc836b06d44508037116e22ec0e18c1d1179070e0758cef108506d631988bb014203ac4218037116e27dc3c78c1d14ca22f2075c037116e03ac0da41bd806e307445b41b5836a22e401b8241116d06d60da87ff006e1e8c0dd8501057e0b142dd878e836b00dc3d182c30a0200dc45b80eb88ce22e2065c0cb0ffe27bc01b88b70f46032c3ff80eb037a22ec0da8698837b0b0c54f41b5806e22dc2b988a5117903ae01b87a3116e210c0da80370f4622dc28580eb1176119456b816705461a6460b840e81d700dc1518c890095032e075869902ce06f4065404b8096082407283ec81d7070c42188b902e622f462382bf006e22dc23380ea838722e401b88b708ce1e8c0e18c270f1d070e01b8315116d06f601b88b702e622f46448ad7117506d630788bc8307000438c40cb85c61e3a01bc03702e622f201bc8b91582210c0c188bb08c600dc0b080cb0be61e3a065c4c317da0a440ca81b5084a035c2c140379582210c26180010e320b8c3c78c8117da0a440ca84ef0a122c8c21289fb04fe032c4598037057e135a0c1c4c31975056e153815a8077060c0b8801a805f00ec01741af82e61d520cbc46313e614141d38330829b0a842bf4015873a145424d80f6801f005400781848103072c04040b9829a0c2405c4193884e006c0c184e8832312942dc8bb080d713841de8a6a806701ac007803309d106362298cc7048a097400d4181886e26a20bec4c503f505ee0c2872d197905de33480a1128505d635b80a10c2105b63c28a3c82d70d341ab41638ed2) (q (ReplayFast.packedGroup 6 0x191400f80d1801a21a200fc23b03fa253c06882bf12e617ac23182db05b204cc098820f003e1412068c23b0f822f92067c821002e209a058c26d006100360b9895100021d0c067800d01622522067c031054a287c0c08034816333bc48c80310602316432240a7844e07f43b8404d9292003600b894e800f001c256800d19420694053400d801a13c4275847d095e124424684ad1526108c18d4007800e12bc25684b1009a00c40678a7b06260d544c98aad064e02c202bc1731249013627984eb095a12c402b89cb06ee26c44c9804d07c103160b9895a80af12b425883a1000e12bc258835500620c4c06289ce809b03744df4007819e0344026800d006206cc00380d901a60d1c02b40d986520cb44e540d393860cbc5534007895e00c406784b10626001a02bc4f1001a07dc25784ad00ad033e068803101a6031202bc15902e6015c06740d3895e12c418984ad069e0e8202bc00d00ae278c4ed81d913bd034602680d3139e29140688abe81a7273c069804d001a2a145228a3303722b1406c81ff0212281a069c4ad09620f7c1d040d18062003425784b106560c945528a7d06260d1c19d81d513d503260398942809b01340ce84ad091a124421480a782e625a44818926809b26fc5498a8b009a105c54a404d95160c9c0068a77151e0ae42ba8531009901661968030802305cc4a2400d80b200340d181a1137d00366508011006212bc256800d0636240c10f8969087e1b6a006c0c9014e016400689ce814f328402c84ad014e25a202dc1730d8901660088031095e12c402c83130676016c1a3805d13e1016e25784b106260cec0088031064e0d1c02e89ea80b3011406281fa802300c425784b10966075c0088013035232a4068401183ae004402c803100b62744068c201018b031454e89c4818b0c7c19389c280b727c44f58327135901660d181ad091a124421484ad01a62a4a008c0c503ae01640688031095e124424684ad09620044552832d0652271455681a3074210a418d835500b50346558805980620164193832100222aa202cc059139e03260d68a9280b300c4191831f00b213cc2578491091a12b425884b30022270c51f8aa703460e8407083df085229444fa811b145a106c083856e802312c400881ce818b00c4248848d095a0314064832701a2068c21480d3801a240c4b440d1937207744da40c9948a077453940c594820774534407182e601c205cc83f08c620f2054c467015102ae4cc8463133502a6232899e814f26dc4e2842113a5022e161823c80df138c1d9802280c312f41f28551185227dc162851d05b6155c045803280a3265c01140499506014201fc13507b500ee5488cf2807304ac085403388d6047a017c03501a2187200bc507007608240d380fb0936023c283801700760a9c56184990fd206a45b98c8908a6081466382a7050200ec1a982050336018200bc453198e00ec64482050332141c01f801701a600ec28381a701f6126c047803b044632242298507002e069c16880fb092e06a46638205033222942658353095e0fe42368039006600bc0368cad028500ce2578111006500e601d81a908a6331c64482050332088c45284cb06a60fe4236803900920b34036802e809300ec452801704460d4c257826f028500fe29f81a71781005e01d822319120b4415380a9002e063422983530002331c01d8c890a0e03ec24c818b0fd206a40548017093608140cc88a509960fe4236806f007e033407480c509f600be017812301a20184024402f916200ba01fc03b0a0e03ec24c88a50002088c6448a670fd206a4054801700da20b42a4803e80932b4c1938b96802f141c07d849914ce0d4400b403b8a0e114c23e402f95ee2b4c0248b9680370fc4213845b0076006c017818e80ff214c15d807f07e202ac67d407f84420b4415d8c89000501ae13183a0806b03cc005c03512ba05c40bc8171006a257422d807f123e109c05c864b00d6063c42782f9093e126426780fb01ee2554277838f07ba002c097894b014e0daa05cc07f123e00043a48171006a257422d80f9031d01ae035886f00021d2414980210f7d01fe0b8803512ba07ac18880ef0172192c1e4845b0192109c03f84d50d6502e601a895d00d621bc0b88427109e2f5c4aa813515020f6c1c78061077602e20f5c03512ba11ec0b840ef806a25740b8839d01de213a03ac391006100d60f5803500ea25a201ac1eb0436247c64489670812255401883910069086e0a781ea80432964162822905b20b6c1718bd5010a048401041eb80d621bc3df82c500021d2416c82db010a07aa0b8c2530436259c35f817112ba297411ac43d0061086e0b8895d01e600043a486bf02ce322417187be82e303cc035886f0d7e00043a4817112ce014441d87bf057e0b0c527881c82e300043a482a719122fbc0b887be80d703cc2be838f00021d2453287bf054a33bc1cf80311416247c4aa849b07ae018427d864b15b60c0417e895d11f211644b2806b01e705cc4b4406b877a01ac11a86bf14062072068c0f301a105c622984991145032618480c8807300e430b818e810306440b880808337066c00c405180a208e20f5c0510435007e028801e80430144010411f80a2047a0edc05104b1055e0288260821f014412d410b80a2043a084c05105bd03c61fb84288173) (ReplayFast.packedGroup 6 0x6fc50181b304d20dcc13f837304d2324c114427f82560904079408d8062023421e826c84f70e04388856684cb27dc100425d80020802114c4a104d9087e115822903010746026823d018a125411c41af93ee05da0aac20102ce08120a5c14b06a6000411080688297052c22b8c5d04420afc1a9835102c20dcc03f8155029617440a581af05790556136825d157605520d7c353057e08ec0d781d08297087c0a5415584ca246a0a5c1550016052c0e4415586a2000403f826d06a608841b981bb057e09ec031807106260554147806e82ab088415f835303760dcc1a8800100fe09b413d867502a909ee463825c82ab0e8c03f826d04420dcc0318155118e0804010820884cb216c5f2811284bb099416d81f681a327940d7406986e609c4136806306a20f9c4f280688127031401f813280d30dcc00580c503f6042c09989dd199a2f92031c4570792024c034827b09c60d14068825d00c509ee049823904f3014c118427788ae08c4045823884e701841044093812609cc138826d0462018411e409381260132139c45704e20dcc13683e701260dcc0fd82310216022c11c823b0e52002c36589dc84e3000c15d4135992609b2086c135021905ce17880f2814f05cc053426f82e621ea064c173019109b60b98962817305cc05c413982e604e2132c17304c9080e0b98202805705cc01540bf82e602fa0e1c173038509a60b9872284cf05cc1f5417582e605d20a2c173028901ce0b9807284c705cc525407b82e601ea044c173011105560b9815484c305cc662425b82e6336a12cc1730b61094e0b985e6849305cc4b7423d82e61f1211cc173103d08c60b9874e845f05cc3fd421b82e6224a109c17311e108260b987a6840b05cc353420182e61cca0fdc17311fd07de0b9885883db05cc48b41eb82e624220eac1730c79073e0b9865c838f05cc33541c582e61c4a0dfc1730e0d06ce0b98700835b05cc3a041ab82e61e220d4c1730f6d069e0b986b6834b05cc36c41a182e61a520cec1730fb1066e0b9880c831b05cc344418b82e620fa0c0c1730ef105fe0b9881682fb05cc2de417782e61a020b8c1730c5d05be0b9862682bf05cc337414d82e61862099c1730ca104c60b98622822705cc321405582e600242288962801b12fc28082bf0019010e0b98001044604ac10e80550086258c0b380c900620c040af405582e61bb423186ea808705cc11180c9008601ec1f78001045e04aa021c173044601ec000812b043a026c05080550276010c0bf8112808704dc68284f508b2010a095c213046502ae3ab800a815302a4055412586c6002a041c4e30476020a08fc289023d024e04981aa80c70c140314123838a002a08fc2cb0f41038e4f2800a81670bf401840a7817e05bc39180a1016605da049c4e50125026622a850f014d0206288813f0299018e186806280ef08ec27180810a6901be5b68b6b074e2c32028c09909b10136085805110e632243bf80010e1a01344368c75114a1a32028c03100a221ac026886d087a042c071885b02b626a401a4051932e042a026c10b00de2144000870d10e20134315807705e205f4346877f0452280402887f280ef042c00b887310e2118c01a8c7d00160fa425e8241037617443f9807709f50136085801710e60004386804d0237044401a404d821605f43bf8bcb009904460c0803080df0004386845900de18ac118885b078e0c2c52d847b024901be085801710e621c42318459198e064c037868d0fe6074c0df822b136601b41488b4680a7014c0e3410b82e621d2003c0071111042600381ec820f001c31240f9800e29c2077c007139903a6003846081bb001c3a840d9800e1a92069c0070be903460038386814f001c27b4083800e12aa017c2cd00da00ba025c3bd001500562af81d91865003615087a080170054053850b001a020c018813b054a0bac1068ac10096002c4a7843708ed020e0538a65002901360ad885a802b21a40008743002a01840264015814e1ee4644894f009a08d43dc804d002a11dc108889902c2029c2048031010628f42008485125632ac4a34083801a0bfc18088e9050a1aaa00ac0a705260054006404d81060124026408381061ee2067c437006102de16181b48107029c2048083009b013405340838106252435c800d032611b41ab408381a2020c4a480310422075c053800d016e10dc16c82c302fa008c41140b7814e0a440be8b8108ca09c2041c0b712fa03440eb80a702fa260c06980cf0106261a069c0230019034620480a6816f322405340ad85fe00c2006c00d014f05cc4a8400d932e003200fc3010061003600080d1001a18543a2813501b2034a006c0d1003e003400b80a7191202b43e440a7803e003464480d1014e018430f40a7801a034400f80a7014202dc3e3806180c2008205bcbe5016e3132053c0d113ee1f1c5f281c7049a0afc05340d9801a322400f400d801a03640b9887e81b303640b9897681b305cc32c8755007d034e51286f6803f0034434801f01a6191409a8b9d1031034e0008745001a007c40d88770202194a00fc0d3003e25d40068877000201243a240ad815a2962069c0d3003e003462f8868803f034c00f800d0f021f1c3e787cd192e2f9433b82bf018e06ec68987cb05e20cf43e440d3803e187c0008615001a18b40248656803f)))) (q (q (ReplayFast.packedGroup 6 0x13200ac0af0006005410d81ab097e14042318372802b008400a810b01a9008600a8003031608bc0248180802b03e40018001046604640d94003800208c402680210006145c115801500b50086010810b00b208e2010c04700ae31640994003809a0d4c023801100be0174010800318b205ba010c181015e30a44fb851d0042155c16d809f0065000e008881b00f2058444f800300ea08a4160826c80bb0174026405f8022013405b817e808f013400080470216016403d817f035a02dc0d3817f00be050203dc28f008e042c02c807b08ae022c03f830304e209b2045c193020901fe045819a80f7011c03d810b00b201fc1a9824280ff011c03d82f902c2028c136830302ce08141aa81a480f7016c1e9808905f201e40b08167014609b203cc5170471011e03c805706a60be402d800100f608c4023813280f700043a281cf034a322c5cf826d02c2028a03cc0110472017600080b70461016627180d3001213b44e440478142043201ec517022a0942018c4a108e211d40e083ff042e0d0a00ec2350581004e22d8518800f0a4c20484c514ca053c64084ed0a0e00745668b7500622dbc1ab833b068e2bc40238b59007a2c840038b59007a2c840bc810317a22852003c347000201e46548007002606dc11d81f2808f0d5c19d805c807b2bc40ef8102803b32042838409052629941ab833b00f62b245b9805916d20d1c576801d16ee01745aa846f03fe00f4023812d02420b6a02ec22503ae017201ec1ff007901ee14981e3184a00d420b8ace80ef00dc0994071802201c410e8011095201dc27a812280ef12a40f8823f024613bc56f407180e20044110824880e30dcc038823704da0f9c2318011094206ec13d8663074901c61b98011044203cc0b6826d019e116c1b9846308e608340ac81f0802301bc0a58c510022023a034c06f002201c4000806880e30a04084401186e601bc0a5801104da031c0dd835100e101be124801104da0dcc037823b0002118c1f381d7055208c425081bb04f6024424182bf04960134129850505b20b6c0a4821500f50046147807700220dcc18a817280230dcc123807f0196004203bc07f06e601bc11d807704d101be03783728023004442d85f30351032e01b8231027202844fb824d019606241b9413982e2071a04cc2470392099201dc4e30132012c4fb826f097e00ea098c247027204c40d481d904120264025835b04c20dea0ecc1770dae151a0e5c37310aa03ca0b8c131009205c20e4c213014207520c4c487044e120c13d41838376058a0aeca3d06e505660dd81e0828b222c1b9414193de09b208cc5f306e504560b780a102fd042e27a810704720a0c08a8119021604f6161804c8233000427a8107079608040cd81f70a2e08ac27a8c330abe022c0ec82048217140c240810a822f20ec02d4115878a096c141410b97760dca083c4e3006e008c083837301a601bc11d81fd057e037463580f5821620ec1244009806e0024011409583660b140e24009812a09b401b800881d708cc07980eb01e9025601b8115012a0d4c22f4115822a097406e803704da057408a8167022e084c6578250822f00dc1da411584da0dcc06e8335051e059c2068c9f049503e600081c481bb00dc02d405589da00dc02a40d986060c62069c03701b9025601b8095094a129c24c80d2812b02241418123095207f415e803702b20afc24d80d9084a0192044c037004501ee09082d480e3103419a81fa806f045c27180f9040609b40c18037018e06ec1b983e7028201c2037c249009a17cc11e4037822e00dc23c81170282045c09e8117078a045404d806f022e080c0c184e301f209b411d82bd06e606ec1f38071889a2774146406f830602241d2820304da0dcc1f3806f044e122a037c20304da0dcc1f3811709c603e415e81bb000208c4037844d15b20322037c33d028900de25484a509360afc0c184e3022e03e404082030fa20d3c01b82f306ca0194038806f04d61092032c0f300f62fea01bc1830952045c15e81cb078a00dc0328189027a2ed201bc3c5023200dc04a81c88307045c1e289c7022e0f1403280ab02460a140c4411783060904101826d06e6045c110814b070a293c11881eb066a09cc0fb41eb87ce333a08bc24908da07ac08b80ee83d7080c136837308c60a4445781ea85230dcc38281fa851f0004118424181de0d4408bc1170276144a101c2f1030601fc1b9819301e601ec47781fa83c30dcc079807b0481060e141800a828304f408b413f8316080c000821b030608ca095c23d00b6280c11c4105803e09b2053c1411426086409f8001016a02fc15081e1014e137c09540a7820a078409f80a102de086400080b5017e0dcc0538a0312f204e407989ef026907860008219027e078421d4105843204fc000843b020a078608f813900860032082c219027e000405a81ad022610ec106817f051e04140f0428f827e000410c80b5017e1b3c1b941e1817e029c0f0413f878a026c09f8114851b118c0f6415f82be1fe40a6421f843e092a145c035048a2582114c0f3048a09b2095c12b045100c61908030850f0c8c01841c987460db2005c1c90015023e047800a850b0da40054283877e002a140c3b90015017e00b8056804b009402f427f802e000a0b6c8df1a550236046816c84d31dbc079422986e6) (q (ReplayFast.packedGroup 6 0x1361058002808f0e7c00140439782000a020c4c5000500fe2618002807b141c001403b801a013201bc00d059900ce0068880806303ec001402b81ee000a014c39d0005009e006822480430a9c001401d8152007c0b4401580ea02cc56d4011801a018442d400d80060a8c00a801105f20034059801f0042258400e88fc801b00840068026802300840068011004f00544914011802a0044013864f0043008408d40278006009c2be838f15b5006e25e8034802304ec398801100360d5a008c0030a16284c077801101d9009e00180011582005401a81110e99005600a800280432b04001401d8006283424c8cf48037284c0014015991207ba008ca650005003667780028017056c00140098f762a0c4ac40038002002c026800d0016004411c800d000608c4004835308b60b0c433813700c9000e006800904e20d5c0068009000611140c8884702f201aa006c00b009a00340718002801b00341a9825b001209fc1a98092801b016c0238248801300340fd8029003a09b411a8021001a002c00481ed00020554008827680130054004826d003a0ffc013801b00020d0c11c805b0462077419b401b80020024013826d003a08d40108231049206d411c401584da00740b08229046a0054005801b00220924099889f03a1009e013802b0012006c00681fa805309b40568144804f002c008802a803709b4056800d00350076006826d004e07ea00ac3530006002c01480690012016c010801d002900a60008003046227a40998021001a09b4080819b04c6009e056815c801b002c026802702660034014825b007e0312015c021058608e2014c0010016000c0148069046204941e3826d0e56016a014c239001604f40058027001a01340998be5018900361aa824904da08d40064027851e002c1238009000609b41b9802700c6023409f402784da002411c89ef00b50086005804c803b000400582bf04da00740e3814d058629740b8816f18d2237a00ec26d003a0794124401d8586002c15f8095037e31a40754015801603d2006cd2b06e5002e001821906e6002c00a824900060e94231800c803700ac1a1400b98d6008400d801d06e611740058c9304da08d451e80ad03f5008600a8248803b002c00a8c9304da000400e823304ce145c0c5401d8002002c649826d046208d452e805a803700541ab800b1926002c00a8195051200741b98001043a08c4136801b02c201f408e81bb00ce128415f833701710076136805b002a000411881670037049c28b8262802b002c00080030442006c0a383c7002a131c05d819514f203c40bd40158036002c0018cd3028e09b400a80010462059c10f401b8e620004110804104da00540fd80ad028a059c0af40158442016a005c00b01e60dcc00184bd08ce003606884fe80170864001c28f0036000c635800d002a002c48d81cf17960672005c37300060074635800b074a01dc0c4846300ae13fc05083cd049e0584038401d80b6006c00e816102ce09b400a80570266072c09b84590041007602b8015173e04ca006c003016a000c006811f0037006c11c400d8006029c0d78003001611b400e81a90192003200ec01d069e008605881fa803b0054099401b802a08ac02b8ba50265005600a8037047200540298015001611b4001808106ad005600180150876083402184750015005600a808900360dcc649812a8037002c08880f2802b0054005826d046a226200ac26d02ce016a005c00b0542000a005c01b0016005414781610079006e12480030016088400d826d002a0a3c0b084e301ce1f54098803b0132036402b401b80060104124401580061cc4124400b800609243ea8003049201041368001001606b411081a702ce264c1d08b1e801700544c9800a802b09243ea800280170924001804104da007c11087310002088c1bf80bf012e0de4160802702ce0594240848906ba0d7c114825903b606c405d8545030e04a40d940038006002c1244013803e0072005c04d0026005402b801b051e0dcc00584630142094401082c3058e05f45d28c59013a21040b184870052112c17781f502ae153c2b28825090610b407e84fe804314042418ba480170dcc0b781d5032e012c005401580060dcc00a885b00e600840378d07034d00860bf800110b6004c0898101035900561b9801308c60054010817d02de00040df8ba5022a2e7c62c809d045a058c01482fb021e11d42b181f88043013400dc00300de045c026837308c630a40008231057e004c001806f1a0e05d40bb81830b75005600982a9026600040e1401380020dcc009826d0042118c11a847080270084018803301ba0054085801b0402066c10281970026048a00dc10b00360b0c0de800a803703740c68179003500c601980dd002a00840d081f7045e00040e2851702c20dcc23180310037116c427818f00360be446680aa8063071428b80ff006209b2019c0330099011e13e837280670dcc13e8020802b0004019827906e600cc010805b008e005402a83e702690156019802108c60ada023c37305ca03ca019c001006608bc0018021008e063410880b908e9011e010819304da011c07988df08ca2b5c0b08a210ae1011e01981bf00f200cc0df822f002a05841678a6f013613e42ad403380aa041a010c003049100560018249002a0dcc06e84631a0e) (ReplayFast.packedGroup 4 0x247400080110e69002e01f803109de002c002838f00ae129466e8122801700141c7800700e2002c48d800f000200343a2400f8fae004c3e9400d923625640098049006500260148004800f011c002c05f00760154003800504ae19b414385ae800b00140d18008800b0014003c00f000e00ac24d804309de13b402f8053005e0134035835700e605ac02e88f303320032007c05f0056127402d4009809a006401a400780be014c0038037004601ca003c02b093a07f4035802700be00bc0008007001e0334000802f00be0134016818502a20032003c0010056126c02184ef00be04bc017804d037206c406d81cd03d20024033800700ca09140a9400980a6017c026806b007600d400483dd00da018a017c02b093a010c01784ed0932214c5e9820680db0ccc1438a5280c72e2c5c48b8f1696111c199402f80561264429804309da331c02f81d300da00dc000804309da00ac24c820702c22d9c59f8b5f088e1d2c28b82e30eed001e031801f00cd000e0038002801b00340174017802e000a039c00d028501c60f3800280db0034036406f97de000a035c2e1000501a600682ce80cf00343b94065801a1dd2031c00d01490186640800280bf2fb4001405d8a2a000a02dc00d0fa1016660a800280af303c0014055801a0b42029c2550005))) (q (ReplayFast.packedGroup 3 0xe401d820f051500260038005000201040378029071e02a400e816900260a2c160400780020014030800309da035c02780e100a2081a000c03b0002016401a8001002e04443e18c2908ce25aa000c00b001a000401a803b000e25843de8465058a01545b34007806a007c1228a28800300ec006800b0002001c00f8009006a091451e874a80130034003801f0012002c01a82450182001c002800d003e002c1c78035048a28f405e806f092e00f436080e90c99001e3de80010e8e01bc24d800d000e00240058a5912a60b1400d83cd001e0c4c47b801501660d0c17185570a0200945b7400f8096048a006c0090f52) (q (ReplayFast.packedGroup 2 0x40018005000201040ca80c2800b00040028045000500160008041000a001c00580d701be067c2c189e10011002e0018000800f000400380030002010400280d70346160c4f082750013020c0344007800201040378005000e00245678b5b01ae03840728b0515fe2c6c0438085170200045828b7f04be) (ReplayFast.packedGroup 0 0x42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20365 : (runProg 6 (evenMask 217) (s20365,get4 s20365 0) p20365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h94 h100 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have good : Claims4 f s20365 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5524 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),(R Z6208 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4679 u117 117)⟩,⟨⟨(R u7 Z339 7),Z5632,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1421,(R Z6512 u101 101),Z1421,Z1421⟩,(R u57 Z2940 57),Z5220⟩,⟨⟨Z653,Z5725,Z653,Z653⟩,⟨Z1726,(R Z7142 u111 111),Z1726,Z1726⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5325⟩,⟨⟨Z908,(R Z5828 u117 117),Z908,Z908⟩,⟨Z2164,(R (R (R Z7768 u28 28) u116 116) u119 119),Z2164,Z2164⟩,Z3823,Z5435⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5560,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1223,(R (R Z6288 u77 77) u116 116),Z1223,Z1223⟩,Z2632,Z4961⟩,⟨⟨Z459,(R (R (R Z5663 u43 43) u100 100) u107 107),Z459,Z459⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6596 u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u121 Z2959 121),(R Z5255 u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R (R Z7529 u28 28) u116 116),Z1822,Z1822⟩,Z3323,(R Z5358 u100 100)⟩,⟨⟨(R u84 Z1001 84),(R Z5858 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7813 u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z4227,(R (R Z5455 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5588 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),(R Z6374 u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2683,Z5016⟩,⟨⟨Z485,(R Z5681 u100 100),Z485,Z485⟩,⟨Z1554,(R (R Z6704 u111 111) u116 116),Z1554,Z1554⟩,(R u57 Z3033 57),(R (R (R Z5281 u43 43) u107 107) u117 117)⟩,⟨⟨(R u76 Z803 76),(R Z5783 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7648 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3388,Z5380⟩,⟨⟨Z1038,(R Z5992 u28 28),Z1038,Z1038⟩,(R u126 Z2386 126),(R (R Z4435 u43 43) u107 107),(R (R (R Z5477 u43 43) u107 107) u117 117)⟩⟩,⟨⟨⟨Z269,Z5611,Z269,Z269⟩,⟨Z1352,Z6450,Z1352,Z1352⟩,Z2826,Z5045⟩,⟨⟨(R u76 Z587 76),(R (R Z5702 u100 100) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1638,(R Z6879 u116 116),Z1638,Z1638⟩,(R u126 (R u121 Z3156 121) 126),Z5301⟩,⟨⟨Z864,(R (R Z5804 u43 43) u107 107),Z864,Z864⟩,⟨(R Z2105 u43 43),(R Z7737 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3519,Z5406⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6056,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R Z2503 u111 111),(R (R Z4595 u43 43) u107 107),Z5497⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5529 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),(R Z6232 u119 119),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2596,(R Z4715 u117 117)⟩,⟨⟨(R u1 Z392 1),(R Z5643 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1425 84),(R Z6532 u119 119),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u57 Z2947 57),Z5233⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5736,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1746,(R (R Z7297 u28 28) u77 77),Z1746,Z1746⟩,(R u126 Z3302 126),(R Z5340 u100 100)⟩,⟨⟨(R Z938 u20 20),(R Z5833 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2186,(R (R Z7776 u99 99) u101 101),Z2186,Z2186⟩,Z4055,Z5441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5564,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1239 57),(R Z6312 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2663 u99 99) u116 116),(R Z4979 u100 100)⟩,⟨⟨(R u76 Z470 76),(R Z5667 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1447,(R Z6622 u116 116),Z1447,Z1447⟩,(R u121 Z2963 121),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),Z5763,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1832,(R Z7538 u119 119),Z1832,Z1832⟩,Z3351,Z5363⟩,⟨⟨(R u84 Z1008 84),Z5866,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2313,(R (R Z4279 u43 43) u107 107),(R (R Z5464 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5592 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1296,Z6404,Z1296,Z1296⟩,Z2738,(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5687 u100 100),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u63 Z1566 63),(R (R Z6841 u28 28) u99 99),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z3069 u107 107) u127 127),Z5287⟩,⟨⟨(R u1 Z817 1),(R (R Z5790 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1966 104),Z7652,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3427,(R (R Z5385 u43 43) u107 107)⟩,⟨⟨Z1049,(R Z6008 u101 101),Z1049,Z1049⟩,(R u126 Z2393 126),Z4523,Z5482⟩⟩,⟨⟨⟨Z293,(R (R Z5617 u43 43) u107 107),Z293,Z293⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6466 u99 99),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u63 Z2840 63),(R Z5052 u117 117)⟩,⟨⟨(R u76 Z593 76),Z5709,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1655 u94 94),(R Z6936 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u126 Z3198 126),(R Z5307 u117 117)⟩,⟨⟨(R Z885 u20 20),(R (R Z5809 u43 43) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z7741 u28 28) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3546,Z5415⟩,⟨⟨Z1105,Z6068,Z1105,Z1105⟩,(R u57 Z2518 57),(R (R Z4615 u43 43) u107 107),(R Z5503 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1197,(R Z6248 u77 77),Z1197,Z1197⟩,Z2611,Z4935⟩,⟨⟨(R u1 Z405 1),(R Z5648 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1429 84),(R (R Z6560 u28 28) u111 111),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2951 121),(R Z5243 u117 117)⟩,⟨⟨Z693,Z5744,Z693,Z693⟩,⟨Z1758,(R (R Z7367 u77 77) u111 111),Z1758,Z1758⟩,(R u126 Z3306 126),(R Z5348 u117 117)⟩,⟨⟨(R u84 Z945 84),Z5844,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2253,(R (R Z7785 u101 101) u116 116),Z2253,Z2253⟩,Z4079,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),(R Z6340 u111 111),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2668,(R Z4992 u100 100)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z6646 u99 99) u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u126 (R u121 Z2997 121) 126),Z5272⟩,⟨⟨Z761,Z5769,Z761,Z761⟩,⟨Z1876,(R (R Z7595 u28 28) u116 116),Z1876,Z1876⟩,Z3359,Z5370⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5958,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4305,Z5468⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5599 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6418,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5027 u43 43) u107 107)⟩,⟨⟨(R u76 Z577 76),(R Z5691 u100 100),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z6848,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5292⟩,⟨⟨(R u65 Z840 65),(R (R Z5794 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z7659 u119 119),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z3469,Z5390⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z6024 u116 116),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R (R Z2423 u39 39) u43 43),Z4543,Z5486⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z5621 u43 43) u107 107) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1384,(R Z6484 u111 111),Z1384,Z1384⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5209⟩,⟨⟨(R u76 Z598 76),Z5715,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1672 1),(R (R Z6999 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3204 126),Z5316⟩,⟨⟨Z897,Z5818,Z897,Z897⟩,⟨Z2138,(R (R Z7750 u28 28) u99 99),Z2138,Z2138⟩,Z3645,Z5423⟩,⟨⟨(R Z1124 u94 94),(R Z6094 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2541 121),Z4639,Z5511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5551 u43 43) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u20 20),(R Z6264 u77 77),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2620,Z4950⟩,⟨⟨(R Z436 u77 77),(R Z5656 u100 100),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1433,Z6572,Z1433,Z1433⟩,(R u121 Z2955 121),(R (R (R Z5249 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R (R Z5753 u43 43) u107 107),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨(R Z1764 u100 100),(R (R Z7451 u28 28) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z3319,(R (R (R Z5354 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5853 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2280,(R (R Z7795 u111 111) u119 119),Z2280,Z2280⟩,Z4099,(R (R Z5450 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5579,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1271 121),Z6354,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2674,(R Z4997 u100 100)⟩,⟨⟨(R u76 Z481 76),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z6664 u101 101) u111 111),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,(R u57 Z3020 57),(R (R Z5277 u43 43) u107 107)⟩,⟨⟨(R Z779 u12 12),(R Z5775 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1897 u39 39),(R Z7603 u116 116),(R Z1897 u39 39),(R Z1897 u39 39)⟩,Z3382,Z5375⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5982,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u126 Z2377 126),(R Z4405 u117 117),(R (R Z5473 u43 43) u107 107)⟩⟩,⟨⟨⟨Z247,Z5606,Z247,Z247⟩,⟨Z1338,(R Z6440 u111 111),Z1338,Z1338⟩,(R u126 Z2815 126),Z5034⟩,⟨⟨(R u76 Z582 76),(R Z5696 u100 100),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6859,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z3119 u116 116),Z5296⟩,⟨⟨(R u65 Z849 65),(R (R Z5799 u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R (R Z7695 u28 28) u116 116),Z2083,Z2083⟩,Z3500,Z5400⟩,⟨⟨Z1077,Z6044,Z1077,Z1077⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4567,Z5492⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5627,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1390,(R Z6496 u28 28),Z1390,Z1390⟩,(R u104 Z2920 104),Z5215⟩,⟨⟨Z620,(R (R Z5720 u43 43) u107 107),Z620,Z620⟩,⟨Z1712,(R Z7008 u119 119),Z1712,Z1712⟩,(R u63 Z3229 63),Z5320⟩,⟨⟨(R u84 Z903 84),Z5823,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7764 u28 28) u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3706,Z5429⟩,⟨⟨(R u7 Z1132 7),(R Z6172 u77 77),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2560,(R Z4659 u117 117),(R Z5517 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5525 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),(R Z6212 u101 101),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4683⟩,⟨⟨(R u7 Z340 7),Z5636,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1422 84),(R Z6524 u111 111),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u57 Z2941 57),(R Z5223 u100 100)⟩,⟨⟨Z654,Z5730,Z654,Z654⟩,⟨Z1729,(R (R Z7254 u28 28) u111 111),Z1729,Z1729⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5328 u100 100)⟩,⟨⟨Z909,Z5829,Z909,Z909⟩,⟨Z2177,Z7772,Z2177,Z2177⟩,Z3854,Z5437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5561,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1226 84),(R (R Z6292 u77 77) u119 119),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2660 u99 99) u116 116) u119 119),Z4964⟩,⟨⟨Z460,(R Z5664 u100 100),Z460,Z460⟩,⟨(R u84 Z1438 84),(R Z6600 u119 119),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u121 Z2960 121),(R Z5256 u100 100)⟩,⟨⟨(R u7 Z716 7),(R (R Z5758 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1826,(R (R Z7530 u28 28) u119 119),Z1826,Z1826⟩,Z3325,(R (R Z5359 u100 100) u117 117)⟩,⟨⟨(R u84 Z1002 84),Z5860,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2295,(R (R Z7817 u116 116) u119 119),Z2295,Z2295⟩,(R Z4239 u117 117),Z5457⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6380 u101 101),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2692 u20 20),Z5019⟩,⟨⟨Z486,(R Z5682 u100 100),Z486,Z486⟩,⟨(R u63 Z1557 63),(R (R Z6708 u111 111) u119 119),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 Z3046 121),(R (R Z5282 u43 43) u107 107)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5784 u117 117),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z7649 u28 28) u111 111),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3422,(R (R Z5382 u43 43) u107 107)⟩,⟨⟨Z1041,Z5998,Z1041,Z1041⟩,(R u126 Z2388 126),Z4439,(R (R Z5478 u43 43) u107 107)⟩⟩,⟨⟨⟨Z270,Z5612,Z270,Z270⟩,⟨Z1358,Z6452,Z1358,Z1358⟩,(R u63 Z2827 63),(R Z5047 u117 117)⟩,⟨⟨(R u76 Z588 76),(R (R Z5703 u100 100) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1640,(R Z6891 u28 28),Z1640,Z1640⟩,(R u126 (R u121 Z3157 121) 126),(R Z5303 u117 117)⟩,⟨⟨Z869,(R (R Z5805 u43 43) u107 107),Z869,Z869⟩,⟨(R u121 Z2115 121),(R (R Z7738 u28 28) u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3521,Z5409⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6058,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2507,(R (R Z4603 u43 43) u107 107),(R Z5499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5530 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),(R Z6236 u77 77),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2607 u116 116),Z4723⟩,⟨⟨(R u1 Z396 1),Z5644,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u76 Z1426 76),(R (R Z6542 u28 28) u99 99),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5235 u100 100)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5738,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1755,(R (R Z7337 u77 77) u101 101),Z1755,Z1755⟩,(R u126 Z3303 126),Z5341⟩,⟨⟨(R Z940 u20 20),Z5835,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2187,(R Z7778 u99 99),Z2187,Z2187⟩,Z4059,(R Z5443 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1242 57),Z6316,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R Z4982 u43 43) u107 107)⟩,⟨⟨Z472,(R (R Z5668 u100 100) u117 117),Z472,Z472⟩,⟨Z1461,(R Z6628 u119 119),Z1461,Z1461⟩,(R u121 Z2964 121),Z5269⟩,⟨⟨(R u7 Z723 7),(R Z5764 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R (R Z7590 u28 28) u99 99),Z1833,Z1833⟩,Z3352,Z5365⟩,⟨⟨(R u84 Z1010 84),(R Z5869 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4291,Z5465⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5593 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6408,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z5024 u43 43) u107 107)⟩,⟨⟨(R u76 Z522 76),(R Z5688 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1580,(R Z6844 u28 28),Z1580,Z1580⟩,Z3071,(R Z5288 u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5791 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,(R Z7653 u99 99),Z1968,Z1968⟩,Z3443,(R (R (R Z5386 u43 43) u107 107) u117 117)⟩,⟨⟨Z1054,Z6014,Z1054,Z1054⟩,(R u126 Z2394 126),Z4527,Z5483⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5618 u43 43) u107 107),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1372,(R Z6468 u99 99),Z1372,Z1372⟩,(R u63 Z2843 63),Z5054⟩,⟨⟨(R u76 Z595 76),Z5710,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1658 u94 94),(R Z6976 u101 101),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u126 Z3200 126),(R Z5308 u117 117)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 Z2128 121),(R (R Z7742 u28 28) u101 101),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3547,(R Z5419 u100 100)⟩,⟨⟨Z1108,(R Z6074 u99 99),Z1108,Z1108⟩,(R u57 Z2524 57),Z4621,(R Z5504 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1198,(R Z6252 u77 77),Z1198,Z1198⟩,(R Z2612 u116 116),(R Z4940 u100 100)⟩,⟨⟨(R u65 Z415 65),Z5650,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1430 76),(R (R Z6562 u28 28) u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u121 Z2952 121),Z5244⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z5745,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R Z1759 u100 100),(R (R Z7392 u77 77) u111 111),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z3315 u127 127),Z5350⟩,⟨⟨(R u84 Z947 84),Z5845,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2254,(R Z7791 u111 111),Z2254,Z2254⟩,(R (R Z4087 u43 43) u107 107),(R Z5447 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5575,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1265 121),(R Z6342 u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2669,(R (R (R Z4993 u43 43) u100 100) u107 107)⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6648 u99 99) u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5273 u117 117)⟩,⟨⟨Z772,(R Z5770 u117 117),Z772,Z772⟩,⟨Z1877,(R (R Z7596 u28 28) u119 119),Z1877,Z1877⟩,Z3372,Z5371⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5968 u77 77),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z2342 u101 101) u111 111),Z4307,(R Z5469 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5600,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1322,(R Z6422 u99 99),Z1322,Z1322⟩,(R u126 Z2809 126),Z5029⟩,⟨⟨(R u76 Z578 76),(R Z5693 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z6853 u111 111),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5293⟩,⟨⟨(R u65 Z843 65),(R (R Z5796 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z7682 u111 111),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z3488,Z5395⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6026 u119 119),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2454,Z4547,Z5488⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5622 u43 43) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1385,(R Z6486 u116 116),Z1385,Z1385⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5210 u100 100)⟩,⟨⟨Z606,(R (R Z5717 u43 43) u107 107),Z606,Z606⟩,⟨(R u65 Z1694 65),(R (R Z7000 u28 28) u119 119),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z3205 126),Z5317⟩,⟨⟨Z899,(R Z5819 u117 117),Z899,Z899⟩,⟨Z2140,(R (R (R Z7751 u28 28) u99 99) u111 111),Z2140,Z2140⟩,Z3649,Z5425⟩,⟨⟨(R Z1126 u94 94),(R Z6100 u119 119),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2542 121),Z4641,(R (R Z5512 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5552 u43 43) u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1207 u20 20),(R (R Z6268 u77 77) u99 99),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2623,(R Z4954 u100 100)⟩,⟨⟨Z440,(R Z5657 u100 100),Z440,Z440⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6576 u99 99),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u121 Z2956 121),(R Z5250 u100 100)⟩,⟨⟨(R Z704 u94 94),(R (R Z5754 u43 43) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1788 u39 39),(R (R Z7452 u28 28) u119 119),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3320,(R Z5355 u100 100)⟩,⟨⟨(R u84 Z997 84),Z5854,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u76 Z2281 76),(R (R Z7796 u116 116) u119 119),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R Z4107 u117 117),(R Z5451 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5581 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),Z6358,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2677,(R Z4999 u100 100)⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5677 u43 43) u100 100) u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1497 u77 77) u94 94),(R (R Z6668 u101 101) u116 116),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,(R u57 Z3022 57),(R (R Z5278 u43 43) u107 107)⟩,⟨⟨(R u76 Z796 76),Z5777,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1924,(R Z7604 u119 119),Z1924,Z1924⟩,Z3384,Z5377⟩,⟨⟨Z1023,Z5984,Z1023,Z1023⟩,(R u126 Z2380 126),(R Z4407 u117 117),(R (R Z5474 u43 43) u107 107)⟩⟩,⟨⟨⟨Z263,(R (R Z5608 u43 43) u107 107),Z263,Z263⟩,⟨(R Z1339 u94 94),(R Z6442 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2816 126),Z5037⟩,⟨⟨(R u76 Z583 76),(R (R Z5698 u100 100) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6861 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z3120,Z5298⟩,⟨⟨(R u65 Z854 65),(R (R Z5800 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2089 57),(R (R Z7696 u28 28) u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3501,Z5401⟩,⟨⟨Z1079,Z6046,Z1079,Z1079⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4579,Z5494⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5628 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z6500,Z1391,Z1391⟩,(R u104 Z2924 104),Z5217⟩,⟨⟨Z623,(R (R (R Z5721 u43 43) u107 107) u117 117),Z623,Z623⟩,⟨Z1717,(R (R Z7058 u28 28) u77 77),Z1717,Z1717⟩,(R u63 Z3230 63),Z5322⟩,⟨⟨(R u84 Z904 84),(R Z5824 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7765 u28 28) u119 119),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3754,(R Z5431 u100 100)⟩,⟨⟨(R u7 Z1135 7),Z6176,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2563,Z4663,Z5519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5526 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z6224 u111 111),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4687⟩,⟨⟨(R u7 Z342 7),(R Z5639 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1423 76),(R Z6526 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u57 Z2945 57),Z5230⟩,⟨⟨Z657,Z5733,Z657,Z657⟩,⟨Z1743,(R (R Z7256 u28 28) u119 119),Z1743,Z1743⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z5336 u117 117)⟩,⟨⟨Z915,Z5830,Z915,Z915⟩,⟨Z2183,(R Z7773 u111 111),Z2183,Z2183⟩,Z3866,Z5438⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5562 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1232 u72 72) u87 87),Z6304,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R (R Z2661 u116 116) u119 119),(R Z4967 u100 100)⟩,⟨⟨(R u76 Z467 76),(R Z5665 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),(R Z6602 u99 99),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2961 121),(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R u7 Z719 7),(R (R Z5759 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,Z7531,Z1827,Z1827⟩,Z3326,(R Z5360 u100 100)⟩,⟨⟨(R u84 Z1004 84),(R Z5863 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2306,(R (R Z7828 u99 99) u116 116),Z2306,Z2306⟩,Z4245,Z5459⟩⟩,⟨⟨⟨Z141,(R Z5590 u100 100),Z141,Z141⟩,⟨Z1282,(R Z6394 u116 116),Z1282,Z1282⟩,Z2731,(R (R Z5021 u43 43) u107 107)⟩,⟨⟨Z491,(R Z5684 u100 100),Z491,Z491⟩,⟨(R u63 Z1560 63),(R (R Z6710 u116 116) u119 119),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 Z3048 121),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨Z811,Z5786,Z811,Z811⟩,⟨(R u104 Z1962 104),(R (R Z7650 u28 28) u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3424,(R (R Z5383 u43 43) u107 107)⟩,⟨⟨Z1044,(R Z6002 u99 99),Z1044,Z1044⟩,(R u126 Z2390 126),(R Z4455 u117 117),(R (R Z5479 u43 43) u107 107)⟩⟩,⟨⟨⟨Z290,(R Z5613 u117 117),Z290,Z290⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6456 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u63 Z2830 63),Z5048⟩,⟨⟨(R u76 Z590 76),(R Z5705 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1653 u94 94),(R (R Z6922 u28 28) u77 77),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u126 Z3195 126),Z5304⟩,⟨⟨Z871,(R (R (R Z5807 u43 43) u107 107) u117 117),Z871,Z871⟩,⟨(R u121 Z2117 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3524,Z5410⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6060,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u57 Z2509 57),(R (R (R Z4607 u43 43) u107 107) u117 117),Z5500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5540,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R Z6240 u77 77),Z1182,Z1182⟩,(R Z2608 u116 116),(R Z4925 u100 100)⟩,⟨⟨(R u1 Z398 1),Z5645,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R (R Z6544 u28 28) u99 99),Z1427,Z1427⟩,(R u121 Z2949 121),(R (R Z5238 u43 43) u107 107)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5741,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1756,(R (R Z7354 u28 28) u77 77),Z1756,Z1756⟩,(R u126 Z3304 126),(R (R Z5343 u43 43) u107 107)⟩,⟨⟨(R Z942 u20 20),(R Z5839 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2188,(R (R Z7780 u99 99) u116 116),Z2188,Z2188⟩,Z4063,(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5570,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1244 57),Z6318,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2665 u99 99) u119 119),Z4983⟩,⟨⟨Z473,(R Z5669 u100 100),Z473,Z473⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6638 u99 99),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 (R u121 Z2992 121) 126),Z5270⟩,⟨⟨(R u7 Z725 7),Z5765,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,(R Z7593 u28 28),Z1834,Z1834⟩,Z3353,Z5366⟩,⟨⟨(R u84 Z1013 84),Z5954,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4299 u117 117),Z5466⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5595 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6412 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z5025 u43 43) u107 107) u117 117)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5689 u100 100) u117 117),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z6846 u28 28) u116 116),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,Z3079,Z5289⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1975 u101 101),Z7656,(R Z1975 u101 101),(R Z1975 u101 101)⟩,Z3445,(R (R Z5387 u43 43) u107 107)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6020 u111 111),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u63 Z2404 63),Z4531,(R Z5484 u117 117)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5619 u43 43) u107 107),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1373,(R Z6472 u101 101),Z1373,Z1373⟩,Z2878,Z5205⟩,⟨⟨(R u76 Z596 76),Z5712,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,(R (R Z6994 u28 28) u99 99),Z1659,Z1659⟩,(R u126 Z3201 126),Z5310⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z2131 u107 107),(R (R Z7745 u28 28) u111 111),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3613,Z5421⟩,⟨⟨Z1114,(R Z6080 u101 101),Z1114,Z1114⟩,(R u57 Z2525 57),Z4623,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1202,(R (R Z6256 u28 28) u77 77),Z1202,Z1202⟩,Z2613,Z4944⟩,⟨⟨(R u65 Z422 65),(R Z5653 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1431 84),(R (R Z6566 u28 28) u119 119),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2953 121),Z5245⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R Z5748 u117 117),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R Z1760 u100 100),(R (R Z7446 u28 28) u99 99),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3317,(R Z5352 u100 100)⟩,⟨⟨(R u84 Z952 84),(R Z5847 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2256,(R Z7793 u119 119),Z2256,Z2256⟩,Z4091,(R Z5448 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5577 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1268 121),(R Z6348 u119 119),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2671,(R Z4995 u100 100)⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1484,(R (R Z6650 u99 99) u119 119),Z1484,Z1484⟩,Z3018,Z5274⟩,⟨⟨Z774,Z5772,Z774,Z774⟩,⟨Z1879,Z7597,Z1879,Z1879⟩,Z3373,(R (R Z5373 u43 43) u107 107)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5974,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R (R Z2345 u77 77) u101 101) u111 111),Z4343,Z5470⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5601,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1336 u94 94),(R Z6424 u99 99),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u126 Z2812 126),Z5031⟩,⟨⟨(R u76 Z579 76),(R (R Z5694 u100 100) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1606,(R Z6855 u119 119),Z1606,Z1606⟩,Z3116,(R Z5294 u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z5797 u43 43) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z2070 104),(R (R Z7690 u28 28) u99 99),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3489,Z5398⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z6028 u119 119),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,Z2461,(R (R Z4555 u43 43) u107 107),(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5623 u43 43) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1388,(R Z6492 u119 119),Z1388,Z1388⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z5213 u43 43) u107 107)⟩,⟨⟨Z609,(R (R Z5718 u43 43) u107 107),Z609,Z609⟩,⟨(R u65 Z1695 65),Z7001,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z3207 126),(R (R Z5318 u43 43) u107 107)⟩,⟨⟨(R u84 Z901 84),Z5820,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2145,(R (R (R Z7752 u28 28) u99 99) u116 116),Z2145,Z2145⟩,Z3651,Z5426⟩,⟨⟨(R Z1127 u94 94),Z6138,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2547 121),Z4643,Z5515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5554 u43 43) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1219 84),(R (R Z6272 u77 77) u101 101),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2626,(R (R Z4957 u43 43) u107 107)⟩,⟨⟨Z446,(R Z5658 u100 100),Z446,Z446⟩,⟨(R u84 Z1435 84),(R Z6580 u101 101),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2957 121),(R Z5251 u100 100)⟩,⟨⟨(R u7 Z707 7),(R (R Z5755 u43 43) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1820,(R Z7509 u111 111),Z1820,Z1820⟩,Z3321,(R Z5356 u100 100)⟩,⟨⟨(R u84 Z998 84),Z5855,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u76 Z2284 76),(R Z7799 u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z4111,(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5582 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),(R Z6364 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2678,Z5010⟩,⟨⟨Z483,(R (R (R Z5678 u43 43) u100 100) u107 107),Z483,Z483⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z6672 u101 101) u119 119),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨(R u76 Z797 76),(R Z5779 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z7627 u111 111),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3385,(R Z5378 u117 117)⟩,⟨⟨Z1025,Z5988,Z1025,Z1025⟩,(R u126 Z2382 126),Z4413,(R (R Z5475 u43 43) u107 107)⟩⟩,⟨⟨⟨Z267,Z5609,Z267,Z267⟩,⟨(R Z1340 u94 94),(R Z6446 u119 119),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u126 Z2818 126),Z5040⟩,⟨⟨(R u76 Z584 76),(R Z5699 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6865 u99 99),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z3121 u116 116),(R Z5299 u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5802 u43 43) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2091 57),(R (R Z7734 u28 28) u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3503,Z5403⟩,⟨⟨Z1082,Z6052,Z1082,Z1082⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4583,(R Z5495 u117 117)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5629,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,(R Z6506 u99 99),Z1392,Z1392⟩,(R (R Z2926 u116 116) u119 119),(R Z5218 u117 117)⟩,⟨⟨Z625,(R (R Z5722 u43 43) u107 107),Z625,Z625⟩,⟨Z1723,(R Z7072 u28 28),Z1723,Z1723⟩,(R u63 Z3231 63),(R Z5323 u117 117)⟩,⟨⟨(R u84 Z905 84),Z5825,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z7766 u28 28) u111 111) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3756,Z5433⟩,⟨⟨(R u7 Z1137 7),Z6188,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2564,Z4665,(R Z5522 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5527 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),(R Z6226 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4711 u117 117)⟩,⟨⟨(R u1 Z389 1),Z5641,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1424,(R Z6528 u116 116),Z1424,Z1424⟩,(R u57 Z2946 57),(R Z5231 u117 117)⟩,⟨⟨Z663,Z5735,Z663,Z663⟩,⟨Z1744,(R Z7287 u111 111),Z1744,Z1744⟩,(R u126 Z3301 126),Z5338⟩,⟨⟨Z917,(R Z5832 u117 117),Z917,Z917⟩,⟨Z2185,(R Z7774 u116 116),Z2185,Z2185⟩,Z3868,(R Z5439 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,Z6308,Z1235,Z1235⟩,(R (R (R Z2662 u99 99) u116 116) u119 119),Z4977⟩,⟨⟨(R u76 Z469 76),(R Z5666 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6614,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u121 Z2962 121),Z5266⟩,⟨⟨(R u7 Z720 7),Z5761,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,(R Z7536 u111 111),Z1828,Z1828⟩,Z3327,(R Z5361 u100 100)⟩,⟨⟨(R u84 Z1007 84),(R Z5864 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2310,Z4247,Z5462⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5591 u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1288,(R Z6400 u119 119),Z1288,Z1288⟩,Z2735,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨(R Z514 u12 12),(R Z5685 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1562 63),(R (R Z6712 u116 116) u119 119),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u121 Z3059 121),Z5285⟩,⟨⟨(R u1 Z814 1),(R (R Z5789 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1963 104),(R (R Z7651 u28 28) u119 119),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3425,(R (R Z5384 u43 43) u107 107)⟩,⟨⟨Z1046,(R Z6004 u99 99),Z1046,Z1046⟩,(R u126 Z2391 126),Z4459,Z5481⟩⟩,⟨⟨⟨Z291,Z5615,Z291,Z291⟩,⟨(R (R Z1364 u28 28) u155 155),Z6460,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u63 Z2836 63),Z5049⟩,⟨⟨(R u76 Z591 76),(R (R Z5708 u43 43) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1654 u94 94),(R (R Z6926 u77 77) u101 101),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u126 Z3197 126),Z5305⟩,⟨⟨Z882,(R (R Z5808 u43 43) u107 107),Z882,Z882⟩,⟨(R u121 Z2119 121),(R (R Z7740 u28 28) u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3545,(R Z5413 u117 117)⟩,⟨⟨Z1103,(R Z6064 u28 28),Z1103,Z1103⟩,(R u57 Z2512 57),(R (R Z4613 u43 43) u107 107),Z5501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5544,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1191,(R Z6244 u77 77),Z1191,Z1191⟩,(R Z2610 u116 116),Z4932⟩,⟨⟨(R u1 Z404 1),(R Z5647 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z6546 u28 28) u101 101),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u121 Z2950 121),Z5239⟩,⟨⟨Z689,(R Z5743 u117 117),Z689,Z689⟩,⟨Z1757,(R (R (R Z7359 u28 28) u77 77) u111 111),Z1757,Z1757⟩,(R u126 Z3305 126),Z5346⟩,⟨⟨Z943,(R Z5843 u117 117),Z943,Z943⟩,⟨Z2242,(R (R Z7781 u99 99) u119 119),Z2242,Z2242⟩,Z4071,(R (R (R Z5445 u43 43) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5573 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1245 57),(R Z6328 u101 101),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2667,Z4989⟩,⟨⟨Z476,(R Z5670 u100 100),Z476,Z476⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z6644 u99 99) u111 111),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 (R u121 Z2996 121) 126),Z5271⟩,⟨⟨Z758,Z5766,Z758,Z758⟩,⟨Z1838,(R (R Z7594 u28 28) u111 111),Z1838,Z1838⟩,Z3357,(R Z5369 u117 117)⟩,⟨⟨(R u84 Z1017 84),Z5956,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4303,Z5467⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5596 u100 100),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6416,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z5026 u43 43) u107 107)⟩,⟨⟨(R u76 Z574 76),(R Z5690 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z6847 u28 28) u119 119),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5290⟩,⟨⟨(R u1 Z830 1),(R (R Z5793 u43 43) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z7658 u116 116),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z3446,(R (R Z5388 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z6022 u116 116),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R u63 Z2411 63),(R Z4539 u117 117),Z5485⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5620 u43 43) u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1379,Z6480,Z1379,Z1379⟩,Z2885,Z5206⟩,⟨⟨(R u76 Z597 76),Z5714,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1666 1),(R Z6997 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z3202 126),(R Z5315 u100 100)⟩,⟨⟨(R u84 Z894 84),(R (R Z5814 u43 43) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2136,(R (R Z7746 u28 28) u116 116),Z2136,Z2136⟩,Z3642,(R (R Z5422 u43 43) u107 107)⟩,⟨⟨(R Z1123 u94 94),(R Z6092 u111 111),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 Z2535 121),Z4627,(R Z5509 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5549,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u20 20),(R Z6260 u77 77),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2619,Z4947⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5654 u43 43) u100 100) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1432 76),(R (R Z6568 u28 28) u119 119),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u121 Z2954 121),(R Z5248 u100 100)⟩,⟨⟨(R (R Z702 u77 77) u94 94),Z5750,(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨(R Z1762 u100 100),(R Z7449 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3318,(R Z5353 u100 100)⟩,⟨⟨Z958,(R Z5848 u117 117),Z958,Z958⟩,⟨Z2259,(R (R Z7794 u111 111) u116 116),Z2259,Z2259⟩,Z4095,(R Z5449 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5578,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1270 121),Z6352,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2672,(R Z4996 u100 100)⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1495 u94 94),(R (R Z6652 u99 99) u119 119),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u63 (R u57 Z3019 57) 63),Z5275⟩,⟨⟨Z778,Z5774,Z778,Z778⟩,⟨(R Z1894 u39 39),(R Z7598 u99 99),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3375,Z5374⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5978,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R (R Z2347 u77 77) u101 101) u111 111),(R (R Z4387 u43 43) u107 107),Z5471⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5603,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1337 u94 94),(R Z6428 u101 101),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u126 Z2813 126),Z5033⟩,⟨⟨(R u76 Z581 76),(R Z5695 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1614,(R Z6856 u99 99),Z1614,Z1614⟩,(R Z3118 u116 116),Z5295⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z7693 u28 28),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,Z3498,(R Z5399 u117 117)⟩,⟨⟨Z1076,(R Z6040 u77 77),Z1076,Z1076⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4559,Z5491⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5625,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,(R Z6494 u28 28),Z1389,Z1389⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5214⟩,⟨⟨Z615,(R (R Z5719 u43 43) u107 107),Z615,Z615⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z7006 u111 111),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R u126 (R Z3210 u94 94) 126),Z5319⟩,⟨⟨(R u84 Z902 84),Z5821,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2151,(R (R (R Z7753 u28 28) u99 99) u119 119),Z2151,Z2151⟩,Z3663,(R Z5427 u117 117)⟩,⟨⟨(R Z1128 u94 94),(R Z6168 u119 119),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 Z2548 121),Z4651,Z5516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5557 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1221 84),(R (R Z6284 u77 77) u111 111),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2631,Z4958⟩,⟨⟨Z450,(R Z5661 u100 100),Z450,Z450⟩,⟨(R u76 Z1436 76),(R Z6592 u111 111),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u121 Z2958 121),(R Z5253 u100 100)⟩,⟨⟨(R u7 Z710 7),(R (R Z5756 u43 43) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1821,(R Z7527 u28 28),Z1821,Z1821⟩,Z3322,(R Z5357 u100 100)⟩,⟨⟨(R u84 Z999 84),(R Z5857 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u76 Z2287 76),(R (R Z7801 u99 99) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z4115,Z5454⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5584,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1277 121),Z6370,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2680,(R (R Z5012 u43 43) u107 107)⟩,⟨⟨Z484,(R Z5680 u100 100),Z484,Z484⟩,⟨Z1553,(R Z6694 u116 116),Z1553,Z1553⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z5280 u43 43) u107 107)⟩,⟨⟨Z800,Z5780,Z800,Z800⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z7643 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3386,Z5379⟩,⟨⟨Z1032,(R Z5990 u28 28),Z1032,Z1032⟩,(R u126 Z2384 126),Z4415,(R (R Z5476 u43 43) u107 107)⟩⟩,⟨⟨⟨Z268,Z5610,Z268,Z268⟩,⟨Z1341,(R Z6448 u119 119),Z1341,Z1341⟩,(R Z2821 u117 117),Z5042⟩,⟨⟨(R u76 Z585 76),(R Z5700 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1637,(R (R Z6867 u99 99) u116 116),Z1637,Z1637⟩,(R Z3123 u116 116),Z5300⟩,⟨⟨Z859,(R (R (R Z5803 u43 43) u107 107) u117 117),Z859,Z859⟩,⟨(R u57 Z2093 57),(R (R Z7735 u28 28) u101 101),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3505,Z5405⟩,⟨⟨Z1088,Z6054,Z1088,Z1088⟩,(R u104 Z2498 104),(R (R Z4591 u43 43) u107 107),Z5496⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5630,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,(R Z6508 u99 99),Z1393,Z1393⟩,(R u57 Z2939 57),Z5219⟩,⟨⟨Z652,(R (R Z5723 u43 43) u107 107),Z652,Z652⟩,⟨Z1724,(R (R Z7136 u28 28) u119 119),Z1724,Z1724⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5324⟩,⟨⟨(R u84 Z906 84),Z5826,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z7767 u28 28) u111 111) u119 119),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3800,(R (R Z5434 u43 43) u107 107)⟩,⟨⟨(R u7 Z1139 7),(R Z6196 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2576,Z4667,(R (R (R Z5523 u43 43) u100 100) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20365 ok20365)
