import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s18136 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128649974513718) (lf 90117) (lf 90117)) (lf 4228243499) (lf 15101305037) (lf 136348502523968)) (node (node (lf 918828892453707908) (lf 1080990361923141696) (lf 918828892453707908) (lf 918828892453707908)) (lf 102816351084699) (lf 131407411962059) (lf 12482723894)) (node (node (lf 1269787) (lf 9150639028225121796196) (lf 1269787) (lf 1269787)) (lf 114362498449544) (lf 2007219) (lf 1026906483658768412)) (node (node (lf 12013854883) (lf 101165807943712) (lf 12013854883) (lf 12013854883)) (lf 16174948557) (lf 3309861) (lf 9150593961442522431532))) (node (node (node (lf 1089541) (lf 1008926169741606966) (lf 1089541) (lf 1089541)) (lf 62126769446957) (lf 1153045214430625952) (lf 1117009264881107028)) (node (node (lf 5435957257) (lf 8855464088253328293964) (lf 5435957257) (lf 5435957257)) (lf 5570601027) (lf 15906676941) (lf 136351925076026)) (node (node (lf 18143888236565) (lf 16443179044) (lf 18143888236565) (lf 18143888236565)) (lf 129207314768067) (lf 8121139288) (lf 8634058096983858167836)) (node (node (lf 1035923583015338118) (lf 7969786166841337839658) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14698586323) (lf 3244369) (lf 8412553066105004310580))) (node (node (node (lf 73735) (lf 1080992560946430006) (lf 73735) (lf 73735)) (lf 3959873587) (lf 15772442819) (lf 10469425180)) (node (node (lf 1812127763) (lf 8486529211176512684116) (lf 1812127763) (lf 1812127763)) (lf 14295802051) (lf 16040943791) (lf 123159932829786)) (node (node (lf 990878240020267148) (lf 909804095509135372) (lf 990878240020267148) (lf 990878240020267148)) (lf 114912724082829) (lf 1949886) (lf 7822230229749414133804)) (node (lf 102816082665643) (lf 9002984002601856041108) (lf 16644104312) (lf 8412670159695316156468))) (node (node (node (lf 1155085) (lf 9150666026733141884986) (lf 1155085) (lf 1155085)) (lf 134152768102548) (lf 131407143297191) (lf 125355869110316)) (node (node (lf 117108525670547) (lf 8855473103149164445786) (lf 117108525670547) (lf 117108525670547)) (lf 1468216364241534982) (lf 141303419117745) (lf 7527046286976412385308)) (node (node (lf 1318945) (lf 7969714097152671875092) (lf 1318945) (lf 1318945)) (lf 7449862223) (lf 3293449) (lf 1080958476085624876)) (node (lf 24741897609229) (lf 16711950553) (lf 1053941275965161483) (lf 8855464075059188760628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918473160097846) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11879702695) (lf 14832738461) (lf 1008918475777507404)) (node (node (lf 1187975) (lf 8043735291414593568844) (lf 1187975) (lf 1187975)) (lf 102816283967642) (lf 1071986469458690250) (lf 14630469686)) (node (node (lf 102815008792731) (lf 9150666050922397696102) (lf 102815008792731) (lf 102815008792731)) (lf 1663051) (lf 134155586912434) (lf 8264979100320919928860)) (node (node (lf 1017911383730471075) (lf 909820588183601188) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 132505178579089) (lf 3195179) (lf 9150638997438796218412))) (node (node (node (lf 2483134469) (lf 1117012562409111606) (lf 2483134469) (lf 2483134469)) (lf 11879702701) (lf 6913040483) (lf 1026943869403299936)) (node (node (lf 9731940489) (lf 9150639015030982262860) (lf 9731940489) (lf 9731940489)) (lf 13624729795) (lf 62129856929895) (lf 16107044928)) (node (node (lf 17594132414484) (lf 828750301493461000) (lf 17594132414484) (lf 17594132414484)) (lf 1053962173263995074) (lf 2105589) (lf 8855446047466539712540)) (node (node (lf 12416589961) (lf 108864000032838) (lf 12416589961) (lf 12416589961)) (lf 1728707) (lf 3285391) (lf 1026919677798383668))) (node (node (node (lf 1122439) (lf 9150503897146556252218) (lf 1122439) (lf 1122439)) (lf 12148170899) (lf 57731139264549) (lf 119857237147676)) (node (node (lf 14161191059) (lf 8634112170965712289876) (lf 14161191059) (lf 14161191059)) (lf 125908377182403) (lf 1974385) (lf 128657893703776)) (node (node (lf 2080595991) (lf 7969759128750899150860) (lf 2080595991) (lf 2080595991)) (lf 121510062301325) (lf 17249018097) (lf 8855247897879028072492)) (node (lf 129205167038635) (lf 14497235142) (lf 1026906486007955484) (lf 9150539922645040398388))) (node (node (node (lf 86321394720901) (lf 1026937269984591936) (lf 86321394720901) (lf 86321394720901)) (lf 531454995955236886) (lf 130857387475110) (lf 12080037940)) (node (node (lf 117110136348821) (lf 8634103170363527299168) (lf 117110136348821) (lf 117110136348821)) (lf 1892551) (lf 9445818464107209818288) (lf 810733698457960476)) (node (node (lf 123705863954589) (lf 909828289731313684) (lf 123705863954589) (lf 123705863954589)) (lf 16040714443) (lf 3211535) (lf 8043735273822407524396)) (node (lf 26391299260428) (lf 51683154018330) (lf 116553870131207) (lf 9150620987438333214772)))) (node (node (node (node (lf 1597573) (lf 1117004865827602486) (lf 1597573) (lf 1597573)) (lf 12819226795) (lf 53332690018337) (lf 1008922873824018516)) (node (node (lf 1433735) (lf 8634031101774372962380) (lf 1433735) (lf 1433735)) (lf 12819325087) (lf 1071985919098699946) (lf 15704342582)) (node (node (lf 120409073885339) (lf 134699570413580) (lf 120409073885339) (lf 120409073885339)) (lf 99739700883462732043010058) (lf 2007221) (lf 1080949679992602652)) (node (node (lf 55528894341157) (lf 972874282441244708) (lf 55528894341157) (lf 55528894341157)) (lf 132506252353681) (lf 3350935) (lf 954862082686631988))) (node (node (node (lf 9463472261) (lf 1080987063388209206) (lf 9463472261) (lf 9463472261)) (lf 16174686381) (lf 7181459491) (lf 1080987064931844192)) (node (node (lf 10805715081) (lf 8486484175180238897236) (lf 10805715081) (lf 10805715081)) (lf 15235375299) (lf 16175194343) (lf 136353133035596)) (node (node (lf 88521223397525) (lf 7969660049559096819724) (lf 88521223397525) (lf 88521223397525)) (lf 42336231399437) (lf 2007261) (lf 9150611967044938924060)) (node (node (lf 12349390984) (lf 118759604600920) (lf 12349390984) (lf 12349390984)) (lf 48933972369429) (lf 125353386082315) (lf 7822338320538517733428))) (node (node (node (lf 1188959098322862084) (lf 9150539925943575281722) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3557179428) (lf 55531914428452) (lf 128653330300956)) (node (node (lf 1220629) (lf 9150639019429028773972) (lf 1220629) (lf 1220629)) (lf 15369674949) (lf 62129789796432) (lf 131956697071716)) (node (node (lf 6375596055) (lf 936849886958714892) (lf 6375596055) (lf 6375596055)) (lf 8707854109071898132620) (lf 3195139) (lf 981879282806997036)) (node (lf 837765199746654370) (lf 14094483606) (lf 954857684640038919) (lf 9150566944242804670516))) (node (node (node (lf 95118293049477) (lf 1117009263874179136) (lf 95118293049477) (lf 95118293049477)) (lf 1531963) (lf 66528037642343) (lf 116560312827956)) (node (node (lf 954862087519248530) (lf 9150621011627589025888) (lf 954862087519248530) (lf 954862087519248530)) (lf 13356277897) (lf 974931) (lf 8412526031313100505116)) (node (node (lf 123156108132508) (lf 936849887629803542) (lf 123156108132508) (lf 123156108132508)) (lf 12396716465226540220432) (lf 3195157) (lf 8634031084182186917932)) (node (lf 1062946280693907596) (lf 120960977617098) (lf 123154362794038) (lf 954865381221548086)))) (node (node (node (node (lf 1335443) (lf 1035944469373550646) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 123709622460577) (lf 1053958870097805396)) (node (node (lf 1695919) (lf 8486511192379956658252) (lf 1695919) (lf 1695919)) (lf 4362584096) (lf 15906726061) (lf 123157785346106)) (node (node (lf 837756402579759250) (lf 1103486372243030036) (lf 837756402579759250) (lf 837756402579759250)) (lf 129206375243971) (lf 2039929) (lf 8486457122796149047324)) (node (node (lf 10847144907794593103878) (lf 7453376409769309945894) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6107586627) (lf 3227975) (lf 1035926877187260468))) (node (node (node (lf 13221601413) (lf 1080989262411497526) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 15369789603) (lf 1080989262411497483)) (node (node (lf 7674638256168252833928) (lf 8486511196778003169364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 55531042086981) (lf 16040943847) (lf 126458065109076)) (node (node (lf 121506572181645) (lf 7969687071156861091852) (lf 121506572181645) (lf 121506572181645)) (lf 42336164282380) (lf 2097390) (lf 8855491083462813499420)) (node (node (lf 58827831877675) (lf 118754235891800) (lf 58827831877675) (lf 58827831877675)) (lf 46734747664404) (lf 14228185172) (lf 8855355988668131672116))) (node (node (node (lf 106507) (lf 8855464078357723643962) (lf 106507) (lf 106507)) (lf 101716973740181) (lf 134156258156740) (lf 11543167020)) (node (node (lf 46732801187861) (lf 9150593986731289870426) (lf 46732801187861) (lf 46732801187861)) (lf 117111747289221) (lf 132507192107185) (lf 131957099724906)) (node (node (lf 12819112095) (lf 6125039689778361270292) (lf 12819112095) (lf 12819112095)) (lf 5436465223) (lf 3318163) (lf 1053936877918666796)) (node (lf 1053944579064422562) (lf 1777877) (lf 1008905279020367883) (lf 8855446060660679245876))) (node (node (node (lf 774704907479523460) (lf 1117015860944044096) (lf 774704907479523460) (lf 774704907479523460)) (lf 32438948806682) (lf 60480320979018) (lf 126455917625396)) (node (node (lf 1237015) (lf 8634112179761805312100) (lf 1237015) (lf 1237015)) (lf 14564335813) (lf 679987) (lf 837755296490635292)) (node (node (lf 2617548835) (lf 101165405372442) (lf 2617548835) (lf 2617548835)) (lf 132505178595533) (lf 3244315) (lf 9150566939844758159404)) (node (lf 3288719403) (lf 14832853205) (lf 954865381221548043) (lf 116553870213174))))) (node (node (node (node (node (lf 548869) (lf 131948912050230) (lf 548869) (lf 548869)) (lf 7449468971) (lf 15101304989) (lf 954875276826345479)) (node (node (lf 139275) (lf 1117019159478976576) (lf 139275) (lf 139275)) (lf 104466155454634) (lf 131407411962027) (lf 524342)) (node (node (lf 50031738724379) (lf 9150666049822886068324) (lf 50031738724379) (lf 50031738724379)) (lf 118760544960648) (lf 1859795) (lf 1035913683047727132)) (node (node (lf 15235080355) (lf 101165808025632) (lf 15235080355) (lf 15235080355)) (lf 14027432081) (lf 3211559) (lf 8486529189186280128556))) (node (node (node (lf 872488965) (lf 1035947767908483126) (lf 872488965) (lf 872488965)) (lf 62126769446929) (lf 1153045214162190496) (lf 1117009263874179083)) (node (node (lf 3288604689) (lf 9150611993433217990732) (lf 3288604689) (lf 3288604689)) (lf 13624713411) (lf 15906676909) (lf 14227767360)) (node (node (lf 18143888236557) (lf 134702523826218) (lf 18143888236557) (lf 18143888236557)) (lf 981897982156300482) (lf 8121024600) (lf 8412724189696705167388)) (node (node (lf 12416589991) (lf 792726999885283370) (lf 12416589991) (lf 12416589991)) (lf 14295916739) (lf 3277139) (lf 8633913994989921583156))) (node (node (node (lf 188423) (lf 1117021358502264886) (lf 188423) (lf 188423)) (lf 3691405347) (lf 15772442787) (lf 102265050841116)) (node (node (lf 10134659219) (lf 8634103163766457532500) (lf 10134659219) (lf 10134659219)) (lf 15369543875) (lf 16040911055) (lf 136354072559706)) (node (node (lf 990879889489035404) (lf 972854491231846412) (lf 990879889489035404) (lf 990879889489035404)) (lf 112713566560397) (lf 2105593) (lf 8264952087519248678956)) (node (lf 129204361732267) (lf 9003002017000365523092) (lf 810733698323546123) (lf 8486457135990288580660))) (node (node (node (lf 42334217805837) (lf 1117004865827602496) (lf 42334217805837) (lf 42334217805837)) (lf 279253416822489110) (lf 130857387704518) (lf 126455380754476)) (node (node (lf 117110136283283) (lf 9150639022727563657306) (lf 117110136283283) (lf 117110136283283)) (lf 1630403) (lf 1153054011731837136) (lf 8412490002516081475612)) (node (node (lf 53330676293663) (lf 720657310548230164) (lf 53330676293663) (lf 53330676293663)) (lf 14027448523) (lf 3195149) (lf 1116987273641459756)) (node (lf 26941055082509) (lf 52232909840411) (lf 1116991672695062580) (lf 9150611980239078457396)))) (node (node (node (node (lf 1106053) (lf 1026932871938015286) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 53332690034719) (lf 1117004866834595916)) (node (node (lf 1302673) (lf 8265096220299510841420) (lf 1302673) (lf 1302673)) (lf 1564735) (lf 1071986469458690218) (lf 15033172022)) (node (node (lf 120407194837147) (lf 9150666053121420951658) (lf 120407194837147) (lf 120407194837147)) (lf 58829040083011) (lf 2040053) (lf 8412553052910864777244)) (node (node (lf 29140078338083) (lf 972870983906312228) (lf 29140078338083) (lf 29140078338083)) (lf 16175079633) (lf 3244331) (lf 837768490630168628))) (node (node (node (lf 4630618117) (lf 1026943867054456886) (lf 4630618117) (lf 4630618117)) (lf 132503030849709) (lf 7181475939) (lf 1035951068658057312)) (node (node (lf 10805715085) (lf 9150666036628746534988) (lf 10805715085) (lf 10805715085)) (lf 14161600707) (lf 62129856897071) (lf 16643981376)) (node (node (lf 17594132414476) (lf 101164197330952) (lf 17594132414476) (lf 17594132414476)) (lf 1053962173398212802) (lf 2105581) (lf 8486529180390187106332)) (node (node (lf 101166882275464) (lf 936859785516154954) (lf 101166882275464) (lf 101166882275464)) (lf 1728659) (lf 3252619) (lf 1035926877187342388))) (node (node (node (lf 1237127) (lf 8265096210403906191418) (lf 1237127) (lf 1237127)) (lf 12550824099) (lf 57731139018789) (lf 123155772080156)) (node (node (lf 10403111059) (lf 8855473099850629562452) (lf 10403111059) (lf 10403111059)) (lf 14295867589) (lf 62129856913489) (lf 131956428636256)) (node (node (lf 4228112411) (lf 765688909446594572) (lf 4228112411) (lf 4228112411)) (lf 8707854109071898132676) (lf 17249018081) (lf 9150395803058917769260)) (node (lf 102816082649251) (lf 14497235094) (lf 1026906483658555403) (lf 8265123228703135580212))) (node (node (node (lf 95118293082253) (lf 1035944469373550656) (lf 95118293082253) (lf 95118293082253)) (lf 531458844581478422) (lf 1071983720075411622) (lf 102266661453876)) (node (node (lf 117110136283269) (lf 8855464099248444571744) (lf 117110136283269) (lf 117110136283269)) (lf 15503777987) (lf 1153054011731607728) (lf 7527082315773431414812)) (node (node (lf 123705863938193) (lf 936849887495585812) (lf 123705863938193) (lf 123705863938193)) (lf 16040714439) (lf 3244303) (lf 8265096202707324796972)) (node (lf 97318390292621) (lf 50033282596890) (lf 116557292929078) (lf 8855491096656953032756)))) (node (node (node (node (lf 1204359) (lf 981901273039798326) (lf 1204359) (lf 1204359)) (lf 16040452267) (lf 53332689952801) (lf 1008922871206674443)) (node (node (lf 1695879) (lf 8855392030659290234956) (lf 1695879) (lf 1695879)) (lf 105015844126878) (lf 16175177963) (lf 16107044918)) (node (node (lf 120407194820755) (lf 1103469879568367636) (lf 120407194820755) (lf 120407194820755)) (lf 120410416455883) (lf 8121147495) (lf 8265060165114212745244)) (node (node (lf 55528894275589) (lf 96764002959396) (lf 55528894275589) (lf 55528894275589)) (lf 8855446076609906966672) (lf 3178821) (lf 981883680853508148))) (node (node (node (lf 10000343173) (lf 1117015860944044086) (lf 10000343173) (lf 10000343173)) (lf 132503030833297) (lf 15504023779) (lf 1117015860944044039)) (node (node (lf 11879587985) (lf 8634058127770183745620) (lf 11879587985) (lf 11879587985)) (lf 8338874188302428700867) (lf 132507192058031) (lf 119860995244116)) (node (node (lf 88521223397517) (lf 828747003226963980) (lf 88521223397517) (lf 88521223397517)) (lf 44535388872717) (lf 1941725) (lf 8634112140179386712092)) (node (node (lf 12349472904) (lf 972885278631592004) (lf 12349472904) (lf 12349472904)) (lf 48933972254741) (lf 128651921014795) (lf 8265060178308352278580))) (node (node (node (lf 145136608681990) (lf 8634058113476532584506) (lf 145136608681990) (lf 145136608681990)) (lf 3557179412) (lf 134156258156770) (lf 131951865233436)) (node (node (lf 29139004465171) (lf 9150666041026793046100) (lf 29139004465171) (lf 29139004465171)) (lf 14295801989) (lf 62129789796400) (lf 136354743648356)) (node (node (lf 6375858207) (lf 972854492306014220) (lf 6375858207) (lf 6375858207)) (lf 8707854107422429315212) (lf 3227907) (lf 1008900880973873196)) (node (lf 1053937981860438178) (lf 1777753) (lf 954857684640038923) (lf 8412724202890844700724))) (node (node (node (lf 112710479093893) (lf 1117012562409111616) (lf 112710479093893) (lf 112710479093893)) (lf 34638576050203) (lf 66528037642341) (lf 119858847760436)) (node (node (lf 954862087049461892) (lf 8855491120846208843872) (lf 954862087049461892) (lf 954862087049461892)) (lf 14564335815) (lf 974899) (lf 8486313007608072929308)) (node (node (lf 1008894837821505680) (lf 828750302701420570) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 101553901350691461298487312) (lf 3277077) (lf 8855392013067104190508)) (node (lf 129753983303820) (lf 120960977617050) (lf 126452897726518) (lf 1026922976333217846)))) (node (node (node (node (lf 1597587) (lf 1053958868151468086) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 1153045214430691536) (lf 1053958868151468043)) (node (node (lf 927837191354318982) (lf 9150593979034708475980) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738289045536) (lf 16175177957) (lf 125356808634426)) (node (node (lf 981871590655615122) (lf 1103496267847827476) (lf 981871590655615122) (lf 981871590655615122)) (lf 129207314784459) (lf 66528440295513) (lf 8634031075386093895708)) (node (node (lf 11745419427) (lf 8781559997477323096102) (lf 11745419427) (lf 11745419427)) (lf 6107586579) (lf 3342663) (lf 1053941275965177908))) (node (node (node (lf 13221666949) (lf 1117018059967332406) (lf 13221666949) (lf 13221666949)) (lf 3691421747) (lf 15772475619) (lf 1117019159478976519)) (node (node (lf 1543675923) (lf 8634085149367948017748) (lf 1543675923) (lf 1543675923)) (lf 11953940561512599404548) (lf 131407411994831) (lf 128657088397396)) (node (node (lf 720662262378037388) (lf 828750301761896460) (lf 720662262378037388) (lf 720662262378037388)) (lf 43985633050636) (lf 17181819070) (lf 9150638988642703196188)) (node (lf 90067113590792198824411146) (lf 48384216432660) (lf 15033171979) (lf 9150503893848021368884))) (node (node (node (lf 221195) (lf 8855473085556978401338) (lf 221195) (lf 221195)) (lf 134152768102578) (lf 61029942616135) (lf 112161729380396)) (node (node (lf 46732801122309) (lf 8486529214475047567450) (lf 46732801122309) (lf 46732801122309)) (lf 125907840311429) (lf 141303419363537) (lf 136355146301546)) (node (node (lf 10671579287) (lf 828750302298767380) (lf 10671579287) (lf 10671579287)) (lf 6376005711) (lf 3326211) (lf 1080958476085542956)) (node (lf 1417261) (lf 1843417) (lf 1026919680147488820) (lf 9150593965840568942644))) (node (node (node (lf 918820095555379332) (lf 1035953265466703936) (lf 918820095555379332) (lf 918820095555379332)) (lf 105015911276715) (lf 60480320978986) (lf 128654940913716)) (node (node (lf 1252017190627065862) (lf 8855473108646722584676) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 14564237449) (lf 64877763379250) (lf 918820090991263772)) (node (node (lf 2885984291) (lf 972862188887408666) (lf 2885984291) (lf 2885984291)) (lf 15101206735) (lf 3277083) (lf 8486511174787770613804)) (node (lf 3288719399) (lf 14832853197) (lf 123154362794048) (lf 123151745286198))))) (node (node (node (node (node (lf 548875) (lf 136347495432246) (lf 548875) (lf 548875)) (lf 4228243495) (lf 14832804045) (lf 954875280248963148)) (node (node (lf 647179) (lf 1117021358502264896) (lf 647179) (lf 647179)) (lf 104466155454618) (lf 131407411765419) (lf 13690830902)) (node (node (lf 85231410240267290920763402) (lf 8855491124144743727206) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 118761216065672) (lf 1859763) (lf 1053928081825644572)) (node (node (lf 12013887651) (lf 7453367399271520305184) (lf 12013887651) (lf 12013887651)) (lf 132506252353741) (lf 3260711) (lf 8855464070661142249516))) (node (node (node (lf 2483101701) (lf 1053962166686400566) (lf 2483101701) (lf 2483101701)) (lf 11215908654132681342992) (lf 9445746396616225063072) (lf 1008926172358901850)) (node (node (lf 5436088337) (lf 8855473095452583051340) (lf 5436088337) (lf 5436088337)) (lf 14161584323) (lf 15906480301) (lf 15033172032)) (node (node (lf 15944730714125) (lf 5903624711100845686792) (lf 15944730714125) (lf 15944730714125)) (lf 1053955576194228418) (lf 140754200461528) (lf 8486511165991677591580)) (node (node (lf 11879637129) (lf 101166479114282) (lf 11879637129) (lf 11879637129)) (lf 14295916691) (lf 3162463) (lf 954862082686713908))) (node (node (node (lf 319495) (lf 1117024657037197366) (lf 319495) (lf 319495)) (lf 12550840499) (lf 8634112179769926238370) (lf 112160655638556)) (node (node (lf 10403094675) (lf 8855464092651374805076) (lf 10403094675) (lf 10403094675)) (lf 117111747289283) (lf 16040911023) (lf 125359358771296)) (node (node (lf 1302559) (lf 76972793561100) (lf 1302559) (lf 1302559)) (lf 121509793849485) (lf 2105585) (lf 8486313016404165951532)) (node (lf 102815948431523) (lf 9003002018649834291348) (lf 837755296490422283) (lf 8634031088580233429044))) (node (node (node (lf 80999653353768227677749252) (lf 981901273039798336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 531458844581576742) (lf 130857387704486) (lf 131952938975276)) (node (node (lf 99516339626117) (lf 9150666044325327929434) (lf 99516339626117) (lf 99516339626117)) (lf 15503777987) (lf 1153054011731837104) (lf 8633850931400998748188)) (node (node (lf 53330676293661) (lf 792714901499183124) (lf 53330676293661) (lf 53330676293661)) (lf 16040730831) (lf 3244301) (lf 7822338316140471222316)) (node (lf 26391299309604) (lf 51683154083914) (lf 112155286749191) (lf 8634112153373526245428)))) (node (node (node (node (lf 1204357) (lf 1035940071326974006) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 1576312652513787934) (lf 981901276059746388)) (node (node (lf 1433745) (lf 8412670172889455689804) (lf 1433745) (lf 1433745)) (lf 35738356244535) (lf 1071986469458493610) (lf 15301640246)) (node (node (lf 102814874558611) (lf 1103469879031496716) (lf 102814874558611) (lf 102814874558611)) (lf 58829979623499) (lf 2007269) (lf 8633913981795782049820)) (node (node (lf 55528894275619) (lf 93465468026916) (lf 55528894275619) (lf 55528894275619)) (lf 15101206673) (lf 3178801) (lf 98960341909556))) (node (node (node (lf 2483200005) (lf 1035951066443415606) (lf 2483200005) (lf 2483200005)) (lf 16174686383) (lf 7181492323) (lf 1053965467167572064)) (node (node (lf 11879456909) (lf 8265123246295321624660) (lf 11879456909) (lf 11879456909)) (lf 15235342531) (lf 132507192090855) (lf 116561923440716)) (node (node (lf 15944663597068) (lf 972852293282758664) (lf 15944663597068) (lf 15944663597068)) (lf 1679437) (lf 2105565) (lf 8634103132980131954716)) (node (node (lf 12349472934) (lf 114361558089808) (lf 12349472934) (lf 12349472934)) (lf 14698569923) (lf 3187075) (lf 1080962874132135988))) (node (node (node (lf 1368199) (lf 8634031091878768312378) (lf 1368199) (lf 1368199)) (lf 12550824083) (lf 57181383442500) (lf 125354795368476)) (node (node (lf 12013723795) (lf 9150621005030519259220) (lf 12013723795) (lf 12013723795)) (lf 15369609413) (lf 62129856913457) (lf 136354475212896)) (node (node (lf 6375596059) (lf 7969786150348663422988) (lf 6375596059) (lf 6375596059)) (lf 8117504253868195217548) (lf 17248952545) (lf 918828887084285996)) (node (lf 129205167055019) (lf 118761350283414) (lf 1053928083772227612) (lf 8412697181293080428596))) (node (node (node (lf 112710479126669) (lf 1053958868151468096) (lf 112710479126669) (lf 112710479126669)) (lf 16711622837) (lf 62129454243941) (lf 12080119860)) (node (node (lf 810733704834072708) (lf 9150612004428334268512) (lf 810733704834072708) (lf 810733704834072708)) (lf 14027382981) (lf 1153054011597390000) (lf 7822230220953321111580)) (node (node (lf 88521290514576) (lf 972878684514615316) (lf 88521290514576) (lf 88521290514576)) (lf 1712209) (lf 3293455) (lf 8412670155297269645356)) (node (lf 96768634470540) (lf 121510733439179) (lf 116553870131211) (lf 9150639001836842729524)))) (node (node (node (node (lf 1335431) (lf 1008922871206674486) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 53332287299617) (lf 1026937272333533268)) (node (node (lf 1433759) (lf 9150539935839179931724) (lf 1433759) (lf 1433759)) (lf 35738356162593) (lf 15906726117) (lf 16643981366)) (node (node (lf 120409073901723) (lf 1103473178103300116) (lf 120409073901723) (lf 120409073901723)) (lf 129206509478091) (lf 8121147447) (lf 8633995046589074866204)) (node (node (lf 10773132750418740527108) (lf 107764488110116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1728595) (lf 3342661) (lf 1008905279020384308))) (node (node (node (lf 13221568645) (lf 1035953265466703926) (lf 13221568645) (lf 13221568645)) (lf 16174686353) (lf 15772459235) (lf 1117015861950873696)) (node (node (lf 14027071633) (lf 9150566961834990714964) (lf 14027071633) (lf 14027071633)) (lf 1613893) (lf 16175194319) (lf 123159530176596)) (node (node (lf 86322065875085) (lf 7305604284502109274124) (lf 86322065875085) (lf 86322065875085)) (lf 43985633099844) (lf 140753864851676) (lf 8855473069064303984668)) (node (node (lf 1400875) (lf 8781560015069509140550) (lf 1400875) (lf 1400875)) (lf 48384216547396) (lf 10470088732) (lf 8412634130898297126964))) (node (node (node (lf 1122437) (lf 8634085135074296856634) (lf 1122437) (lf 1122437)) (lf 29140413874196) (lf 134155788370116) (lf 136349911810076)) (node (node (lf 46732801122323) (lf 8486511200076538052698) (lf 46732801122323) (lf 46732801122323)) (lf 15369543813) (lf 62129789599792) (lf 131956831289446)) (node (node (lf 10805829787) (lf 5903633724897170210836) (lf 10805829787) (lf 10805829787)) (lf 8707854109071898083468) (lf 3252619) (lf 1026915279751790636)) (node (lf 1053944579064430763) (lf 66526963769429) (lf 98960341893131) (lf 8486511179185817124916))) (node (node (node (lf 112711552835717) (lf 1026943867054456896) (lf 112711552835717) (lf 112711552835717)) (lf 34088820293674) (lf 1925227) (lf 123157382692916)) (node (node (lf 7822230220957683957892) (lf 9150639026026098540640) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 14027382921) (lf 811091) (lf 8633886960198017777692)) (node (node (lf 123156108132496) (lf 7969714100451206758426) (lf 123156108132496) (lf 123156108132496)) (lf 14027448525) (lf 3227927) (lf 9150539918246993887276)) (node (lf 129754184654988) (lf 120410617757850) (lf 131950455947318) (lf 1080966172666970166)))) (node (node (node (node (lf 1597603) (lf 1080980466318344246) (lf 1597603) (lf 1597603)) (lf 62126769446959) (lf 1013430876934635680) (lf 1080980466318344203)) (node (node (lf 1140957193) (lf 8486529206778466173004) (lf 1140957193) (lf 1140957193)) (lf 4362469408) (lf 16175177933) (lf 126456320278586)) (node (node (lf 981886983952621714) (lf 134700107284500) (lf 981886983952621714) (lf 981886983952621714)) (lf 129206509461699) (lf 66528373178456) (lf 8855392004271011168284)) (node (node (lf 15503515811) (lf 972868785957175334) (lf 15503515811) (lf 15503515811)) (lf 12470404363979179180050) (lf 3244363) (lf 1080962874132054068))) (node (node (node (lf 882786900221427845) (lf 1053968763756265526) (lf 882786900221427845) (lf 882786900221427845)) (lf 3959857203) (lf 15504007363) (lf 94568469331996)) (node (node (lf 1812111379) (lf 8855446078252865290324) (lf 1812111379) (lf 1812111379)) (lf 11953940565910645915652) (lf 131407411994799) (lf 131955623329876)) (node (node (lf 990879889489084564) (lf 7453205258689818394636) (lf 990879889489084564) (lf 990879889489084564)) (lf 114912724082885) (lf 2097342) (lf 9150666010240467468316)) (node (lf 90068884478223274941366282) (lf 9003002018649834406084) (lf 15435874315) (lf 8043735278220454035508))) (node (node (node (lf 352267) (lf 9150620990736868098106) (lf 352267) (lf 352267)) (lf 1098979476296319124) (lf 61029942616103) (lf 116559775957036)) (node (node (lf 10182981046450943836164) (lf 8855464095949909688410) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 125908377182341) (lf 141303419363505) (lf 136355548954736)) (node (node (lf 12819095707) (lf 7010483405318030360596) (lf 12819095707) (lf 12819095707)) (lf 6375989323) (lf 3178761) (lf 1116987273641377836)) (node (lf 26941055131685) (lf 16711950553) (lf 1026919677798285323) (lf 8486529193584326639668))) (node (node (node (lf 918828891648401540) (lf 1080989262411497536) (lf 918828891648401540) (lf 918828891648401540)) (lf 105015911276699) (lf 60480320782378) (lf 131953475846196)) (node (node (lf 10671546515) (lf 9150621013826612281444) (lf 10671546515) (lf 10671546515)) (lf 14564335753) (lf 2007267) (lf 954848888547098652)) (node (node (lf 2886000675) (lf 936849888300892192) (lf 2886000675) (lf 2886000675)) (lf 16174948559) (lf 3211553) (lf 8634085127377715462188)) (node (lf 4228259887) (lf 14832853149) (lf 125353386082368) (lf 125351036977206))))) (node (node (node (node (node (lf 548899) (lf 954875276826345526) (lf 548899) (lf 548899)) (lf 11879702699) (lf 14832803997) (lf 954875276826345483)) (node (node (lf 81605370723245044590002182) (lf 1117024657037197376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 104466155389082) (lf 129207851638955) (lf 14227767350)) (node (node (lf 85232590831888008332066826) (lf 9150639029324633423974) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 118761216049288) (lf 1728691) (lf 1080949679992520732)) (node (node (lf 15235113123) (lf 101166478606372) (lf 15235113123) (lf 15235113123)) (lf 123709085556881) (lf 3309863) (lf 8855473077860397006892))) (node (node (node (lf 4630585349) (lf 1080983764853276726) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795126800) (lf 1859683) (lf 1117012563415990362)) (node (node (lf 5436219409) (lf 9150621000632472748108) (lf 5436219409) (lf 5436219409)) (lf 15235326147) (lf 1957999) (lf 15301640256)) (node (node (lf 18143888187405) (lf 828743704423596040) (lf 18143888187405) (lf 18143888187405)) (lf 1053962173398221003) (lf 140754200461496) (lf 8634085118581622439964)) (node (node (lf 12416508041) (lf 104465953521726) (lf 12416508041) (lf 12416508041)) (lf 1794259) (lf 3318163) (lf 1008905279020466228))) (node (node (node (lf 581639) (lf 1116994970222854202) (lf 581639) (lf 581639)) (lf 12148170915) (lf 1876069) (lf 116558702215196)) (node (node (lf 12013707411) (lf 9150611997831264501844) (lf 12013707411) (lf 12013707411)) (lf 125907840311491) (lf 8855513644349823500462) (lf 126458870415456)) (node (node (lf 2214846487) (lf 828755799320117260) (lf 2214846487) (lf 2214846487)) (lf 114912724033677) (lf 2105569) (lf 8633886968994110799916)) (node (lf 129204227498147) (lf 14564352199) (lf 1008892087498440732) (lf 8855392017465150701620))) (node (node (node (lf 81000834017446539126980612) (lf 1008922871206674496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 531458844581576726) (lf 127008761233574) (lf 136350985551916)) (node (node (lf 117108525670533) (lf 8486529217773582450784) (lf 117108525670533) (lf 117108525670533)) (lf 1695943) (lf 1085498367919390896) (lf 8855211860285916020764)) (node (node (lf 10625756950164884652048) (lf 882806691967041556) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 13893198023) (lf 3162383) (lf 8486421102795223040044)) (node (lf 26391299309580) (lf 51683154083866) (lf 112155286749195) (lf 8855473082258443518004)))) (node (node (node (node (lf 1335429) (lf 1080976068271767606) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 53332690018385) (lf 1008922871206674439)) (node (node (lf 1695889) (lf 8486457149184428113996) (lf 1695889) (lf 1695889)) (lf 12819325103) (lf 1062978719843958954) (lf 15435874358)) (node (node (lf 120407060603027) (lf 1103496267310956556) (lf 120407060603027) (lf 120407060603027)) (lf 58829979639883) (lf 2007253) (lf 8855274910680699322396)) (node (node (lf 29140078338053) (lf 909823886718533668) (lf 29140078338053) (lf 29140078338053)) (lf 16174948497) (lf 3211569) (lf 918833285130797108))) (node (node (node (lf 4630814725) (lf 1053965465221333046) (lf 4630814725) (lf 4630814725)) (lf 11879686289) (lf 7181459523) (lf 1053965465221333003)) (node (node (lf 14026940557) (lf 8412697198885266473044) (lf 14026940557) (lf 14026940557)) (lf 14161633475) (lf 16175194347) (lf 123158993305676)) (node (node (lf 17594132365324) (lf 828743704692031500) (lf 17594132365324) (lf 17594132365324)) (lf 44535388921925) (lf 2007277) (lf 8855464061865049227292)) (node (node (lf 11812520072) (lf 114361558171728) (lf 11812520072) (lf 11812520072)) (lf 14698569875) (lf 3219847) (lf 1116991671687970868))) (node (node (node (lf 1630343) (lf 8855392020763685584954) (lf 1630343) (lf 1630343)) (lf 1482805) (lf 57181383442468) (lf 126454307012636)) (node (node (lf 12013756563) (lf 8855491114249139077204) (lf 12013756563) (lf 12013756563)) (lf 13758931077) (lf 62129454063665) (lf 126459138850916)) (node (node (lf 4228112407) (lf 792710507210866700) (lf 4228112407) (lf 4228112407)) (lf 8707800064226900869260) (lf 3162371) (lf 954857684640120876)) (node (lf 129205167022243) (lf 14497136790) (lf 1053928081825431563) (lf 8634058110177997701172))) (node (node (node (lf 112711552868493) (lf 1080980466318344256) (lf 112711552868493) (lf 112711552868493)) (lf 16644513972) (lf 66527500755045) (lf 112162266251316)) (node (node (lf 954848892909928580) (lf 8855473106447699329120) (lf 954848892909928580) (lf 954848892909928580)) (lf 14564253893) (lf 974947) (lf 8264952078723155656732)) (node (node (lf 1008894837821505680) (lf 101165002637332) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 62128917192781) (lf 3326223) (lf 8486457131592242069548)) (node (lf 129754184655018) (lf 120410684874907) (lf 119855827861558) (lf 9150666023434607001652)))) (node (node (node (node (lf 1597575) (lf 1026937269984591926) (lf 1597575) (lf 1597575)) (lf 16040452263) (lf 53332220182560) (lf 1026937269984591883)) (node (node (lf 1695903) (lf 9150566957436944203852) (lf 1695903) (lf 1695903)) (lf 4362584112) (lf 15906726093) (lf 116560715481146)) (node (node (lf 120409073868947) (lf 1103478675661520916) (lf 120409073868947) (lf 120409073868947)) (lf 120410282221763) (lf 7986798647) (lf 8412670146501176623132)) (node (node (lf 1368103) (lf 118754235842596) (lf 1368103) (lf 1368103)) (lf 6107603027) (lf 3162439) (lf 1026919677798301748))) (node (node (node (lf 10000375941) (lf 1053967664244621366) (lf 10000375941) (lf 10000375941)) (lf 1080961229026328720) (lf 15369789635) (lf 1117015860944044043)) (node (node (lf 14027202705) (lf 8412724220483030745172) (lf 14027202705) (lf 14027202705)) (lf 46734412128323) (lf 16175194287) (lf 125358553464916)) (node (node (lf 121506572230805) (lf 7674539165976971395084) (lf 121506572230805) (lf 121506572230805)) (lf 43985633099788) (lf 17248936127) (lf 9150620974244193681436)) (node (node (lf 58826892337187) (lf 972888577166475338) (lf 58826892337187) (lf 58826892337187)) (lf 48384216547348) (lf 12080701492) (lf 8633995059783214399540))) (node (node (node (lf 1187977) (lf 8486529196882861523002) (lf 1187977) (lf 1187977)) (lf 3557064724) (lf 1099008066820260036) (lf 98967589650476)) (node (node (lf 29139004465157) (lf 8634085152666482901082) (lf 29139004465157) (lf 29139004465157)) (lf 125908377247941) (lf 62129386946608) (lf 136354877866086)) (node (node (lf 10805829783) (lf 7969687075554907602964) (lf 10805829783) (lf 10805829783)) (lf 5436465227) (lf 3260675) (lf 1035922479140749356)) (node (lf 1053944578930204834) (lf 15101272277) (lf 1008905281637974068) (lf 8634085131775761973300))) (node (node (node (lf 112711552966797) (lf 1080987063388209216) (lf 112711552966797) (lf 112711552966797)) (lf 34088820293658) (lf 61030076604459) (lf 125356405981236)) (node (node (lf 954862087519248516) (lf 9150666047623862812768) (lf 954862087519248516) (lf 954862087519248516)) (lf 14564253833) (lf 811059) (lf 8855247889082935050268)) (node (node (lf 123156108116112) (lf 936849887898239002) (lf 123156108116112) (lf 123156108116112)) (lf 123709085573325) (lf 3277079) (lf 8265123224305089069100)) (node (lf 1433647) (lf 15101305051) (lf 136348502523958) (lf 112155286831158)))) (node (node (node (node (lf 873787397950718084) (lf 1117009263874179126) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416605713) (lf 1153045214430691488) (lf 1117009263874179079)) (node (node (lf 3288473613) (lf 8634103159368411021388) (lf 3288473613) (lf 3288473613)) (lf 5033730115) (lf 16175177901) (lf 131953878499386)) (node (node (lf 1286173) (lf 1103512760522489876) (lf 1286173) (lf 1286173)) (lf 129207314800843) (lf 8121139304) (lf 8265123215508996046876)) (node (node (lf 15503581351) (lf 828759099868315690) (lf 15503581351) (lf 15503581351)) (lf 1745107) (lf 3178833) (lf 8264979113515059462196))) (node (node (node (lf 1105927) (lf 1080990361923141686) (lf 1105927) (lf 1105927)) (lf 3557187603) (lf 15504007331) (lf 98966515908636)) (node (node (lf 5570207763) (lf 9150593983432754987092) (lf 5570207763) (lf 5570207763)) (lf 13758931139) (lf 16040943823) (lf 136353669906516)) (node (node (lf 990879889489084556) (lf 7969714092754625363980) (lf 990879889489084556) (lf 990879889489084556)) (lf 121510062301387) (lf 17181819070) (lf 810742494550982700)) (node (lf 90068884532267569981440010) (lf 9003002018649834406036) (lf 15704580202) (lf 8265096207105371308084))) (node (node (node (lf 614411) (lf 9150639005135377612858) (lf 614411) (lf 614411)) (lf 134152566751380) (lf 57731273252903) (lf 123156845821996)) (node (node (lf 99516339626131) (lf 9150612001129799385178) (lf 99516339626131) (lf 99516339626131)) (lf 8412670172895966150788) (lf 132507191877809) (lf 774704901438930972)) (node (node (lf 12819095703) (lf 7305631310497920057364) (lf 12819095703) (lf 12819095703)) (lf 6375989319) (lf 3227913) (lf 9150422824656682041388)) (node (lf 26941055131661) (lf 2040025) (lf 1053941277911760948) (lf 8634103146174271488052))) (node (node (node (lf 918828892453732493) (lf 1117018059967332416) (lf 918828892453732493) (lf 918828892453732493)) (lf 105015911211163) (lf 58830449360938) (lf 136351522422836)) (node (node (lf 86871553228934) (lf 8855491123045232099428) (lf 86871553228934) (lf 86871553228934)) (lf 118761216065732) (lf 2007251) (lf 1008892084880850972)) (node (node (lf 11476983971) (lf 972878685319921696) (lf 11476983971) (lf 11476983971)) (lf 15101206733) (lf 3244321) (lf 8855446056262632734764)) (node (lf 3154468903) (lf 15101305045) (lf 128651921014848) (lf 126450682822710))))))
set_option maxRecDepth 524288 in
private def p18136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7c5294ac588561142561c9bd035d2b061cb83b6957f088414b4abb848a2aea1eec15907ba05d2020c04105c109ae02783ce84c7098c279826a957b11840d04abb82b20a4c2d3808d02e92ace2a1805087bb0f745594ab98422026a55bc49709152ad60ac809a8aab010c2aa4575829215d42bc81049567152c4f74ab180de07c2557c4570942128c0404aad80c60cea555c40900ee050a554c429089d2a9e1ff83bc81ef031408c40f181ee00340784aa5859a115a551c3a107792a862498534953f02bc1c94a9d8a9214d254dc49b09d92a66057807c952f08ec1284a958a0a115a549c3f907420efa548c3a107852a3e0888140951b0b5c1e14a8b873e0f02544c3d50a412a1e2a68534950b0e7c1df4a8385ae115a540c1c9051129fe1e9841a94fb0fec18d83f094f710dc22b4a79856a0ef253bc439003d29d61db8a7389e21482538c4ef0899165621c859494df0f541db83b501a20ad40a1835502c20db420b4a6d87420fc2535c11104670e9c1f9422b845608ca534c4b7096a026c53383910841299e0b58169013529961e9852094c703a412f41e78442079a530c219098d04b606c812c94bf07242454a5d8a1a14d252dc11107e529660e4828280bf017c02e8a5494af016c02c812b82ca04aa52ac42b08fd294e07483be94a30e5c1f549858156026a49ec32706560a8c0bb455d88761222020c55d00810cce49e83331309293e018807a949b083426f8365098d292e1d383f09493056c0658118884712941a9441d884614b420e4a4782b603fa522c3a707ee0fc22b7c3db0835159626f82368a4b01dc09f42ad88861492139c4450a1108062038534837f0ab41558508800f017410081bf0ade001c2b282e0837f01741008273037d290e1cf83bc948312d429c4a3f8096057c04d4a3d892e123a51dc4bf0a7128e621a84568417057c1058292946f10a422849cd813a273251ac4050a6928ce2a28534946303bc07b80c704b5282e1ec839f140115fe0af804b1415014e20a80530afe059a4f0c9e10aad28be11e8274869302bc09c834900f5286e1208276820f03ec50d810693cf03742b9c5730aad273601180408b5f0a4c10c85388b5b12640f742278292030407d41f9870213b20dec1f9044e06f22d5c2cd0942279c22b45758aea03ea2afc55f00810a9e15382a50a1116a62a389cc819b162406682890b4f0a4c10c85a38a8e14e22cac437003d1566022855880cb0164032410580b60412033c05900cd06f602e81bc820f016c08342e1808e0b8207dc04301f50c4602f83108b230dbc19a40518a1601422a9c5ab0aa5153e2d6854e8b0316442ca455b8b4e16021cec5a9073915462d78550873b168c1ce40098ab600222abc5570011154e2a980088aa31544004454f8a9e0022293c50b0a4d114e286845284bf144412f41a1809a06821dfc50f077d03fe02580fe88b3143422c44558a1a115222bc50d08ad0f1628783c48783143c1e043bd8a1e0ef21e1c50f07850976288825c84c31444130425b8a22096a4efc51113bd26f602689bc945b151c29a4a0b8432282a515c51709f528a60ab857d809615f2292c441003d01461ef8524808301040284a278a8e14f22ccc3a707e914fe2a2853e8ad30e041a5429585d20f320dfc569037d06660228198844b0a54112442587b610922c2c22d013515ce2d485728abb16142ae407f815e01fa2b5c0af00f1159e103809a846708cc04d4087807201ea001c0870ace15ac2d685ab0aba1664028800305c128961c1809a9447084c0ec4a2185e60f2a2b7c56f010d15662ac8198943f0f6c1e540538082014a50ec2e908cd286e2ba85788b37030c2c445658b22166a032c041013a0194028855f0ac9227646d830d113906ee02e81ba943305fc10781d8942f0ba41e84a15847a094a509c36b07a1284611e8278941f11bc28f4a0d847a09da505c365013528160458a048b13012c0af80fe8ad3021c2b485888aff15fc2afc5ab0abd282611e8250883302d420c81748b0f0a8c1aa42278b12161c113458f808a163a503c09f03c6089a2cbc5ab0b31163e0be81988b1b08440ec45638ac6161e2d7858e8aeb16ac2ba457b8b5215ea2c2c5ad0b2d15a62d785688aab021c2b585550aea03ea2bec0c301fd15de2bb85a90b0915c62be85af0ae115b621584788ab3161c04385590ad9075610881d4844b0894043858d0b5a159a502c03700f1280e2a284b10a75280628782cb080a0ef24ffc181030614224fec06d06a927ee15a835493f3086c14b49f78a16152429249f5872e0f9a4f9c165053127c61b684e293df142c29249ed8a1227ae00c801b088927a60c3821303a5279e27e89d693cb083c0e949e38012164c2d6854e8a4f150c29349db8422074a452c2a913b5228e1b382a90655228645088a308da11cc45348a3915611bc45248a191462284238889c93c316a42bb49df848a096a2d2c093003d167e28183ca881b02c40ab816e86e70d6c1b9840d0b3e16b42d249dd818603ba0bbc40106a905c60bb808b02e1276e1b3832293b3144422c49d7881214d24eac30d07c9274e10981d493a305fc0e849cf861a11f24e6c4010a69272e18683ea93930dec1c6809a938f145429049c587460e9400f49c38a4213cc12849c18442135a4dfc241051a09d24dec17f041e06824ddc22103c9) (ReplayFast.packedGroup 6 0x2340098ad1170118564b5895b082625ba2ffc2e908d116d61fd8355062e06d408b81c50b6a17fa2e6c0d9077516d60e2811707f60d5418b82cf0b6a007a2e4c5c914aa17322dac2b5009e012418285b507a60eea2ffc309059a0b3c00f85fd8c32295430a45db82ca04a2243c5db14aa177a112c5fd14aa17fa107c20f011a08921b0ca4914420f42046c08d0116076400c811881eb031407a435b82ca221a112c3131715083e05383ef06262dec0fbc173022905fe05b81f482e708bc0fa4113921e2444209890c814f0fbc08083fb06260c5c0da830900c207ac1a1834100ea01bc0098113014e14a455d811502e6115c2828b7f090d05ce5c68173025a054a053c101036a0c240ed85350a1a2aec08a8b8d014e05ce508884a814f040455d81b5014e03640a9ca110e11029e009817f012a07dc109820f01ee05cc48f8915123a246c48c891712260d840228153014e08920bfc01303b2026c00c817f028a055407a89151226247448d8919122e011410280a506b608925c6c7d314aa1f5a08ac1c1022a026a55dc5d70b8e04b4308411380c2044c22c8101036a0c2455d8a550e2e04ac4344b8b802614f255dc71b025621b2009c21115760574009809a97131f0452a87c4822711640894b85968a007a089c061170a044a5c3c4f904a52e1608081b506122e0c0968a110e1a29543854b83820206d418481c1022a026c5c1812d14aa17225c1c12d0b992dee025804f07a105be0aa816e82270fbc5bd80190026045c0898ab9170307645bfc2130a812df623f84f7085609e43d04b7b9576150455d853d094e06d41848ad1003e11f42ef431182ca105a012c0250621014e050805296ab0da45aa459788de169a033c4990b2d00a6014806680bb011402e45758a8e107a060c0c10ae907e624e81f896d30fe45b44b3588122cd2554c46d15512af610b8abc94d70ff45354a478196291a5bcc24505052c6e2a28b1a869300dc1a449e9890627a24e8c20f13a12dde193832507420a8c1e14a5b864e0c9400e82af14b6075a5bac52b0a710fae27a83ea96e704445b8c3f316df141c1444a4387b2290a5b6c4a708f92dae216847e96d304445ae456f88e6148a020c5330a5615ba001c3d9077900060018001000a01025b3c50508cd2d9621a849508a52d8e122828496c30da41098485098d25d615c8ac4927f0ae455645558aaa24fc4ba4b5f816e02cc20e4065919a0ae4453402380460192527c0a9149d277601989dc96bb0e841f94b5b8a120a9c5acc43f003d2d5e1ea851c96ab121456549e582fe2792243c1850a12121c0ec4b53874e0f225a8c0cb0b112d3e24b8441063212225a6c403168715345a14597839207ba170c59705c12d2e11d84fa927310240a14583880a0f0a0ccc583033115460a3855087c7151429c410787c6041a2aac127024224e22a8c0a30aa90d46110829c82fb0fec1a8405d80ba05f42a84b49809e0134233406783c6019a5a3c1b9137d2d16027804b0a060f422c7c19104ad07fe0ff858e9687127c29a4b4189e6094a59fc405073e0f0a59ec43308a52cee28183cc967314444eb4b37880a2a12546c39f080a2a3259ac4a500ee0d52599c39707692cc611d8afc965f126c22b4b2d894614d2595c04f00960e7c1e64b2987fa044409e4b27809e01342588468964b0c3419b4a9589462a5412d459d894611622afc04f009a1566219846686bb07ec2ac43318a06141c0c44311813a0d741f1829f06620c442af859c9647157c2d04a418a8a290258fc343148b0a8c19144eb80f2275c03e4133815604cc03c44e787520ac4284414989ce14ac27541078292030409081068beb0b7422b42778a2a09dc2fa87f49393120428445f58a2a144c51385a31392151c10c82910bea20fc261809b10060a2c522880f070e1084572c161053129162d18b1f094e13bc5728a449393129c20083f7163e203c57288268a4b0f6c20d826b139109de2d185130a2a2c7c13b8271144e168c10c84a7051614542798ad3104e1d6c572880f08020a4c0ae815915ba14943834b21930a24f213bca27051613cc1fb827704652c7e41f84b9108112061b4848105620c9257dc54707ae2bac20f8a2915f52c761c38a6794ce2c52572c4ef15c909de0808276948b168c253883f104e12e45228841061211e22dbc6770c9a036435b45b58b6a16e406c85b6963712c429c4b198a26147258bc42b08992c5620184209627113c277851e9623056455c4b0f8a6604fc09e803700f92c362198456961710a42264b098492038c12f4b0789522c1621684789607129403b81f096030b0c16a801e95ff00e40404afd8a2e10b427d494783c6251a57dc39f07952be615c844c95ef0ae41da4af588120d42579c0d904a52bc60688ae695df145428f4aed8476094a575c3ff07ae2a12574c42b089d2b9e1ea8a7495cb0c3423c4ae38a6604fa570c24115a52b7e288853495bb040c13b4adb851a0a6256cc3d5138d2b5e239851c95ab0db426a495186de018c4a8493f824a24fa569c1b904e92b462948185830a061c2844acf8a12061c1444acd816e0e4a565c32506562b261fd82329577057413f81188b4f144c28f43dd88e2147a098c3dd04de2aec0ac816d02ea0f6c0ac85a7080604c41bd8ac78a8e106a098c26b02b22ae4144813104bd09ae025826a94a7)) (q (ReplayFast.packedGroup 6 0x1c643e3847d099a11fa38cc4090a1a14d42a2871b0b521c641cb873b08fa11fc254842714de118c3ea473b8fb22b643ce473988120b1c16d832b003e023c04b810d0e4305d409f471b8fde11f423f84a9084e1c6a38cc4090fa21f2c23f84f514dd132e204850d0a6a15142d488a30f9e1f143f687d70fd60e5c1ea84cb166a0d8c19582b108c61c643f244cb856a0ed2243c4090a1a14d42a2822516c10d7e0da830906be2e221b0c54d09c50d7e18481b506c229541af839700ee102448887e312b229bc2d187d286c30c240da835f072e01dc20489110fda0d8453785a30fad0d8648887ed0fbe0c240da8487094e0da419582a3166a0db41b087eb08e613421b0c5c90e460d821afc7cf14aa1f320bfc01302fe14fc1af87210f56286445181b506121e8c52a873907d611f423f84a9084e11ac26581030e551ce6462872f0e762162390c7ab1432228c0da83090f46295446e847d08fe12a4213846b11b50d7e009817f0f421c843d58739036a0d7c14585408e731ce43d581b50f5a213442f839701b20edc1ea85a310a91c86009817f0e421e823d6c10314211c8642987211166036450a453f8f5614fc10881d9003a0cac04b82928f570da4109820487d70fac23f47a1802605fc3d087a38f46076404c832b0f530ac44aa47a3830e114a3d0c1b506122e243d18a5516fa1e843e681030de11e8e3d187cf0dea1cee0818a508e73150c29e853904220da4102c1d9003a0caa0bfc857002624940bf820487bb144c1ee471988e22c62379c7a90e750cf628183c8844b0b34586417f82fe14342d488a3036a0c2411286f308fa11fc25384a9084e118c45c8719067a21aa379c8bd0e3a0cf4437422582fe14342d488a3036a0c2437982250e6211f423f84a70952109c277846315121c92398c72907aa271c38346f382fe228c0da8309044a1cf423e847f094e12a421384630e6d089618481b502fe089406c847f084e13d41dc82b508ad08960bf88a3036a0c2439882250f8e11f423f84a7099b12a421384630f85089645181b50612089437b847d08fe129c254842708c61bca112c309036a228c28685a90e72243429689590a820a2c11287950fb2145414b847d099a147a112c1b506120f540b289c70f260e5c23f8225084e0d0c03a8aae8e731eb423e847f094e12a421384630f551cc623f847d084e10b4253871b88c61fa20bfc50d0b5205fc45d871b10da0cf6398833c82ff14342d4817f07071c9c39d83d5138e1c120bfc50d0b521ce44fd80d902fe2bb4417417f87060e5c0bf490d8a1a14e41b48b61065610cc157890c93f714342d487390f5303643d449558546115a39cc7d70fda1c5e3e283d50c590cf619e85408c5b271c3cd433d86d22d8419582a3161908164928857002605de10285470a7a0a4429c836906562554151838700de05da102c1b506120cf439c820f040a18b452a847d0e2e129c2a08731851627ca102c20514aa11fc39884ef1511081652a80d908fe13d41db83d504091ce639c88cf11a2230c412c4730a3e145440d4739904a1cec39687270e72258e1ea856e904b036441288f511d223cc239895f9682147a412c383072e03641db83d50f532bb4421438391c62b64412433d86122e345c4833d12be0e0c52a86f08707295423e847f0fc61ea427783d502ca0e0a4afca550fc10cf6184833c89cf0da4273832a92bb27cc38b4959836a0c245b649558656005c55c433d8fda2e345c4879b07aa145419e49258026244248fc2cd08b1247606c8732923705940974919885211b42264917872e10a411d8a2a922b0cac15788a307be0f22489c0ff07a1244628585430a720da419582af0562243242bc37910ad243e00f824d075614221bcc36906f208c40a448578462215a486c50904f614f242bc0130656005c0fa81c100de1e7e04d872385221722386c3d3079116d62a685d70a6a2c442da462d90da295443445c78a92171c2fec50b153917c613f85c88baf153421045c98a8a14f22e3c33f09d916d6280828480270054009456784222c7455c44cb94aa11f442c84a910ad0fbe1748b52802b0fec03b8a6b002a05041f983af012307d410381d9001e03ca00aca6b0626042c03b81f5002a08bc2b34015802a02440ec401387f6004c1194383882e132c28e436187122ae21afca2f0e190cf63f58ad70fbd089620b836d13f60ed2102c83b0e6207de06c8aec82ff0f540a9c0d9076d004e009808d8a8e02320a8c155013502361898151011a2e2a0a8c3ef07f60c4c5bd8115070e01bc21080a7816607d2009c101036a0c24053801302de05fc0a88153142211fc102884a82ff0c240da879f0fae11fc27b827882df0c4c18b816f02fe175c2e3861101b22bb42f8417f838a045c1fd817f003e0b6c1aa416f862606d4184816f03ed083e52a847f116e1c8c102c4f715e505be3168a550c51054650888548027029c1f7820f002600041b040f581b2095a000c00100260cf422c400b8a261482000c013062606d418480010bfa05fa000c0130b6a09fc18981b506120e0c08a800b01ea00045c1409d87a609aa01fc3d515ad0006027804d0096012401f816f0b92089406c816512aa258c4ac895d12be24940a8820506be027400045b580260c4c0da8309090e05fe0bf8114802716d418980128e1313d423f401387de) (ReplayFast.packedGroup 6 0x129c39d47b5846a13b239dc56d0e751e8e28987988f430f543ea479f88b2114c16d8a768e8f0a2c4fc473383222a5c40d472d82ca0a7238cc06103d11c56419861b0f011c1611a809a8deb064407a46f195ce1df2210c38508411bae06c86e10dcb29d41c28a7e8dc3036453a83d515da20aa317c161053917761c2841a8b0b271c3cc43e1846a16121c0c2e907910de61c084e2825f00142a28379025e0f842d887711036186c46145b18a8a0c2437d8b1b0a8a0c2438c88c087c315141bc812f06121f1437d87c083e3145c507412f800a07c458d812f07c216c438a86e50e661cb415c85d5832228da2d8c30903e22c6c2a285b10baa18bc37045b18e321caa2d0c3b104a50f860f8854506121bac37a85d50de107c61fe85f11482296a097c0050b42177400285a102260c240f885450df603642d8870500c604bc1f08aed0ff90f860b28aed107620ac1f089f68e0b2bb43aa41f181b207c22d0c3090b420c2458d85450e0a175439dc7dd0e3310b4386c539094e11e2382c7b50df7021429c43798f520de2379c4a704360522317c6fb0c37064454b461787662b122fcc2b914aa0ce40f089748be30ff45b945dd861217722f0c54900a1177606c85dd0bc2018c5768339057220da2f0c58f113d177606c8aed0eb117661ea89c70e7d175615c856d094e173e4f883348b97152427145c5894e118a2e1c6f50dca1cb40c88a970e0916d6088853509fe0fca1dcc0d1072a0ee22d9c54906cd16c6576880a8b431d1c3ef87b70572161e031833883e307c453a454b87aa002a29fc21b03dd001600283ec899b11bc58c43ed846207ba13dc2b902ed020e057807a800b001404182310a8a071413d8325002e006c18b4379864a0d9e1b1836909c50d16145829686870364573431796021162170ca4f03e909ee1b1836909d1045e1d7811707e5083e06c8aed106d04b61b18324813301840fa4083836a001408980830612083c58d8099025a295413d82b191a2165c464427b94aa1bcc58d81f114aa29d42cb891c83e30f4c5a9412d963602640f888c3074e1c3409641f183e22dac46041f196d61cac0fb8834813302640f88a550457165c3f2420f8a8a142c29e85fd0a7209ec1f689c883e31f7c5b587dc82ef03640b7cb870771056e15c83ba825b04b448081150e5904b623f84f50b6e0eda08ac0d914e9044e1548367064902663f18a550fd9020e1fe811107e62dc427f83af055e071429a83250a9a023c04b85a500e21c8200ac00101060d1400a4085894e15b2041c0050106025c19582af0002228c042808d82be0f42042c09706560abc451828702b60f42041c00101060a242808a328107001408d801b14820caa02cc28302ba046a00ac23103e1004e03a81f0800b0fec18980010e4615142e4828f0a6a13fc5bd822b1562026a000c00500020264009800505620002009c0050a7e001438c8000800b0054000c001000a1e8c04140058026000400281b500b602140468059142217e2046c05b1422171202cc05b00b204b2042c5c30bb2295c2ea40838026021402d8059036a0c240418a550c2e04b42e5408580b601642f085cf025a186a041ca550bb9000600084010a9600140428083070a05da042c0010a1a16a2041c001000a10042a5808302ee000400284cb08020de42da806f1279020e00080050802152c0bb8001000a132c20081c10bae0de40aa8b20800b02345644001923e0004002836301060d0438d4083922a044a002c00500020452002c16f0002228c00984c9000a0de4107832b00de161a002c083000a021402d8059065a0d1449a893706e20b842d0420f8002132c0e083790f3d05be00085f1022b2444089c1770003071418b83fb1592045c089850d0a6a00041a18075170a115a089cac904fe044c1a0853d0003000456441139592045c1fd8313062e071400981b50612133400f811500ea07d405981130a6a0006000816e82270164089862f041e2e32266c5b114aa16ca243ca1504a608ec3f9435f82ca1b121aac32b06c60d520bfc3d314f1024604b80fe8027004c0bf840900ee0d7c048409980ee1024048c2050132047404881408133006400d81d901320caa102c095012e0812235c0d114290d7e0bf801310ae0ac623584cd06be01dc20481b506120ac42d184870e761e82235c46b099a228c0da83090562168c2438a550f9a2c1c23f842709de14841ea846311cd1f364758ad9107111ae3e7846b09991cee23f84f707d6040439d446b914606d4184891105621f34583847f084e13bc27b842b107623f42358541032e0a2c13247cd94aa240a266c4cd0f9a1fac3e788c28fd7209446747cd8f9a1f3e28685a9090d1f3626682b10b461f3447488f30a5220ba3e6c3d50f5a148c23989c7106d1eb64e38840890f071403b84868997005c26544cd899a0d7a2a5c50b0a9614d23d5c3a9003d133603b84090612244447188d1108608ec26682528e3301dc20487188f432954457473b82821ce606882528e3708c40fa452988e62bba158c07708120da4195801b00220abc158871b050209fc28485290a791c6e07981408e331724520827f0656050400d801101e5133652880d102020502243c487058e1ce4265c0930655121e59a836308ae11f6158832a86bf10241af850d0a6a01dc45181b5061224442a284870996))) (q (q (ReplayFast.packedGroup 6 0x14842e585de85770ad4223874d0576153e080883708a90aee2f285e707aa294414f82bb0b26153c0c589c2831f1b241cb8573061a272c08088370ba214842e1818f07a60ce43bd45d189de145428984790b8a20b22bdc2e908c5063e1cb89cb00b60404186811f04e2148406083d30b86174411d84fb04a2094c1348431031e01142bd45d1867220b22e1c42d16d613ec0da85c28ae71b241cb8609101208ec28a84fb15fa109c48a8898867320dc1748467079227945b740dd89362cf205ec80b023e0ce430186bb061a09c405e85d30ba21d3c11d8515152e094c01685e909ea0e641cd847f01ba05ec2b945e9952e00b411d8b4b086215ea05ec30d100e02f411d82510e120ad422a8459084e14ac38640bd861a201c2f485ed0ff2245c27a84f908fe094c12881b7031e077405e84110539245e18689d513961044207810105320cd441b828b056a115c295853c900f1484277884d08f21d9621985c585d21712303c49b08b102f61f483e5017a0e644f3460588662872301c80b023e1d943018607100e08ec28a825304a2063c0c5860507320e6c4f346058c0a224427d8afd084e223c48ac45505d20b54161891188ce06743f243399016047c22382710c26183c3b588bb11160c3440a823b0a2a094c128818f031615ec27a8399073611fc2a781e10b260af419c457b93aa13ec4e5814d085e02f42bd490d8936114a45ac55303162a5a20bc18b0aa50fae45a889511a20c3419b8061103e08ec20b8161152e094c0f080d107d6040409d4709861a0cd419c840f03c21c241f2457b820a15ec2ab48e9906e0cfc22b800f0a6602aa417c89b105e23644e588f4815704f40a080ab00f9228e24d88a291bf0e5c4e548db911622b445d830d07d522ce29084f10769228e41b8452913f0c3419a486b887210dc3f2485794d612841668a7b1076215622b8439168a1f92429c5150a261ffa426c5150a26206241dc4090942004403982db06a920ce41988f1105e2cc447a48378a0a10e419f482f91b20e5c45f45698f9e0a0a000c0010ad120964e38792812710b4254847a81130124027808901262092414c7cb0f66272c3eb482587260c02405c2d100051fce3e782848fd70e7c28447e58f9e007c3efc10d067d1f3e125824d003d0246451832701220f423e2c1010ae304f40a080ab02e90d561aa835282cf03742b881668f6f143424d8a328f6b143412584390a11000e1cf840700051de61e983c48ecf04044e5473b8ece0942112c4a104491cce27b82508df7018c48d46e1894e134a317c36f00c60cda2fec22109a9177e28985151079175e3b8886d11222324110836f08e2135a2e5c43308a9171e00f824b16b516ce16b85678942115a2a5c191152e20ba265c0d115090e2624e8a82822f186c4214015822e00542b343679052186c3bc433f8512276c14242558a0a0a0a099c25502661142158c0d115d90a8e2898a64845710e4229412b80c604aa08bc00107420fe45b4811707b20ef4549803b01d904ce15a80d1078500565058000800b2bb44e380d107a60efa000c0050dc2175c24e813300021f14461822b0a1615244eb80150e661dc2115c13300022c6c15840018bae0004002849d0a9216cc26582a30a7a12dc148822a854712742e5833f0bf905a640b86e50e9d000609980050a8a0004438836702661fe458d886b0a2a283c43440018a8a00141b38133000a159c00085450ace12740b485450ace132c18483e3094e0da425b832b05460e2429e856d0516257445b4383843618ba099c0050a8a0d9c2a28005099604cc29e8a41051e0a44193822b8b8e026a099c545000a175c24e800102d2001458d81330456152c1c189071086245c4714383800a04cc2eb8b1b0456132c4518a4106560f8c15782a3096e0e241e483d314ea03641c1454b96362404474854b11f108ae3ef822b0fd904ce00285df06c215142eb849d08020004099436789360d9a2efc5df000a1b8624d854506cd177e2a28b1b0612175c24e86e10a16275c29c84a70bbe1cea2e3c49d046a171a2efc56d0bbe036423c8aed085a20d2370c6fb000a175c5208b1b09960c2419582a307c6129c25b83890ada1b842ef4389893a1c8c04d83890f991b8606c86e10f6d1bee2a283090df61ed23e6c40913f9000624e80008f6b1f4c3f186f195b21e5a2ebc0050acf290419344eb85722cca1b0c3630de105a620083850267175c099836906c104ce265832b127a004405584eb026601e42808289050a05a42b347a98322270a3b3c2390505000600a800104622c0a378c385064d0d9e3d4836706551bae56088de8dcb064457445dd880217722e1c239051116c6282846285630ac4461431386da129c0a4400586260012297c76703e21d32189c5330a5614bc24e853d148214e41928481055e0fcc13e8508825f13e412a4005825e0fec2a28a5d025e15142e1800507c612dc18985b10c321ed22e1c2910a7916d62cb876e841f207c40b85971031001609783fb0a8a297409783fb0a8a16d4002820f0b860fec1f184a70a8a16d41848b1b0ada177e582872a841f04bc00285df06121bac1fd820f0bfa03642a283fb0dea1e2437286f08dd70fec1f184a70bfa15142b680d90dd61ede576883a8bbf1514189873b0bbe14f414782910f6b026c1c487b48e77151458d83090a72) (ReplayFast.packedGroup 6 0x1b6559806d16f205a42a085730f1105a60368b79036a2acc0b481fb0b92242a0b4cb63020229ac07c888511c60e5c1f383510826177c2a040f996f206d40fd406d9566199c559828b0a221b6c03680f9162e0ae455f820e81f329ac288816901f2087e57484d303ba0dd207cc2450b56129c25480f880db0a2c535851100da05a410f8375094e0f8c36e421f8a220a5c0ee8975041f1b742dc86b082d321cc44385b90b26218a036c28b048a16ac236806d157e03e6300888305d2118c21f843d09c6007a036c28b157e14441228a6b09ce0a3c2d588730c02220c17484c301f2040413f8a51061a218c03682cf057e171c00f850302c706740c440f9848a144425a82890a062794233405f9566005c2f2805f01f2058c2cb876f14061dcc239851f0a2a1d3a0b1c1630f22206c1078169140611cc40e41638a2a07c430d851f0f8611cc50187c681f30a2c07c881b10da087c3b840f98856058c3a0874f047614542da89c709f60f4c1ca826701f20a520b1c1630d0e087e0f88abf0c361f0c58d87c682c71e9430d87f880bf179402f8b7913ca2de40da8163103607ee060837482c714540b181f11192147c5018473119d058e28a8b79036a07c428f837508e6129c29d85450bfe232a060c4a70a81017e32e86870d7629ac122828b0d661444138851500be1484060839509f20e6c35184b504ce099414b8299020207ec2088551061e0fa2060c42b0a2a13ec121805f023e14842cb86a3052e0a6410f816308220f9c1f280c1061e0d7413145e595661afa2b9c4a70ae516e62a285b8856f151415b86e5093a271c23787ff0baf12c41bc42b783220adc4ba89c71001174611a838f0291063e1ea818f08e62d5c37285151001171647a88d90f02164c44d45b9893a275a2a5c54b0fad106620c856c8b5700643ef45a18c3620522c9c30d0bf115e61dd80d104bd15ce0da837488330c2411081e900c226ec5628477056a10642fe41e780c2079a2a7c2b508a112d6567833e88330db41a64375885611ea036c10908120aac04d806d06990aee17383ce85570dd45124137861a15b204ec26d0a4d022615c8b16805705d405884190601005e5358017011216ac2a1802b101602741e9826b011220ec43584a1154902762d585430af2153c4e385ea802f02242d585430056005c04e80890b56150c01586250a9d02762d585430a9e189c56c85ee802f02242d585430056153c04e883b002e128459982b510a902260448545026e014415d413781121edc12288a3026e097a044c4b501121b24044824509c6202c1558611115a222c45e886b061a2c1c12f88b901be1154580819d14390aae04486c101121abc04486cb0d4a197c11085728113022412284e3101614342d085b90b261dc430c889110da21ac1b785fd0bae129c23284630a12067415545b99016233c1ea87ac8b43022412284e3101617142d085930c1a1da4444886510d60dbc2fe84a7095222c4232825f08aa067406f8b008b43171440585a10d5a0914271830d1016164415a84550b7221aa2e2c80b0d7a16860448593848a2bc412f408981120914405859311ee1e0443c82210b8a20ba044c0890b421b0a155c2ab0fc9022604485a10db502262e885a10d620c3412284e30b220ad4044886b08a9177e25385fc8ba70ea428445d18b421b722e2c101068a2d8a2e1c3a905c60aca2b9c297051615cc46f45a1848a164e136825a8af318842a7457382022d8a2a7c2450942138c435845289eb04044fa44e381ca097a262c0ab0072050225acab30575109e11084d2882f0b5422a42bb94d600aa15bc9c70fed063e4e38802805700ac0c787d10f96202c3de83d51049063e405802b031e1f2442b87bb0fb61ebc3f6830d0e962944080883711461fbc1b78b0704421fa42e284d4831f215c015818f10160adc15d83d50817271c33443eb938e1e7215dc7b10e821e9418682bb0f8e0dbc1108b0709aa1d943e14339886615ea15dc30d0a8a228c08089cb09ea1c3215bc80b0e2d063e40587bf072e1f5c3d9830d1052040441b85d10f2a170c4e387d507a60ce205ec4b506fa138a015c857017a00aa082c5a115f900ae01586c280b70ba4182402b80560e5c02d86db020a063c18689d5081e0cd41d981b795da1a520c7c60b102208ec57e82bb114e0b54161843305d224420a6c19d08cd0416405805b07a620bc08083391065016e015839716660edc06880d501b6063c0a68667072e0ad40db811f04e21a5457e82bb13960adc4ea810100b6102c082857907d6157c586852b0a6614e429e813d0282130c262829113090fae31d88b48577172c45341b7847208ec47487671021053615a83971016047c138889b0c6e18cc3c0882f056e2754080814d11d2041411c8251082e15e20c7c02b072e2ccc15a884304761154213843309f6145c483402b9016111c45f881f11a2187c3ba8623112a08ec186818f07d60cd419b83d300560aec27a8399073611fc15e81b713c50aee46889cb15fa040419c88cc831f0db41b788d30936151427184a7096211e421688cc817b02f40c782bb07aa29cc4e383b5056a148428985cb10450aee40586b2831f202c45688d70c4a208411d8515138e094c1d88afd09f623542138914817b215c05e818f07aa0e5c4e38b33056a0edc06a80db0576153c1ea83971396)) (q (ReplayFast.packedGroup 6 0x163a2b8c0c701d909a60c281d08333018c33341578ae2055c09e40b1816205d2022c8e711820f5447e404380860114134405d80ba066207dc26901f6010c4f0437187ee0fca1abc35706e117a61cf82e907b20f222f3c1a304b5179652383d0829f140c1f940fb84ca09a40a780fa8bc7141c1e5455f8cbe0f5432e4557938a0ef2270c1b5145d0d0619083f0839b0d0454f41c1839a0704000402f853e00bc2ab43dd895e13921a2c4af09150c161fc8b5c809f10ec1b0404d85a22cba025cab30c6a0134318804b07ba18aa026c04d00920c1402781ae860b2acc31a804b054618aa027c5fb0436013c024830509be13841a2853a80972acc31a804f00962d242af8b3b0c520f4c593856f0c61177e120828d04c90f8e1ba81b503dd09561b081c904a90d8624c8a5e864f0c9c24e83611279027e03b83e28053027c014410f87fa043a2ecc4a304550d3e1fc8aa28297151453440078296001a066c15f01990d361a7853306990fa61f4800089670ffc57d4149845a12cc0a440a9815201f22ebc4370592115a2e3c49b05ba11622e2c0c9028116fe0aa811c8b6b056409d410d803e04343f945ab837207922d0c39f16b5164e0ee82968b1f25044c781df131116164cf8947130d15e608680df02810e1e1c389a1129a07844c84387870e07740f18948870f250c0ef898a821f043c1c34573840e08342454551840e07422a7c15d0239152e0dc8a108a4b0f5434b451d855e0c8a085c10b07e513de09c825e89eb114c28284370872097c273c0df003d13361238249003d11ee1d383b488ef2c2412f8247003d106607482608823101c4e2801f01c20efa1f4c403150d0f9e03b8af4818f031c064850887cb023c04b817487c710242114023925a008c4a943b587fa0fc21cdc4350932114a1c3c3af07e50d760e485f106ba0dde24c81c906cf01dc0f9435d839210d424c848f09160da44aa832285ff11bc23987e685370ba41ed8302852b09dc29042638002151c513828f0522100c2924085810a168a128c3db158d093614881090509083e1c38377013504ce20383be802f101c1cf8004800300040998017041e19da000c001080e098c11c82fe8267098c28381330002101c12683d3077e0ef407382c10b7e1f3a126c2630266093414a823904a2064414d4295849a04cc55987890002101c1318507043d09360998263048a2acc31687ec826704cc1318001049a101c11c8507052a0f4c39c83be852b101c283821f05290936126824b0a0e0d7420383d316560efc1de80e70582007a1aec245138e15bc29083eb0a262c6c3cc41338002098c11c850715660d7409981910ccd04ce203842b02650d761318245061f2acc33f42ff87b21ce454242b7887a2d620a6c43f02990aae16283c28537271c3ac4295938e14842b785130eb62c6c3ab426380020e7c28785ab0a1212d408480ff07b2167a121c39f043f064412b825101a213dc2a783c2841f00040fdc0e9080e079e1ec8a84831f10f41728466822f0ba417f403f875210f42844001800200fc00b86c4807f00fc00b80010d6e0f5407cc9c70d19017e0df83d0807f000400b8ab30da5000602f803f14d6000407c81170efa1d0c3bb842b072e1d4c28a8b4a822f000407c805f007e045c2a581fb0f2a165c28a87d50a3e280c23987d8822f03e4000854b000200fc02f80f9022e0a2c55f818f03f6165c0f341fb8322163c30b89c283cf2c6c3ea418f9062186c3ec41178f4e186c3fd40f98002197c02f803f0002045c35280f90a7a15042a284a711e611cc213411794d61a94364828b0a222afc36585b90d82164c357406d95de205202fc0010ed6017c2d087be80bf00043b5803f14d6144402f8b6316f204040da88db0b72205429488bc80bf219c40a828b03e22afc45c8b1b117900fe000803f156623d4215805f16f206d4060847a807f0004559803f00bf1c543ed403f80022acc45f8a6b156621e4288828b0f02171455f85b911ed0006535805f00da000401f83d50bb2045c0b4c3d513862ccc2258522822f271c3a8403f80be00041ea806d007e1ea41ea84cd138e1e6c2c28a0307d611cc060821e807f017c00083d500da29ac1458117007e1ea41ea84cd16660ae44e3879b0f1e16140b483eb0a8a12742eb41698442079c14d403f80be00041ea803f031e186c15b8800807f017c036800107aa00fc1f5878d0a2a0f5428e846f1636161201fc78d0a2a00fa08bc7a910490006559866702d22acc02f806d041e098c08b8593052a0aac0c88ac5056a07ec1218409093a0002155c5c90fdd0a562c982ab032207ec20482948557164c11087bb053a079e2048221072e05840f3429581821062131cab300da1ebc0c88a971009083e5598a6b00da083a0b4cab30cce2acc535805f00da083c08b8a6b05160a441478169048610ac2c981fb093a151413181910c3611442fb82b5055602f43e6809a84c712742a285e303f202f438242438fde186c422420f86ce1f420b4c169041e045e08b87ec841f0e5c35582210b260a6c0b081fb0812079e0f383b7041e034426b813d082613d20f3c161072e104420a89f507ca17f4080847703ce04fa107c3b7076a03442258719127107ee3dd861b102105a655f887280db01b44b183d5048a14444e3852308de05a434985b9163620320b4c2b90af1) (ReplayFast.packedGroup 6 0xf32334c78b0df203643f845b58b6a19aa331c39f154d02d629e8ac7016a15d2324c6bf0caa036433f45dd851a286a2dac64301b21a5a2d0c3a7046629241e545778d961aa40b2865286b723dc1ad873c84eb12bc29c42278a02141c09141ff943609d4113857703fd134e2828507030a28645118464892310ec24840b5816a1922104c50f0fd502de05b82088557101415541678876059a0e6c36303990d16249834482d7151c2da40af87f229b2043c0af010d052e28785a0808f100c0a54007808e001a066cb51019904c60b58130817b151405e40ed81da03c401d834e895715342ee4055801e015430081ae843b087425584d28cbf0fe45a9811314d90a0624f82008027129414080130f9d14fe24d853e8cb727fc0d7465185d20e7c1e4464b8a1a2cb2324c36503c110862a68401084118f630089bd05050ed61da831f0216026a31ac06303d1124625c855d092212644e8462586922b7a30ac435059a2cba059c0b302e918460e781888c0308540d045f788522be22f8c49713ad125624a8a3889bb0e9c53e444f8e66113a26cc4dd09b214d22f3c3e7088a27ac00780ec8a93152431a45b5898614e22c7c2cd0bdd1616007801901dd0ade07280df056d160e32786b901b219e22b2c5af0a79032606487aa8ac3031408d4083806e020a03dc03700f5156e24781f306d22c7a0ebc01d03a2075c1098b4e8a6312640e481f289bf0dbc26844ad893e1c6a242c0e503490c5e2a2822d0c0108ae115831688c312b40274417899a097a20ac4550827141412f42d985b2160a207c433082d0fb625281f487cf006c00880ec83bf184435c41dd83be253c4a281dd12950e1e35686af07aa1ac21b9c39f0bed0dae12480df04bd0d5e24c81c9091d086618d8a3c83c712941f341e184322ad20efc1df134607844c941df83c6077c4c6432f82ba16d2104c20d0ac90696122825e8307156c2b04181893207d20bec4851445056e10481a0828b120c2844123830a0762083c53309d903ce0358142804717240ac85e100460f6c1c5841c8143191c32583d50ca9009e1678055060d008e2e4815f004600961cf846680470b8c1b585c902ba12bc56582910a8a2af40c18181004e14442848637072a179c0298abd0306060400785c902ba0564145808b03f224341ab807d00460c1c0d3825a8047118417a802501a2008c2af80f30141008e0918022804b0284079855f004a196c083815b0ee9041e23783b70edd00964d989b712f626e44a9892d004a265a011c0a101e6157c331866708de008a079c38701e61b6c3508ae10d2903ce31283d50d761a5c570868681431b1433086b70da60f541c34053893e0fb2013c2e306d617240ae84af1596022c2a28abd03060064007815f02b209bc0798027034a0bdc17882f503f20f2c59784ed074e127c587803100a616142af812280a718f4326863f0322163a013cabd0032003c079808b0b920dac13782e302ba12bc5658291030606040af8159028a13240d984d909be08c41158027023e14c409d863700fa0cb40be8053125225fc4be89810142103c1b9405380a626ac4bb8971020e26b2029c0a500a626c4209837280a7029420a805306e624aa0bec96b12da249c029895a804f09bc1718079004e0ad416f832d02fa17c4092832f12d625bc30a80a506e5009e18380270c6e194431e86430372248a2f8c6470c9619542f886488c6f0f1c284455f8abe199a085c3fd02150cbe092895a804f0494493896b12ce25a4013832e8b0b04942c28637125d0cbe0508b23065d0d5e00e8183121a0b7a032c06511f90cbe197835682330a240ae8282819f033c08c4555889213ea09fc409027d048e2aa81228cbb0b445868533148519162018a2c86f3151424e83788c7706e41ba463783c2077c4b246358462139206dc43b01b518ce250879e8c630724033862d83e602b403d423f847e034c129462b8d9a0dbc358462985fe1f7423887e08c4f284c29c46258b2e1b1a311c23103f10d1e2cb8678810f0d1c04346218c1a187e367861988e21b4230bc67f03221b4a308c3d50d8d1836239860b88de1b52304c3d50d95180e46388d308da2332300c4b709c917fe2388473008917f62388473118117ee462846f119516ee39483d50e3914fe1c784ec88cf0f641e54431887612e424543b1851a26fc14b81b50a7d012e02586c516361b2c55983b10d9908062878200885f031c00f43b983222c4a1d8c4730bf50b5621d82e901b712e423140d583222822025c4330096036c06a867508aa17f412d40d588662acc366868b07721ad406a86c9092a2cf206ac23b0a2a16ec06a40db88662acc16a40d5938e094c06d83b101aa13ec174842f0862119c0cb80fa87730b4422a42d584de14340258455056a0b5416182d1099a1ad428483b904bd17f616a82c3099917ee577868a8bf3128c22945f7880a0b5c1de455784de06b20b3c4b908c9051e239872a817702ec0a381668153101c2ab4031806202a22f8c3d5166517ae01d83bc88bf128c59e412588be04942f545ef894211622f6c0c501920fca1e1c407078514c6298813c88bf049c2f5418f829a063c00f441f880a0f1220dc41b016a107a22dc45f1332116c4cd445f88be11744da41239262255c09189608bd724ec0908932824b04944b9458f8c9218f43288645061a)))) (q (q (q (ReplayFast.packedGroup 6 0xf5441842fd85fa0c9623985210a2a20ac3fe84cf0e010bf602685210a2a07043ce883105e70d0c3834235846a17fc3c4846f04290b86168859c842b1d64475420b84761fd20f0c3f9015e0d8c19241c1903a11cc40b414985a60b0423b410987b22a2a026c04d0212127c11882e082130df41c7838b0292085402681e1093e08c402981f5137a06bc0848545062e2b7c11384f682130bd417e81090eee1c620a4c04d07220bcc0f0820b00a6052450c81d90032063e174818e82132d8c5bc81090382026a1c8c215009a0bcc24f823103ea014c28880b91432134c17a846904be136c31242f3809a078410a80530416144412281a5038a0adc3a942f182be14f2170c54509d90a9615283c8842b0134118849f0a322c6c10a42358f4211bc3e983d50f8108b628a8513106908562ab89bd03dd082e03884ac83c3013458d85450c4602f6118849f017a014a07eca4f035d02f64de82e081730ebc0d7404d948203f402680b9071e08d402b84070a1e0f641cf8a43078a0b0432d8410817303f428c839f0b92082c0f0826f045a08540d6404d81fa151425980b90936013429f80bd062e140c0f0c3d90456172205cca4101fa282c0b881e1071e08d402b80b907b201fa0f0c0fd03c2082e1ec839f0b9208ac14784b7045a13941cf83d90a1e290c0f382c108360f244ff82f1035e082c1e541e18a3229040f0823500ae09bc0d941e181fa2c6c1ec839f0b9207842998317045728fc1e541e18a1e0f641cf81e7072215c207ec1e10a8a14fc0f0849b045602f418b83ab1636151404d85c901fa0a2c1e583d107a60bcc54d821b0f991f0e1e582ef07a107860838b1b0f8613c458d87c30a8a07e410d85c905161f32083c38b1482168c1ed8a27020e078420e44f18a4213c428a8513109a1f2c40647cd852e214c29047a38a2a1e8a3e5caf710691f0e0ef846f0d6d1e863d087c28f9320b41ea88188f771d9c1d3810f12251ede28383c88f6b096c13080e509991dde0af83ce84d7091c135407f80fe1dda3d9c2d70bdd021e2a2849f010d1ebe4e3883e8f5b271c41a478991961e2447747ab8eb6203c5568706819f033c51347a7938e1a4a097c0d9025e054a3d2c5cb056a22ca0b6c16d08391e7e058803102850b8617081ae8acf0b1c2b3479b897e0c8a063c0c701dd1e460ef84710c1114fe11a853e8c67120429c44a1894218ca3c7ca6506e5182630486bc8f130d0c39a475188aa116428187508873115420a84370872106a3c0c3db00b51df620d84768c67116416386328ef327ac063477795fe00c41834771913a23e2362c23100cd1ade36283d50d6d1da616084108bcf0e7c1e845718bce15c23b3c3a702151d961ec83c08d8f0b4c3638306878b0b4c183803307891b1e01983c08bd70df41c7809a883703ac3b243bf801a01c436343918bd60efa083c54d16be0e44083841a89cb14cc29684e48ecb038c00f47598e5e23141a187e08ea7032428447518a660ef2331c0c501dd0f5e1eb86628e9b101c529413f80ee04fa38ac49d167112f62008714897712ec25e809a8e97151455047438a9e13123a0c2b501a21de22f6c3f90b4103b62f680ec899f059418884cf05390d96114822f013505b6047809702d90d361b2834c8b7f16fc0a0454f8a9e14f239ec4c70a81055e523815684d7161412f415184d60542372c26b0dc91b0613586c0876b09ac1da401384d6004a1f0c26b07c1105e1358416819309ac064473984d6299a15bc26b056d078613581e08b2b09ac2ca40a984d602a20c7c26b031d15a61358568845709ac115410d84d604320a5c26b029513d613584f4882309ac20844cd84d61332107c26b041d11de13584768e6709ac3e7463384d618ca38dc26b16011c661358ab8808f09ac023409b84d6026a00fc26b003d1c5e13589c48ba711042e94715894a2b7a386c56f05290e0e57680d107da0e0c5554423874e108a2a5c54b020208ca384c2b914e22d5a2efc23107d908460ec8a23042214ea2b9c101036a28421b3c4a506cd0906538851e83ff090414685150bbe07fc1334549880215d2248c4a7093e15220b3c0db02ce2294248423785722462056c573015a08da1d6c3f7016909d62a28274868309ac1d68341003d1c1628482ad84d60ab205ac26b016a168a027c4b9009d0f7624983dc8b8b12e429c442382161592157c1c5081201dc2e282a5055e108a2e2c26b021a007c13f85c48be710ec25c8b75091516fe2df814289cf09ac07284e6885f127421745c181d20f0a151c3f9152109ae15187050b8209ac1e989c70be50a8e2e082a304d5170613583df0b811c165a28b488b270a342c989be8df30ad41a743ed80ee0fb2280c49f15bd09a624c81c915020a1c28085050a6a14dc1b042138912123c10982688dcb14343da890e8b631d0c1ea8740875f28640f7433b85720cea172c2e50b610eb61d783ad003d0da64228887051a218205ac547016909f61ab836906c1033e0ae827d019d10be2878a3480930124019842e806b00d416f46c9874e0f2a363c13b02860ff42a743dd8a8a0f72360c4a308b2176458046b98a0e298a2b1c077094a0d52192c0af064a0f9c5bb40298052158c503455d89721572357c1590a79181e1b48322810f08c43038a9b010e07d22bac53d0aea05642b2466b949e07b228ec8a50a3a) (ReplayFast.packedGroup 6 0xf4c069c38f02ee05b2016c02d001203ec0694105801200b41c680fb85a210e2069c009005a1444219840f0b960b0c266807f84d61d4c12f404390fa11bc440402d809a01042f4802c8083182c368402d809a0e34016800904d601fc34983d30da211bc36a81ff05d21a7c0d283c9019200cc01ac03b053500b602686a8801300d4004818b00590026004800b008200d4021802d806a00b2022c04508e2051a01ac0350966002a02dc1c5031100d601a805b08e2034c40c858315d9034e238868f03ee193a02dc04d0d7a01340058277006a065c36a86d9047604142904035806a002c004804180822cf201ac05b08e616dc069800b00120f4c08b803508020942069ca75009a271c0e0405b80b6002c200800904a1016e02d800b001200d203fc04d052900d63c083db05d20a9401a405b8016013413b80090a420f4c08b404388e619da005c043001611c402d807f14160b442ce8115069e0f4c4e3868e80ff016c005806388e611c4367405b80b61974021405b80b60f4c328804280b7002c23980f88087002c238804300b61e6428a87a10a41016e005804308e6016c112806280b7010c11a840b0086002c004805b0ce9018e3e086f10fa5010e02680630142018c03f800b08e21f24021406380c601fe0058471009a01fc34780a18a2a1e44290407f846a002c00480d30476271c02d86b50a322bcc050405b88be0f4c03f851907aa181402d855f01421ab40d3895081a7034c06bc68b07aa1a1a069c64101a60ad42e6868681a7172c11a405d8d6e271a005c00b071a0b442348196805f293c561400b809a19f4005802f14160172065c8eb08de23ba02ec519009a2284022849b047614541cf80cb08de24142de842b000a2bb427d83f901a6035c54b88e1031a0172065c04d073e1464450849b0476145447d88ff0c7210b457e800515da0fe406980d7152e2374186839908f211fc22e817b01f500be0058a0b001600bc0cb804d138e0f4c11d851515da2a5c22484fb0ca603441ca83c105820024363851905d2052c02d83cd0196293c206826f02490176186839914aa15b407d820300b9065e0268692805f0134368400b809a002c3e387d907aa00ba005c04d042a0f3c005412f8bca08ca005c04d138e2074383812f08961732004c00b09660022022c73508de1cba005c045001600b40c5c4710cf100b6026867c8017011400482e100160f4c28d802d08e2062c168878f069e04562348703105a20343ab883d022a208a0c5c47108e6013428c883511ce1cac3c182b115da2284068862f15261dc2016c00b07a60024170836d009a062c168834f06e611a43ad8707101e2104016882683170114004836d14160f12005c04500120b8400584710316282c16884690e0620b44068757107a18bc18681e11045062e23984710f59002e022804d00161eba08ac30d0c5d011602283d30ca20022022c0090cba0c941b68362805f01341f5400980120dfc28c802f022a0f3c23884730b1e011208ac37f00c7089411a402f801200bc021c04308e211cc4e3858f1069010e02687af138e11bc2c78838805f00241bf822505f900260268177001100b60318b24801300bc23882e1001219ec01687a10b62010c37683d50ddd010e02583d307aa1ec431783ef061a1ef2016c40b001300bc1708115047e191c1b684710d0e08ec28d847315da2a5c01680d30086065c45c85bd0ede2324447818b0c5e2ab41858008832f1a1c28d829f0b96103c16182ed0ab2065c4f28265051615a434b828d0d450a7e1e98473111a1db446188b707de18bc18688ae847f045411f89c70df908fe1b689c7102a0c443fc4115805e11c41b6811507a60f5411f86ff0e261c9c392823b07de094c38f83b3113d08fe1ea80d915da1a2a08ac02f022a08fc23889c70f4a1c0a11fc37d005f0134017817786f60e2c1c740098012160415e402f809a00bc208879c805f01340bb82e106da11dc25682f30a2a271c11d8789008616ec11d81f7047e224c3b988cf0c3a018c0c58aad15fa0cdc14f830d073a00ba256c36d0b960ad43d58609138d126e41c846f107d05de170804d06da05da23bc4770e621c7223bca97025f20c440e83d5025d11a64e383d30ea110463e38ad90fb10bce41882f310390ac64e383d3056105de23b81770e921ee43f084690f8d05de11d8a970822064422586e702ee1dca23bc8390eb60704383893f101d0ac61588b3688d324fc37b4411918a2bcc39743cf809a18221bec47306f90cf6174833c86fb271c1be438d809a182402687a6867b17942cc42e1867a12cc19e8a0b067a0b8419e836d071a0f1423884730fba239c395883510f62bb44f980d105160ebc0f343c5809a1464450836307a60e7c32f83c508de0bfc482883f11c22a5c186844b06690f1647587e110fa1cbc41c89f3000a0a2c1d7c52d0a790e3619e83af071a0c920a5c14b003e06745b343af867a0db41b1838d87a619421b1c04d0a421454401883106221c1a11ac36304690cf61c6859d0bf20bb417c833c871b01341c6823507230dec1c7ca2714c2168a11ac04d0a3208d417e438d86c60e2e1c682e9144e168c1ed857f079d0d8e17e8363070311cc35b437d9056205c3cb83430e010d8e02682fd0a3608541b1837d0fb20f543e3437d87a608ec54b844909f60e541c043638382)) (q (ReplayFast.packedGroup 6 0x151c02d83cd0d2617143108aee879b151c02d84730a3e144c28a85a30b8a129c3ff84270ead0a161e9857481af016c1e6851901d2035c35b805b0a42144c28a83f71069035e06b83cd00b614640748521050a0fde25c840c879b035c02d82d509e10bf626e805a81af1adc304852901ad0b0e29085130a2a20d4142c5130a2a15bc41f40e9808203a4094c4af0b4503a6020812908060bf40d285110082051409484f101ca037c15682450a2212e4074819c825304a40d242158972168a094c041025207761fb8104828b125c2d44129848a0b7c2c280ef01a201042a385110b46289c51d85c513d20a440a287190c7a01241ca83cd07a62d7c0d7404d81d61c12020c275009a010409487b481d306fc2314041834a091428885d3009a09140748215026a039406f82ad003e067430881cf0346199402081dc81d3013407280e9048a14441428423085a0b0c55f442d8abe15ba211c285048a0394288842d05870a2c1b985d302190a1607480d1058615bc43a8ae710d1085612285110512073c2e984e68253144412285d2809b0914211828b0506073c219804d034a091414582850202034432985db0d950136122842305160a1414181cf009a0694122828b0506073c288843708e601742b7404d886608540d280d1020204a402644338d5206943538433048a144421bc5d3083510ce161856e8847108c21682990aee11cc55f8aef0cb110b63688abf0cc10f362918521076e14541e644238d521a9c294868285970ec434a423f859608fa19fcac107760ae444b418785be061c0e9c33f0ac202540e981188823177408188e0881f06a4335400b887e002a1adc35b053102de1818307157a02dc0d7440d88762adc4e88464833b1034273418f89ce06740c7440d88760674308440b848a10ec0338361039208bc08c84ba87df1b7455f86aa87530ea432a432188360692182c2fb02b5047652383048157111431b407d849216fc1ce80ab00fa022c08e401b8ba2004400d801d169e124c220848906d60c841f7825b0462070c17281a103590fbe03e81d10aa2025427283ce87d72c5c483434f8a0e0d3a1e7c11d0e41075e3da844103ae0e2a1e6c1c1103d0f2645f88d306de22521e2c62d03dd0f062fd88d282b706cc0ad81b0876b0b8c1e843ad88da1b721d4c6cd02ca1aaa1cec245099a075c1c64399948e166c142438d8a0a0e2c266425d8a220f6412e828f0ba50236283808c839b0734180438b863228f21c3c38711ed0dee1bd88a8870f22fc44d88ed046e23c21c0caa90da5077e35b859703bd0c7e18f8a4a86fb22ac48189090bee234a1bdc8d1120e08dc48043398a0e285a091c1ed03ea12640914209837e0f32097c2eb06720824123812e86b3144406f80e504b2165428440af822602ba048c09100360ca207dc0fb04bd001e1ac800686e700040e78b7884bb133412e4371880a0d4a1b5c2ad09150d8e01d80c681df006c00880ee86bf28c4130434f8a0a0aca19cc505087a10fc12ec41b04b9083610684c6864b2a540cbc19704c10c461fe864a840f0fb41b3820702450c2e5358422842f085c29d40c193e6137c14580c085fb0f4c05a42f387fa04440a742cf80ea0b3c01e4083810607d2170c24b038a0b7e14481190ac1016e02d80630d21016e02d83d30012018c16f80d70a3e13bc2d180b5075a129c200868908f20c3434242df80c6016c004851f07a6144c328868e85871a8c1ea86a4857b19c41ea867485630ad459f42ab81ce03842ca42a78ef203ba152c5450e290a7e2a28500852b0f64147c7b705c61332140c4e309e909961b586c0847f1ae42e042358a8a0a02112c4a30bae176422c82dd0ef90856326835f0d4d080e1fe8a8e83ff10dc2b341e187460aaa0ecc55b091506ae1d383b4833f12643184197807628c20c5c19f045206aa0b9c4a500de05ca03fc3fb00fd05ee03a803b06a905b6252826104b6091c0bb8a3100ea07d40b681f282ef0d9c1f6816d8452076207dc50704b203ea067c507019e0dc20a8c2a7029b00ec16f4115822a096a07dc2ab01f504be20d8260822f0bac3db40fb848e106c16c84cc81430a44147809a80ff0ba41d3812e80c70024577405d95de035a02dc0090a45012e004851e805b216c23788588017067402d40098012018c08b4009805a11c4005868f0096002c11286850d22012c19c84a705d2017400580630012035c3dd852109de11e418687a51025018e005802d08e21a3c092804a80bb012c02e880b0011017607d804b805a002c239868c806b100c082400b806a002c016847108e60f6432886ce806b271c0058035070200b201ac117001600b4239805d0096002c4e3802d07a60ba4288847108e6053435381ff0d3606941e48503075203240248034809b0d44371404b805a018c005c0a1138e0f4c03f804d08be05440058001044a14642af8339094e012c1c386970d7606e44e783ef0d65012e1ea804a82a30134092c11504be103c219850d0c0a06743a9404d809a02861688468809b0134050807f80fe045e08b800880ff045c07d81150a1a0494219840f00fd049602680d2805b00b4092804d029717a4020402d805a202c092414782820f940a84125871a00b408bc403009a05dc12841158a0a091c124871b08a904161ed80b481a70f6c069402d832e00b40268105138e) (ReplayFast.packedGroup 6 0x1aac10b851104ea0a7c0158545011600bc12c82bf01ca034413680070046140c01e83d3079500f603e833f0dd5008e13a8545032a05440688509072a032419881a7033600f41e98307060617ac0118538807b0edc03e40318dba02342af402b853e031c015830b07fa11ec3b387bb0a5615140ab879f02260b9c15486c905de097c28284cd007a01a4056809b00aa13042a0402b805609d40458545005e0a7c1368007057e097c2838247049206842a78041006206bc10d85c907960a2c1e9829710fe218c43884eb10e501062a28179027500ae1368007028e001c13680c7057e022c162807b02c20a7c12f8505048e09240158031027a14ac02080ad158504f60d0854f035e04f429980ac80f70a6403d8368858b015c44342818dba0e0436b402b8a22141c282824902fa16fc299852d042628ec2a788a50a3a291409d86af0055022e14f82c501160e9c1ac408b853e0b1406f80e504b22d941ac8281019214ac0ca854f0662066c29e829301161abc58742c5882a097c282824908a614ac299830b0e850afe0fd829f818e09b4142c00704bb060c355421784da085c12e800703b503de1d3823307e203dc0ae84810a81097610b839f04ba151413a802f08cd09761368237800e030e36e80c30d55089615a8108842f001c1368b65028d031e083800704da031c25981da818f151c5b28107018d04e6118813880fb207c4688775168e2142029c231093e014c1ee8317044d010612f8505034a14ac296848b008201f20f5c4a30bf208944ec85030076198c1f9852d0c660fd20d0c1a10c02085a07ec0fd024507560ea86aa83b71b7435886d70d7e08dc36941d58cce1ac432a86fb0d9904e614f849f027207d2032c37b03aa0dd4254806483ab24641f541d18afa166c04a80970e7906b62a38a27072204c458a402f8a2200bc013824913d906564e981d50a75060e3668655003627ca0bec1570b120eba0bcc6af0ac9051e35086670d2a1aac5a386da81f7151c063c38f144e025c2d740c38036029655f8666811b006c55f405780ae21fa03dc29906a21d7c146875c80af220c431823710e10106008800f098212fc0e88323091d00be1d580278b1214f200dc6a1051a1a52003c05b05aa010400d825b048e1414130800700b612642888027005e056c0198049071a28c418c82c503d60dc2017c1ad0037001c06b801b004f1444020805b093216a4010c17300ee0fb41b38229038e00842738319057e027a010c409028e24e200dc5110082016c24c80070b5203e40ed824f005e09ac02b821b0352068c00d80ef00f602340108075004e0db4052879109ae1822052c621132e2674496895302f206540c189cc811b007c06480c3079501ee1e9828480370b3c00d4057808209ac003805b093214440fa85ad00ea26f40d7801b01922774063859f05ee0f42017c04d01f5006e12f84170a0a0c6415f85c2800f010402d84990a2200bc4ef825d0f6a191400384af0035001e020805b093200bc12d850504ba1ed403d826101ca144432282470a0e277c07c815b00ae0b8c1478393060a0d3c0d68365011a0f442a08a47145205f402d84750c4225e44c189af1352269c4d280a5000d06b6020805b035a26f42d6425d805e098412d824704ba0d7c178c03302b5097612d824704c2016c041c0eb04b900be020805b005e020c12281a505872a0409a85308107010402d8083053e12bc11884e4810700bc020805b0a22020c12c80e501be174c15684e70a12071c19881ab834616b2041c02f0082144402d84990c8a097c2828249010606a4114822f0356073624c82c303d6076424788a503990b0e2df852d14760d94197853c8107010412f85050a0e144402d84990c8a07d42d6806b00e2070c20b807b01360b8c04683d1075e055a03dc31d097e1222017c04100b61264017822b00f612bc2a28231010613a2115c19f006e14c203dc0f9045601ec0efc1df050b03e4161407b81f200bc020805b0a8e168c51384c10526022c357807b0302086c1ed841d06da188426b82770a3d08ae017804d00b5023e24c83c5091e122c008879a805f023c020825f0a0e03e402d802f045208bc0a481df09e105262a38a2707b628ec115408f8292097c2838764805f010402d849903ea00bc2d6407986aa00dc2b580790696023c23e4041808203e65b2805a81570b8c055404181ae010205bc56b0695010602080b713bd0106020854705e2100c142870d01f10bc602084b300b6010410a82c307a6151c2a4804100b60854178822d0c3e147a178c04100b6085416183d305e203a402280e3008611cc2378411093503a6577851f09de144c426844d05722032020c0e900b612e421d8519008211944e885f2879b20e4238883485eb144c28a87c885e31684364852d05e21592021c04308e611c443d40e98c42147c57785130d1d038e016869a816f016c13a80b70966146405b80e905ea016c02083cd07a6016c288839f009a2a1454585330a5a28ec5228413042501361cf851104b2038c02643cd87a61d342f640e9816e07ec02d851901d2010417a80b707ee0f32016c47300590fde1fc83d90b410f3602d816705850bd650580b681d312cc05bc0b701af09d402d40b780b6146407480d70a8e0f3407c83d30b46289c2ba856502b2100c3bb841d05ea0bb413580b6879b))) (q (q (ReplayFast.packedGroup 6 0x2b8c1078a988047144400c8021048a00fc0118289046616645aa852d0a71008e1d380230031001e28880190042091401f8007004e0e64015840b0016106c0178503142d00be22f82df001606d4068803f06c61424024839505d20c0c2bd83d3094e1b4c1db837511a100ae01082450a22006416a807a804f06940104023948e285a010c09d0032008401183a70056009c017807f01de0454174833d029a0f444ee830101b604b2017c019025e04742f3402b80321ed417587ba8047008400c8007004e0344017825b0a0e14141238b1b005600cc01b87b50046045c175817707a6118c04884a705660ad417d81b304360eec46983c909a900de013802f0042096c019802b0032141458d82470a0e1444077835f032e012401b818b05d2118c09180db0602130c117816d072500ce00c8a270b360ce2013c2610043006400385110042009c12c803f04ba037c072818e804f00bc12f82490a0e006417480db16ce068c0d380b90a56009c1e8402f800e006458d80c2805717a400c40218032144458d85a3144e12cc2a384a709720a2c0158259006a09ac2c6802108be12f40a8840f0535008600386dd005e199c55f8020805f049400c402b944e151c2d7815f00320ce412f4023803212e4172825a80431d8c43f88470c76221200cc09d0032008c01085450e4629041f081f88043006412280230a220084204824d0056121403b83ed06ce0694298857906ca071415781d100be1692015c0230042102400c802b020a0002015c2450a22125c0a285d30be2069424280df09ce0dcc0e7853706d500860158019048a008c2888021094a05cc0d2802f141609ac07782a7088a01d401d850903ea07cc1d3822902f614b429e85390522026c5b0834c805f13740e482de8043001c0158019005e00cc01086aa8067091428881a504d603bc020805480630e9c2844021805e001c2888023003205140d28021048a137416f849716c6031408d8663140a14f401d85410a5a2d841a94021851602941ad4019804600cc2048511054a0084018817702e601dc1f68367040e03ec00c801d04520e9c2b183cf012e081426381e30a820bb417c87768063008400381468043008c01982a5009a001c28881450042075c5b2828100a6034407280df04b20ab428483950d56015c01883b680af214440f85930ee9014e12f849708121444283850504920e741098073063616fa026c023047e00ce2888033004612942d48284808f086c04c4041874e09ca01ec40503cd00ce00386ab000e008c11b81830b46289c25b829302b21082017ca0b004500ae2c78023805e00ac011826104b6039428382470f6a0a3c1718305069e1eec048402f84ea008c293802b00461064003803c8057008c4ef80230a22096c1308505048e00ac1fb80ef0092056a015c02b0066008c0208325005e0982020c26104b603ac14a40338056008c12d8505011e26f41308033048e14440778049036100ce1238082805f1444153858505e100ae011809d0056001c13080d103a900ae5138547004616bc0af83db0bc6096a011c511004600bc12281a5073200ac242803309ce032402f4033849a0714144813503da07cc0d183650a560cc4313402b805e008c12281a5073200ac2888033074e07ac1e88509015e06fc13584448067008c05e802f048a06941cc802b04da001c28882e105be18f40da8041008e03bc194804d054e054422286d3006614240d7821b00ca0f1c1808a4d00d2014c02b406991562424485837d11ca0c3422d406585762b341834053870e0194236872d0e6d013625185f913b2140c3e14047804600bc0d2824505c20e64288839f06420f641044041804602f401580d2805f00ac017829f08f6044c3dd402f800e09b401580230a220a7c1328041008e141c282824704b2014c04881fb005e06a436986dd009a01a40f68071082e0a3c17d85c280d308e40da8227042209e404a852d0f89013642e884910be21442368088805f008c015829f0a2201040238259049205f402982470a0e00bc1e882e705c608341b284170a8205641df4047853e09b4003802304ca097c531813903b501065a681ac805f02e40d7852b034100ae011802b048a0694161822a8057008c288802b074e00bc12c85d30a12011c07b852d0aca14e429e848102ba0fd2017c02b00461264288825f049200bc1fe864502fa1d9c18f8365008100be0038b6504da00ac13a83f7019e060c162402b8046144401782590ba6011c05e802a808f096407280df09ce0ab40e381ab031100ae003826d005e013412c85110dba09742c285d30a8e168c01581a102f2129c02483db035e107410d8ad4805f008c24c826d000e144412f85050492014c017864502fa01040d481cc8083097c283818100e20ed420b402f8a0a141c04789bd038603f4117802f0a0e0522017cb65011e26f40e180fd0436060c443887f1106218c43c836f08da135a011c5110046091401783a714d6010425a8a470d920f4405781131496069417785330b0a2764055402f80460914288802f008201ec126800100d2011c2d1407b830e1fac02a4069835a000202ac58503a5010613a800704da00bc026803d96ca076a017c1a5004500ae28185a3144e120c0668a1e8047144414f802b04b2039406f8023074e11ec3dd8509055a044a011c26d000e) (ReplayFast.packedGroup 6 0x7ba04cc4350b65024e06c816f056a17ba031c06315661f6a031c06301261f54289851f01261f5423882750fb1024e16a806380c61e5202ac39f00a9019e0c8822103d2095c0938350805b019c016867680cf03e4187404b886a0e22016c02d0cfe150c4f7802d07be19fa016c05b005a09d433e402d8a320134337867f068e19fc239802d0ce21c2433a8215009500b604986730cfe11cc033802d0481024e259867506de19fc239839f0136024c04c852b0a5a1574184859102fe019a04dc4a7097204dc33d40998cfe11cc33680930a760a2c4f989c10c7e195c24c8200809719fc0258679012612c433e84a7001213441b6809704a1024e2d180090a4617a415e404b809619fa011c0230db5024635881990ca901b62a2849d07f601b418d85350a220052036c49d07f614d41fd84ff07e1019e291867e80bf102403b809106cd013e314805e805700ac2a180510057001c3df80930ed601b404c804f1172019c01588b6813301b423a88bf102a001c3df80931096219c577828d1412009c14c8297116e028c4df8473031a06f2036c8bf001201b2049cab3000e1efc45f805b102a186c5b288b680cf019c45e809308de178445f4093889e06443b585970d8a127c11888bf117612441f1406790ce2054236844f032606340c889190852183c309823b0a2e2d2c57682a1017e154c2c5806710960a3450d82970532099c11181210175019e10e876b04e206ec04988bb0086019c282821b0dc20d82038c3fd00e1025e20084030009025604a86190da5025623783ac812315cc0a04071822209a202bc49903ea16b40388056811f023c09f8aab018a1282047c39b0946023c2868644811f0f9404781ff0656043c250408f859a027a023c165053a011c48d407380e605ba046c1b505161cea035c52d0a5601ac05380f2811711ac5728aaa80bf017c3f1402f85b6125441d402b894610d41ae81c9092a00bc10c802a8097144c025408985a20a8a041c39f05920b74372407f8cce06e43504075828601d40a0407d8c2e199a03dc62b0db900ee168803b08ad01d60aa80b280e70ad424a406f8612123a034c3e703c101561ec805501ce0b4c1e1405f8fde11b43f4405d830a0f1202cc405016e0dc202bc1c700b100e6038803880ab1da4054404d80ae0134029c03500410136003804d08e6014c02d800700aa0136010804d00b6148c1e9805d14022cdc0738367038e1c5a026ca0b009901661fe810f0681015616a844700a9014e5058608809b148c28c855f07720af2024c5250d3100ce02c810c805b0f4c37c4021800e008402d805f05aa1832010caef00a60ee402d8005005a01a401080330099008624b81c90a6201d403780490e6615a408c80a100420c54246404d877201343a7406980b61b7c02785a70e0500b603d805f00a600b4039800500b6125c026895f01b219a440981030a3e2844034884c80f70bf40024073800a257c120856f01a20ecc15a83d3083e1bf2016c005005a1c1c579804d1039014e02f805b000a1e343ce80730f1601ec39f804f00a501ee3748351084e059425385a30f2901ce374849709ba1e4c28f810309e61e8c13c8069836a10c2032c2390085004e0e4804904aa296414384d90025017e002805780ae016a02cc1cf0ad1015e2578378809b101402b402d847a082a002c0f9000a00b402d851904ea0b54450402d800a00b2022c24b00990016003805b00be01a402c800501f20114006849904ea01940398aef07620b540714073905620e403980c080cb1c041d8870a808b016400280f9008a01ec3aa8aef04ea1e1423882d50f050116022800501f205944158aef04ea23ac238806480f709d41a886d080e70b541e64045800a03e43808aef01f209d416a804480d312cc02f406585aa239a02fc00501f216dc33b8aed0d19016607c80050d4d015e29182410e82257a021ca590e8e019a016caef0d09001602c80d7000e016c07c805f08e611bc032804300ae01a4039861b00f601f4006851513e6001414683f902ce00b203ec2d50f0d01ee23986e7093200341d8870e80e7016c07c847300ca01a428a85190c3601cc0fb816507821dcc0278adb109d01ce544871c80d3145423980f901961ca40fb88bd0c3601a43bf4057800e11cc07c806500b6126c41887070686070402b875b001a1fd411e825301a20f64549816680af015c3d44043800e11cc07c806500b6010c40188770e2214541a1886f0c361d84034c00d000a0fe40b3406580b60b5417f405f95de016c2cb82d50d1d016602c805f042a016a02fc00701f2146402f8473093618a4022827703ee0f041ff8005847600141ca8555152d017e25980e880b304a402d40578bd2182202ac473138e126a029c7a30a3d01362218610809311041c54041823e16d2008c3f901da2a4a006c1c9033e00ac115800d00220a8c01f850500b22a0201fc35704fa0c8a01dc50305560f0a01cc407001a039c2df40378996257a019c0d912bd009e0138aee805f07240ec402b833e00e4298402796ca0022011c6c3061a1ac2010c4c1097e026a005c00b0a4500660c2821080170bd428f4007813a008412280190a2200fc0118007004e002c27381a4804f144400c8021048a00fc01180070f6a09340d28485033a0adc273800102c6072c513816b0a8e1914098827f0e72)) (q (ReplayFast.packedGroup 6 0x2a34068809c8023002c36d8667000e00b42158191001e098c32a86f504ae114435f80d10561003e3338007005a0354020400d80161b6c003802d001a1b4c008800f0cce01f411080670b561954131802680230034369800b0db60004003802d003a008c042400f801e03440038011007a1922008c00700ae00b2007c007036e00b2006c007001a003c04786550022128c28680470b521b32008c08f01a22a34324400f801a002c36d800100462c1c026400d801a163c358400d8cce002c36d84c900021b0c196830d160e0d4436b8161167a172c2958533056a0cd41b6842500f5002e0078013004e005c0088b650dae1ac400386dd0da6012455489190bee01f415a86bf07b20034203800b07790046008843b000e00b4000800f002e1b740098027088e036c45283570cce01f41f7808d1375005e0098027000e00b400b84610cce037401c86d2802f1b5c00980270d8a003c5b28667000e00b435886d300fa175412b82b50572034408486be8027001c0168b65141201f424c82ca801f003c02080130036000436186550206001c506802c8027003c009801b0082001c016808b07de199a009c615001e0104003802d0026177c01240138036001c0168041047a00043618add0ca9003e003800f0812004c36e8615002e072403e874b006e248200bc00f00261b741a284fd0b71004e007849700021b0c00986bf002e00641b3866680332afc145828705060404282806f14a1005e000800f000e06d40e486670442079455f807d0516125401782c70065004e00987b30da5004e0098007088e01f4015802c80270ddc007c007005a195400786bf00261b7400b86d300ce199c00c8042802f003c04c86be8027003c35f84050a1e001c01680130cce012c12186d28027004c5a1828b003d003e32a8007005a003c36986f50cce0194579400f800e00b406c80728003003c26e800f07f6005c02e86bf00a2009c003802d0002195457984f902a5005e0288027001e01b436e81dd14d6000c01f8666801f0144013800f0da61434003802d002e0084018823904a6034404182a280430bcc32a83f90d620774366814f0202000c0958666802f001c0ee8051004e005c02f82f30041005e003802d03ba005c0288027001e1b4c283823904a61a54068864901422ca4188810b00d605d202fc00f0da614340184051801e1b4c003802d00a211ac0444051800e00b450a800700a2192202ec3d30d92291c119405187fa09c400786d3000e00b400b86db00a2199c251801b01350146003854b0059005e007801196ca1b4a007c1dd000e00b422380510d62007400886bf057205bc068864907fa0174007801700f901761fe8007005a077400e811100e200dc03e84c5132900460088447000e00b40018a6b00fa027a008c3d9000e0042028c007005a0fec02883a1043e000c333405180a2137436d4051888e001c016847500a20004020800f013a01f4068805e80030774003802d0002015e1c1869480a3001c0ee8021806e0082026c45f0dad00fe1d4835080730644015ca970d29009603e8a08804303c40b883a90145007e35583a90531007636686b10da61b6c127801f0d7e09ec15c8975003a19540b7807d0dba01ec06885910676008c03083fd0ece01d40a182030162025200fc6d30db6093c215800300fa095c22880d104490076369824f12ea01f424f823103ea07bc03081b506760c4c1ba40198a0e08e412980d103c20b64399400b8a060e941d083a3003a00fc01c801e8013013402d82d50012000c13a800b0056006415c880903e2226200cc59711de11cc120400b80b6006400482750006111c16a80250042002c2cb847300f20ec44404021800e016c13a80510042015c223870902d211bc23980e314d6238202bc05b04ea111c28c8069001501463d182ff0a3d009628c844700b60b54026800904ea2284001800a802f1d9c18f836500ad002602d82d5002e0024026852e802f016c16a80250012001c01085970e8a005c3b7870908e609d43c34017802e1d5a012c0090b2e1dea00cc00900b60b5424c84930b2e1e1c29487568013111c28c8019004a06441dc800904ea270c1ea805105aa01a2028c0250772002413a844708e6052a012c00700590066003806301ae0ee42cb800908e60b54477400f94121a82001c5e9004a08d4505802500060b4424f82d305820e7c28780510a5a003c13a80190789003e24f873304ea003c2844051893e143c519402587b2282c1cf805100ba008402d813300aa038400e876701fe009202ec0511566000c16882b50dae012458540519566000c16886d3045a012428f4003948614b402885e91416000c02e83d7000a16741188171006e0ea4024898280bb290c2998003141604241ec81f5149e029200ec01d0932110c0e380a6801f1114007805c814f122c303848e814b0d2418340a38c92256a050c0010c922bb204fca09008102760168a15008102560f68a19035d01e624d8473079901a61e085fd0c05012604a86d50d9e11cc36b40419566009a01bc00704dd009e3508007005a009c34d80690082148c1e980790092101c01b4079880602d2020c0690c860014016852312be0f4c0688b37008101a623784730d3a2c6c34f40278d42009c340405980da10140348a8d05ae005403c85f500b1026e14b821b09c2) (q (ReplayFast.packedGroup 4 0x35c00684070a32079c2f480d10016121c027400d8006016c1cf8055001a0112004c0530011003600689fe800b00145058002801b142c28780010007016c16a80f90006035c0ef400b8a3e17a411640038006025c1bf8250800700d400240018d56001c016800b001e0044009800100ae0072000c00f0026003436e800b0002153400186b1070a01dc0f18a41064d000e00586db00221b4c00686dd001e127c00086c3061a15b425380030d7e0ae42e7401380221b4c0078007005a195400986b104f6000c35f4013801a1b74009854d00021b0c25583d3002a2b0421786be802b001c0688aeb0c91004e0078003000e00b400580110caa007c1d4829d03fa007419686cd001a1afc32480f50052246a008c0010d86003436e800f093e002c36d8007005a004401d86bf072e2c6c36b8b310d290046007800d010e1b72007c00d0dba002c36d8001000e199c00886b10046003c00986550122161c19b82b506da005c08380150d9a0ea40b88333123602042e38648802f199c00386d300fa15b437986348027003c0058262801f002c000801100461b6c00686dd00fe003c5b586d301ba1b5a008c00b0db6199c00686dd000e00b424e80110da6143400983e9008208f400d8ad28027001c016800b001a1b7400886d3093a195404986bf00b2) (ReplayFast.packedGroup 0 0x5598001000a002400380f90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18136 : (runProg 6 (evenMask 217) (s18136,get4 s18136 0) p18136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h69 h76 h82 h84 h91 h94 h96 h100 h107 h111 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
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
  have good : Claims4 f s18136 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5439 u91 91) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1143 7),(R u126 Z2388 126),(R Z4462 u96 96)⟩,⟨⟨(R Z298 u69 69),(R Z5644 u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1490,Z2757,(R (R (R Z4799 u12 12) u76 76) u91 91)⟩,⟨⟨Z599,Z5858,Z599,Z599⟩,(R (R u100 Z1867 100) u116 116),(R u121 Z2953 121),(R Z4960 u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z7450 u28 28) u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u100 Z2068 100),Z3495,Z5296⟩⟩,⟨⟨⟨Z35,(R Z5481 u91 91),Z35,Z35⟩,Z1197,(R Z2504 u111 111),Z4582⟩,⟨⟨(R u7 Z341 7),Z5740,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1668 1),(R u126 Z2815 126),(R (R Z4824 u12 12) u76 76)⟩,⟨⟨Z653,(R (R Z6362 u28 28) u82 82),Z653,Z653⟩,Z1914,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5032⟩,⟨⟨(R Z969 u91 91),Z7639,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u121 Z2115 121),Z3691,Z5334⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5503 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1248 57),(R u121 Z2550 121),(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z398 1),Z5774,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u100 Z1740 100),(R u127 Z2866 127),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R Z703 u94 94),(R Z6953 u82 82),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1954,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),Z5198⟩,⟨Z1051,Z2186,(R (R Z4042 u12 12) u76 76),Z5376⟩⟩,⟨⟨⟨Z247,Z5584,Z247,Z247⟩,(R (R Z1340 u82 82) u94 94),Z2658,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z473,Z5829,Z473,Z473⟩,(R (R Z1787 u36 36) u43 43),Z2924,Z4926⟩,⟨⟨Z758,Z7078,Z758,Z758⟩,(R u7 Z1997 7),Z3357,(R Z5244 u96 96)⟩,⟨Z1082,(R u100 Z2285 100),Z4299,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5457 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1161 71),(R u126 Z2394 126),Z4526⟩,⟨⟨(R u71 Z319 71),Z5709,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1498 u94 94) u125 125),(R Z2766 u125 125),(R (R (R Z4805 u12 12) u76 76) u91 91)⟩,⟨⟨Z628,Z5866,Z628,Z628⟩,Z1871,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4972⟩,⟨⟨(R Z859 u82 82),(R Z7506 u82 82),(R Z859 u82 82),(R Z859 u82 82)⟩,Z2072,Z3519,Z5308⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5486 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1209 84),(R u57 Z2509 57),Z4650⟩,⟨⟨(R u71 Z361 71),Z5748,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1698 65),Z2826,(R (R (R Z4835 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6783 u28 28),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R Z1922 u69 69),(R u126 Z3200 126),Z5039⟩,⟨⟨(R u84 Z1013 84),(R (R Z7752 u28 28) u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 (R u107 Z2123 107) 121),Z3823,(R Z5346 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5540,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1271 121),Z2564,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),Z5779,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1746,Z2878,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z6978,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1965,(R u126 Z3301 126),Z5205⟩,⟨Z1058,(R (R (R u107 Z2236 107) u111 111) u123 123),Z4098,Z5380⟩⟩,⟨⟨⟨Z284,(R Z5611 u96 96),Z284,Z284⟩,(R (R Z1365 u28 28) u155 155),(R (R Z2664 u116 116) u123 123),(R (R (R Z4784 u12 12) u76 76) u91 91)⟩,⟨⟨Z485,Z5839,Z485,Z485⟩,(R u107 (R u100 Z1799 100) 107),Z2928,(R Z4937 u91 91)⟩,⟨⟨Z788,(R Z7131 u28 28),Z788,Z788⟩,(R u71 Z2019 71),Z3384,Z5269⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4329 u91 91),Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5462 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1169 71),Z2461,Z4562⟩,⟨⟨(R u71 Z328 71),Z5713,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u127 Z1595 127),(R Z2771 u125 125),(R (R (R Z4809 u12 12) u76 76) u91 91)⟩,⟨⟨Z635,(R Z6090 u111 111),Z635,Z635⟩,Z1893,(R u126 (R u121 Z2998 121) 126),(R Z4988 u96 96)⟩,⟨⟨Z882,(R Z7518 u82 82),Z882,Z882⟩,Z2076,Z3613,(R Z5317 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5491 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1221 84),(R u57 Z2525 57),Z4662⟩,⟨⟨(R u71 Z365 71),Z5763,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1704 65),(R u127 Z2856 127),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z679,Z6897,Z679,Z679⟩,Z1931,(R u126 Z3205 126),Z5045⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z7763 u28 28) u111 111),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,Z2140,Z3951,Z5363⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5549,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z440,Z5784,Z440,Z440⟩,(R u100 Z1752 100),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z6996 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1974,Z3319,(R Z5214 u91 91)⟩,⟨(R Z1070 u69 69),(R (R (R u107 Z2241 107) u111 111) u123 123),Z4213,Z5395⟩⟩,⟨⟨⟨Z290,(R Z5615 u96 96),Z290,Z290⟩,Z1447,Z2671,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z5845,(R Z489 u76 76),(R Z489 u76 76)⟩,(R u100 Z1848 100),(R u57 Z2940 57),Z4946⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z7252 u28 28),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,(R Z2053 u36 36),Z3413,Z5273⟩,⟨(R Z1126 u94 94),(R (R Z2342 u111 111) u125 125),(R Z4342 u91 91),(R Z5421 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5468 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1175 71),Z2498,Z4574⟩,⟨⟨(R u71 Z332 71),Z5733,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 Z2807 126),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R Z646 u69 69),Z6134,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1903,Z3071,Z5016⟩,⟨⟨(R Z940 u20 20),Z7612,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2100 57),Z3645,(R Z5322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5496 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,(R u121 Z2542 121),Z4683⟩,⟨⟨Z386,Z5769,Z386,Z386⟩,Z1729,(R u127 Z2862 127),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z696,Z6928,Z696,Z696⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127),Z5051⟩,⟨⟨Z1032,(R (R Z7849 u111 111) u116 116),Z1032,Z1032⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z4010 u12 12) u76 76),Z5370⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5574,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1317,(R (R Z2612 u82 82) u116 116),(R (R (R Z4769 u12 12) u76 76) u91 91)⟩,⟨⟨Z459,Z5821,Z459,Z459⟩,Z1756,Z2908,(R (R Z4898 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z7069,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1984 7),Z3326,(R Z5218 u91 91)⟩,⟨(R Z1075 u69 69),(R u107 (R u100 Z2270 100) 107),Z4287,Z5400⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5636 u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z493,Z5853,Z493,Z493⟩,(R u100 Z1855 100),(R u57 Z2947 57),(R Z4952 u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R Z7360 u28 28) u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2059,Z3445,Z5290⟩,⟨(R u7 Z1132 7),(R u126 Z2380 126),Z4383,(R (R Z5433 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5440 u91 91) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1145 7),(R u126 Z2390 126),Z4513⟩,⟨⟨(R u7 Z302 7),(R Z5645 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,(R (R Z1495 u94 94) u125 125),Z2758,(R (R (R (R Z4800 u12 12) u76 76) u91 91) u96 96)⟩,⟨⟨Z609,Z5860,Z609,Z609⟩,(R (R u100 Z1868 100) u116 116),(R u121 Z2961 121),(R Z4961 u91 91)⟩,⟨⟨(R u65 Z853 65),(R (R Z7451 u28 28) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u100 Z2069 100),Z3500,Z5298⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5483 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,(R Z2505 u111 111),Z4583⟩,⟨⟨(R u7 Z342 7),Z5741,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1692 65),(R u126 Z2816 126),(R (R (R Z4828 u12 12) u76 76) u96 96)⟩,⟨⟨Z654,(R Z6454 u28 28),Z654,Z654⟩,(R Z1919 u69 69),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5036⟩,⟨⟨(R u84 Z1001 84),(R Z7641 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u121 Z2117 121),Z3703,Z5336⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5504 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1250 57),(R u121 Z2551 121),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),Z5775,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u100 Z1741 100),(R u127 Z2868 127),(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z6955 u82 82),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1957,(R u127 (R u126 Z3291 126) 127),Z5201⟩,⟨Z1053,Z2187,Z4059,Z5377⟩⟩,⟨⟨⟨Z267,(R Z5606 u96 96),Z267,Z267⟩,(R (R Z1362 u28 28) u155 155),(R (R Z2660 u116 116) u123 123),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨Z476,Z5833,Z476,Z476⟩,(R u107 (R u100 Z1793 100) 107),(R Z2925 u116 116),Z4931⟩,⟨⟨Z768,(R Z7079 u111 111),Z768,Z768⟩,(R u71 Z2007 71),Z3373,(R Z5245 u96 96)⟩,⟨Z1088,Z2310,Z4306,Z5406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5458 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1163 71),Z2405,Z4546⟩,⟨⟨(R u71 Z320 71),Z5710,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1553,(R Z2767 u125 125),(R (R (R Z4806 u12 12) u76 76) u91 91)⟩,⟨⟨Z629,Z5869,Z629,Z629⟩,Z1877,(R u126 (R u121 Z2992 121) 126),Z4973⟩,⟨⟨Z869,(R Z7508 u82 82),Z869,Z869⟩,(R u100 Z2073 100),Z3521,(R Z5313 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5488 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1212,(R u57 Z2512 57),Z4654⟩,⟨⟨(R u71 Z362 71),Z5750,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1700 65),Z2832,(R (R (R Z4836 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z6845 u28 28) u111 111),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R Z1923 u69 69),(R u126 Z3201 126),Z5042⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),(R Z7754 u28 28),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3854,(R Z5347 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5544,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1279 121),Z2576,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),Z5780,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u100 Z1749 100),Z2884,(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z6980 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1971,(R u126 Z3302 126),Z5206⟩,⟨Z1060,(R (R (R u107 Z2238 107) u111 111) u123 123),Z4099,Z5390⟩⟩,⟨⟨⟨Z287,(R Z5612 u96 96),Z287,Z287⟩,(R (R Z1366 u28 28) u155 155),(R Z2665 u123 123),(R (R Z4785 u12 12) u76 76)⟩,⟨⟨Z486,Z5840,Z486,Z486⟩,(R u107 Z1805 107),(R Z2929 u116 116),Z4941⟩,⟨⟨Z799,(R Z7132 u28 28),Z799,Z799⟩,(R u71 Z2022 71),Z3385,Z5270⟩,⟨Z1105,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4330 u91 91),Z5412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5465 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1171 71),Z2463,Z4563⟩,⟨⟨(R u71 Z329 71),Z5714,(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1600 u91 91) u96 96),(R u126 Z2800 126),(R (R (R Z4810 u12 12) u76 76) u91 91)⟩,⟨⟨Z638,Z6110,Z638,Z638⟩,Z1899,(R u57 Z3020 57),Z5005⟩,⟨⟨Z884,(R (R Z7520 u82 82) u116 116),Z884,Z884⟩,Z2080,Z3632,(R Z5319 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5492 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1224,(R u121 Z2535 121),Z4665⟩,⟨⟨(R u71 Z368 71),Z5764,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1706,Z2858,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨Z680,(R Z6922 u28 28),Z680,Z680⟩,Z1937,(R u126 Z3207 126),Z5047⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z7813 u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,Z2151,Z3959,Z5366⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5562,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2608 u82 82) u116 116),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z446,Z5786,Z446,Z446⟩,(R u100 Z1753 100),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z7032 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1975,Z3321,(R Z5215 u91 91)⟩,⟨(R Z1072 u69 69),Z2242,Z4215,Z5397⟩⟩,⟨⟨⟨Z291,(R Z5630 u96 96),Z291,Z291⟩,Z1461,Z2677,(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),Z5847,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u100 Z1849 100),(R u57 Z2941 57),Z4947⟩,⟨⟨(R Z808 u96 96),(R Z7297 u28 28),(R Z808 u96 96),(R Z808 u96 96)⟩,Z2054,Z3417,Z5274⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z2344 u111 111) u125 125),(R Z4350 u91 91),(R Z5425 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5469 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R Z2501 u111 111),Z4575⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5736,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u126 Z2809 126),(R (R Z4820 u12 12) u76 76)⟩,⟨⟨(R Z647 u69 69),Z6150,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1905,Z3079,Z5017⟩,⟨⟨(R u84 Z944 84),Z7622,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u57 Z2102 57),Z3651,(R Z5323 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5497 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1239 57),(R u121 Z2544 121),Z4701⟩,⟨⟨(R u1 Z389 1),Z5770,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1735 u36 36),Z2863,(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R Z699 u94 94),(R Z6936 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u127 (R (R Z3259 u123 123) u125 125) 127),Z5052⟩,⟨Z1044,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z4023 u12 12) u76 76),Z5371⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5578,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1336 u82 82) u94 94),Z2619,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z460,Z5823,Z460,Z460⟩,Z1757,Z2912,(R (R Z4899 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z7072 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1986 7),Z3327,(R Z5219 u91 91)⟩,⟨Z1076,(R u107 (R u100 Z2273 100) 107),Z4290,Z5401⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5638 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1484,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5854,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R u100 Z1859 100),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4955 u91 91)⟩,⟨⟨(R u1 Z817 1),(R Z7393 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z2061 100),Z3446,Z5293⟩,⟨(R u7 Z1135 7),(R u126 Z2382 126),(R Z4442 u96 96),(R (R Z5436 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5441 u91 91) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1146 7),(R u126 Z2391 126),Z4514⟩,⟨⟨(R u7 Z310 7),(R Z5648 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1496 u94 94) u125 125),Z2761,(R (R (R Z4802 u12 12) u76 76) u91 91)⟩,⟨⟨Z620,Z5863,Z620,Z620⟩,(R (R u100 Z1869 100) u116 116),(R u121 Z2962 121),(R Z4962 u91 91)⟩,⟨⟨(R u65 Z854 65),Z7462,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2070,Z3503,Z5300⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5484 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1203 u20 20),Z2506,Z4622⟩,⟨⟨(R u7 Z343 7),Z5744,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1694 65),(R u126 Z2818 126),(R (R (R Z4831 u12 12) u76 76) u96 96)⟩,⟨⟨Z657,Z6733,Z657,Z657⟩,(R Z1920 u69 69),(R (R Z3118 u116 116) u123 123),Z5037⟩,⟨⟨(R u84 Z1002 84),(R (R Z7650 u28 28) u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2119 121),Z3750,(R Z5342 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5506 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1268 121),Z2556,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),Z5776,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1743,(R u127 Z2869 127),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨Z705,(R (R Z6957 u82 82) u116 116),Z705,Z705⟩,Z1959,(R u127 (R u126 Z3292 126) 127),Z5203⟩,⟨Z1054,Z2188,Z4067,Z5378⟩⟩,⟨⟨⟨Z268,(R Z5609 u96 96),Z268,Z268⟩,(R (R Z1363 u28 28) u155 155),(R (R Z2661 u116 116) u123 123),(R (R Z4781 u12 12) u76 76)⟩,⟨⟨Z483,Z5835,Z483,Z483⟩,(R u100 Z1794 100),(R Z2926 u116 116),Z4933⟩,⟨⟨Z774,(R Z7084 u82 82),Z774,Z774⟩,(R u71 Z2013 71),Z3375,Z5258⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4325 u91 91),Z5408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5459 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1165 71),(R (R Z2426 u43 43) u63 63),Z4558⟩,⟨⟨(R u71 Z321 71),Z5711,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1554,(R Z2769 u125 125),(R (R (R Z4807 u12 12) u76 76) u91 91)⟩,⟨⟨Z631,Z6042,Z631,Z631⟩,Z1879,(R u126 (R u121 Z2996 121) 126),Z4975⟩,⟨⟨Z873,(R (R Z7510 u82 82) u116 116),Z873,Z873⟩,(R u100 Z2074 100),Z3545,(R (R Z5314 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5489 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1215 84),(R u57 Z2518 57),Z4658⟩,⟨⟨(R u71 Z363 71),Z5761,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1701 65),Z2852,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z6879 u116 116),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1924,(R u126 Z3202 126),Z5043⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R Z7760 u28 28) u111 111),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,(R u121 Z2126 121),Z3866,(R Z5349 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5547,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1280 121),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u65 Z427 65),Z5781,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u100 Z1750 100),Z2885,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z6988,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1972,(R u126 Z3304 126),(R Z5211 u91 91)⟩,⟨Z1064,(R (R u107 Z2239 107) u123 123),Z4106,Z5391⟩⟩,⟨⟨⟨Z288,(R Z5613 u96 96),Z288,Z288⟩,(R u84 Z1435 84),Z2667,(R (R (R Z4786 u12 12) u76 76) u96 96)⟩,⟨⟨(R Z487 u76 76),Z5841,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u100 Z1845 100),(R Z2930 u116 116),Z4942⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z7133 u28 28),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z2030,Z3388,Z5271⟩,⟨(R (R Z1123 u82 82) u94 94),Z2326,(R Z4331 u91 91),Z5413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5466 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1172 71),Z2472,Z4566⟩,⟨⟨(R u71 Z330 71),Z5715,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1614,(R u126 Z2803 126),(R (R (R Z4811 u12 12) u76 76) u91 91)⟩,⟨⟨Z641,Z6118,Z641,Z641⟩,Z1900,(R u57 Z3022 57),Z5008⟩,⟨⟨(R Z885 u20 20),(R (R Z7523 u28 28) u82 82),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2083,Z3641,(R Z5320 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5494 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1227 84),(R u121 Z2538 121),Z4666⟩,⟨⟨(R u71 Z369 71),Z5766,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1712,(R u127 Z2859 127),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z683,Z6925,Z683,Z683⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u126 (R (R Z3210 u94 94) u125 125) 126),Z5048⟩,⟨⟨Z1023,Z7822,Z1023,Z1023⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z3974 u12 12) u76 76),Z5367⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5568,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2610 u82 82) u116 116),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z450,Z5818,Z450,Z450⟩,(R u100 Z1754 100),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),Z7038,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1976,Z3322,(R Z5216 u91 91)⟩,⟨(R Z1073 u69 69),Z2254,(R Z4263 u96 96),Z5398⟩⟩,⟨⟨⟨Z292,(R Z5632 u96 96),Z292,Z292⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2719,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z491,Z5848,Z491,Z491⟩,(R u100 Z1851 100),(R u57 Z2945 57),Z4948⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z7303,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u100 Z2057 100),Z3425,Z5275⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z2347 u111 111) u125 125),(R Z4358 u91 91),(R Z5428 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5470 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1191,(R Z2502 u111 111),Z4579⟩,⟨⟨(R u7 Z335 7),Z5738,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 Z2812 126),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R Z651 u69 69),(R Z6158 u111 111),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1909,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5018⟩,⟨⟨(R u84 Z947 84),(R Z7628 u116 116),(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z2105 u43 43),Z3665,(R Z5324 u91 91)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z5499 u91 91),(R Z87 u82 82),(R Z87 u82 82)⟩,(R u57 Z1242 57),(R u121 Z2547 121),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),Z5771,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1736 u36 36),Z2864,(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R Z701 u94 94),Z6940,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1951,(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127),Z5054⟩,⟨Z1046,Z2183,(R (R Z4031 u12 12) u76 76),Z5374⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5579,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1337 u94 94),Z2620,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),Z5825,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1758,Z2913,(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z7073,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1992 7),Z3351,(R Z5220 u91 91)⟩,⟨Z1077,(R u107 Z2274 107),Z4291,Z5403⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5640 u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1485,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨(R u107 Z532 107),Z5855,(R u107 Z532 107),(R u107 Z532 107)⟩,(R u100 Z1862 100),(R u121 Z2951 121),(R Z4956 u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z7448 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z2062 100),Z3470,Z5294⟩,⟨(R u7 Z1137 7),(R u126 Z2384 126),(R Z4446 u96 96),(R (R Z5437 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5454 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1158 71),(R u126 Z2393 126),Z4515⟩,⟨⟨(R u7 Z317 7),(R Z5650 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1497 u94 94) u125 125),Z2764,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩,⟨⟨Z621,Z5864,Z621,Z621⟩,(R (R u100 Z1870 100) u116 116),(R u121 Z2963 121),(R Z4963 u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R Z7502 u28 28) u82 82),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2071,Z3505,Z5304⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5485 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1205 u20 20),Z2507,Z4642⟩,⟨⟨(R u7 Z344 7),Z5745,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1695 65),Z2825,(R (R (R Z4832 u12 12) u76 76) u96 96)⟩,⟨⟨Z663,(R Z6738 u28 28),Z663,Z663⟩,(R Z1921 u69 69),(R (R Z3119 u116 116) u123 123),Z5038⟩,⟨⟨(R u84 Z1004 84),(R (R Z7739 u28 28) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u121 (R u107 Z2121 107) 121),Z3756,(R Z5345 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5519 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1270 121),Z2560,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z5777,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1744,Z2874,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z6972 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1963,(R u127 (R u126 Z3293 126) 127),Z5204⟩,⟨Z1056,(R u107 Z2217 107),Z4094,Z5379⟩⟩,⟨⟨⟨Z270,(R Z5610 u96 96),Z270,Z270⟩,(R (R Z1364 u28 28) u155 155),(R (R Z2663 u116 116) u123 123),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z484,Z5838,Z484,Z484⟩,(R u107 (R u100 Z1796 100) 107),(R Z2927 u116 116),Z4934⟩,⟨⟨(R Z780 u12 12),(R Z7129 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u71 Z2016 71),Z3382,Z5263⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4327 u91 91),Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5461 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1167 71),Z2459,Z4561⟩,⟨⟨(R u71 Z322 71),Z5712,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u127 Z1594 127),(R Z2770 u125 125),(R (R (R Z4808 u12 12) u76 76) u91 91)⟩,⟨⟨Z632,Z6082,Z632,Z632⟩,Z1885,(R u126 (R u121 Z2997 121) 126),Z4976⟩,⟨⟨Z881,(R Z7516 u82 82),Z881,Z881⟩,(R u100 Z2075 100),Z3546,(R Z5316 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5490 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1220 84),(R u57 Z2524 57),Z4659⟩,⟨⟨(R u71 Z364 71),Z5762,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1703 65),(R u127 Z2853 127),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z6891 u28 28),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1925,(R u126 Z3204 126),Z5044⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R Z7761 u28 28) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,(R u121 Z2128 121),Z3868,(R Z5350 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5548,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1288,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u65 Z430 65),Z5783,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u100 Z1751 100),Z2897,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z6990 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1973,Z3317,(R Z5212 u91 91)⟩,⟨Z1067,(R (R (R u107 Z2240 107) u111 111) u123 123),Z4107,Z5393⟩⟩,⟨⟨⟨Z289,(R Z5614 u96 96),Z289,Z289⟩,(R (R (R Z1443 u76 76) u91 91) u96 96),Z2668,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),Z5844,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u100 Z1846 100),(R u57 Z2939 57),Z4945⟩,⟨⟨(R Z806 u76 76),(R (R Z7134 u28 28) u111 111),(R Z806 u76 76),(R Z806 u76 76)⟩,Z2044,Z3390,Z5272⟩,⟨(R (R Z1124 u82 82) u94 94),Z2339,(R Z4338 u91 91),Z5415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5467 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1174 71),(R (R (R Z2480 u46 46) u64 64) u176 176),Z4567⟩,⟨⟨(R u71 Z331 71),Z5730,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 Z2806 126),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z644,Z6126,Z644,Z644⟩,Z1902,(R u57 Z3033 57),Z5015⟩,⟨⟨Z917,(R (R Z7562 u82 82) u116 116),Z917,Z917⟩,(R u57 Z2089 57),Z3642,(R Z5321 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5495 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1232 u96 96),(R u121 Z2541 121),Z4667⟩,⟨⟨(R u71 Z370 71),Z5768,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1717,(R u127 Z2860 127),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z685,Z6927,Z685,Z685⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u127 Z3246 127),Z5049⟩,⟨⟨Z1030,(R Z7838 u116 116),Z1030,Z1030⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z3986 u12 12) u76 76),Z5369⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5572,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2611 u82 82),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z457,Z5819,Z457,Z457⟩,Z1755,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z7064,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1981 7),Z3323,(R Z5217 u91 91)⟩,⟨(R Z1074 u69 69),(R u107 Z2269 107),Z4286,Z5399⟩⟩,⟨⟨⟨Z293,(R Z5635 u96 96),Z293,Z293⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2735,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z5850,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u100 Z1853 100),(R u57 Z2946 57),Z4949⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z7357 u28 28),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2058,Z3427,Z5285⟩,⟨Z1129,(R u126 Z2377 126),(R Z4362 u91 91),(R (R Z5432 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5471 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1196,(R Z2503 u111 111),Z4581⟩,⟨⟨(R u7 Z337 7),Z5739,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1666 1),(R u126 Z2813 126),(R (R Z4823 u12 12) u76 76)⟩,⟨⟨Z652,Z6166,Z652,Z652⟩,Z1911,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5029⟩,⟨⟨(R u84 Z950 84),(R Z7633 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u121 (R u107 Z2112 107) 121),Z3689,Z5333⟩⟩,⟨⟨⟨Z88,(R Z5500 u91 91),Z88,Z88⟩,(R u57 Z1245 57),(R u121 Z2548 121),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u1 Z396 1),Z5772,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u100 Z1739 100),(R u127 Z2865 127),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R Z702 u94 94),Z6942,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1952,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z5193 u91 91)⟩,⟨Z1049,Z2185,(R (R Z4034 u12 12) u76 76),Z5375⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z1339 u82 82) u94 94),Z2623,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z472,Z5826,Z472,Z472⟩,Z1763,Z2914,(R Z4922 u91 91)⟩,⟨⟨(R u71 Z748 71),Z7075,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1995 7),Z3353,Z5233⟩,⟨Z1079,(R u107 (R u100 Z2276 100) 107),Z4298,Z5404⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z5641 u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1487,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5857,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R (R u100 Z1865 100) u116 116),(R u121 Z2952 121),(R Z4959 u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z7449 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z2067 100),Z3471,Z5295⟩,⟨(R u7 Z1141 7),(R u126 Z2386 126),(R Z4454 u96 96),(R (R Z5438 u91 91) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18136 ok18136)
