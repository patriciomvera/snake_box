import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36261 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774702708119928856) (lf 7453151213295266594824) (lf 155653)) (node (lf 15503646887) (lf 774702707247513624) (lf 104464745218086) (lf 15503646887)) (node (lf 44535120453701) (lf 1116991671688314932) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 1117009263874228308) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490135177) (lf 1026919677798285319) (lf 7453178237092054122508) (lf 13490135177)) (node (lf 16040468655) (lf 963853891597418520) (lf 999910174930747466) (lf 16040468655)) (node (lf 5436465223) (lf 8486529194683838267446) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 1130494775062216712) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 963875882433953856) (lf 7453250299084138692628) (lf 14161207443)) (node (lf 105015642841239) (lf 864785694911365164) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 136347495776314) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 1130507970409906202) (lf 3195163) (lf 3195163))) (node (node (lf 10403070090) (lf 125353654517850) (lf 7453232287984164061210) (lf 10403070090)) (node (lf 5033730115) (lf 954862082686664756) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 954873078205808712) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178833) (lf 1130517867491098672) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 1035911484024225803) (lf 6493992579054663139336) (lf 1597575)) (node (lf 58827831877675) (lf 819738703521300504) (lf 108863060230186) (lf 58827831877675)) (node (lf 114912455598217) (lf 7527136373262611120182) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324271) (lf 1026938369496268886) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 774698310208405636) (lf 954863182198259719) (lf 7453250294686092181516) (lf 774698310208405636)) (node (lf 11879702701) (lf 1116976278525526040) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 1026926274868150330) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 137999447851020) (lf 2056381) (lf 2056381))) (node (node (lf 810731505810817156) (lf 1008916274136809479) (lf 122055723565076) (lf 810731505810817156)) (node (lf 16711590041) (lf 8486421102795223040044) (lf 16711590041) (lf 16711590041)) (node (lf 122609976533143) (lf 8265060184905422045248) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309863) (lf 138001863934020) (lf 3309863) (lf 3309863))) (node (node (lf 123156108083344) (lf 1035951066443415563) (lf 7674755346455666966554) (lf 123156108083344)) (node (lf 55531042086981) (lf 864790091615698996) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 109959619231816) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 1130534361105285182) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 900814492802809900) (lf 7010555456314998652936) (lf 4630814725)) (node (lf 3020251173) (lf 8412580072309605793816) (lf 130853695766576) (lf 3020251173)) (node (lf 99740291179273090748661770) (lf 7822338321638029361206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 123152416637018) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 1116992772475125814) (lf 8781559983183671934988) (lf 1695883)) (node (lf 3691405347) (lf 810742499382820908) (lf 3691405347) (lf 3691405347)) (node (lf 15101206735) (lf 1035940071326974010) (lf 15101206735) (lf 15101206735)) (node (lf 3318163) (lf 1103472078591655956) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 112159514902604) (lf 7453250300183650320406) (lf 118209782145171)) (node (lf 35738356244527) (lf 9150548925446248644652) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 8486466149786613104704) (lf 14832804045) (lf 14832804045)) (node (lf 3522869) (lf 1130514568150859812) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 125352782102535) (lf 909831589071503422) (lf 15235080355)) (node (lf 125908377182341) (lf 9150503893848021368884) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 954875278302806092) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342697) (lf 1130517869235929162) (lf 3342697) (lf 3342697)))) (node (node (node (lf 581639) (lf 819754097288069172) (lf 114358336749576) (lf 581639)) (node (lf 846771849111306380) (lf 8412634115505134338072) (lf 114362363281476) (lf 846771849111306380)) (node (lf 44535388872717) (lf 8265105215404137693238) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 123153758896224) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 126453166161978) (lf 84672327663636) (lf 10805715081)) (node (lf 12685058197) (lf 963864884029112364) (lf 12685058197) (lf 12685058197)) (node (lf 14430150867) (lf 125351037190202) (lf 14430150867) (lf 14430150867)) (node (lf 3211535) (lf 1130494776001740822) (lf 3211535) (lf 3211535))) (node (node (lf 10268893321) (lf 1117009265149542484) (lf 909809595080851478) (lf 10268893321)) (node (lf 105565935550638) (lf 94566456573996) (lf 105565935550638) (lf 105565935550638)) (node (lf 105784551419033653416149022) (lf 1026926275271098432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440961) (lf 137999850209318) (lf 3440961) (lf 3440961))) (node (node (lf 11611185285) (lf 136348502573176) (lf 7010555471708161441828) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 1035926877187555380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 1008918473831350348) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3506553) (lf 16846274670) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 83572212318232) (lf 7453160220494521352200) (lf 286731)) (node (lf 11879637157) (lf 810731501850624024) (lf 8781559997477323096102) (lf 11879637157)) (node (lf 44535120453641) (lf 900819985864540214) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 1008922871877861460) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 98965375500340) (lf 891800696545394700) (lf 221195)) (node (lf 12819226791) (lf 1116976278525394968) (lf 130856782774366) (lf 12819226791)) (node (lf 6375989323) (lf 1035927976967716918) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 1130511267736879112) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556941843) (lf 1026926274868150283) (lf 96766955749396) (lf 3556941843)) (node (lf 12282405017) (lf 900814489514475564) (lf 12282405017) (lf 12282405017)) (node (lf 47834326425623) (lf 7822320312737077985344) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375389) (lf 1130514567479771162) (lf 3375389) (lf 3375389))) (node (node (lf 19059130380) (lf 9060565082) (lf 93468823470106) (lf 19059130380)) (node (lf 14161584323) (lf 1026919677798334516) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095008) (lf 954873079279550536) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391829) (lf 1130525564072607792) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335443) (lf 1116976279800709144) (lf 7010510420318724866056) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 83568923983896) (lf 909820590197129258) (lf 90068884478223274941366282)) (node (lf 110514207752328) (lf 8265006136212335362102) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 1008923971389489238) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 100064886997046) (lf 7453277316283856453644) (lf 918828891447050372)) (node (lf 1450157) (lf 810742494819418156) (lf 1450157) (lf 1450157)) (node (lf 1712209) (lf 105561572507706) (lf 1712209) (lf 1712209)) (node (lf 137455329837244) (lf 1130500272888872972) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 954862087049461892) (lf 1035937874518523976) (lf 7010456384819777716246) (lf 954862087049461892)) (node (lf 2039961) (lf 7896161321232462676012) (lf 2039961) (lf 2039961)) (node (lf 1108007568553951382) (lf 9150503900445091135552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244331) (lf 2007200) (lf 3244331) (lf 3244331))) (node (node (lf 1335331) (lf 1117015860944044043) (lf 114359544709146) (lf 1335331)) (node (lf 117111747289283) (lf 7822320306140008218676) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139264549) (lf 1008916276150272072) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342687) (lf 16443277380) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 918828891312324652) (lf 7453340364479616499720) (lf 13221568645)) (node (lf 3020201997) (lf 7527172385566955733016) (lf 882809987549134910) (lf 3020201997)) (node (lf 927853687049044106) (lf 8486421108292781178934) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 1117018059967332442) (lf 2056437) (lf 2056437))) (node (node (lf 927837190414745734) (lf 105562444922938) (lf 130851279847436) (lf 927837190414745734)) (node (lf 12148170899) (lf 7527091331768779194412) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 116554273030202) (lf 123709085556881) (lf 123709085556881)) (node (lf 3383707) (lf 1130500273425743892) (lf 3383707) (lf 3383707))) (node (node (lf 963870386017198214) (lf 1026932871938015243) (lf 7305766419586253045782) (lf 963870386017198214)) (node (lf 35738356211743) (lf 1116987273641672748) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701915) (lf 1008911876090445888) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359035) (lf 1130534359360454692) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 126453166194790) (lf 13288865862) (lf 1351717)) (node (lf 8412670170696942895236) (lf 8265096207105371308084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029942616103) (lf 8265105227498765598796) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309935) (lf 138002266128458) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1630343) (lf 98965375107124) (lf 8781650052977196253192) (lf 1630343)) (node (lf 3288719399) (lf 7896161310237346398232) (lf 111063962566726) (lf 3288719399)) (node (lf 112713566560397) (lf 9150548930943806783542) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 1117018059967381604) (lf 2007269) (lf 2007269))) (node (node (lf 14027071633) (lf 9329000506) (lf 891800697082265620) (lf 14027071633)) (node (lf 30239992635415) (lf 1035922479140782124) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134419) (lf 8456454202) (lf 14430134419) (lf 14430134419)) (node (lf 3326223) (lf 1130512368188047382) (lf 3326223) (lf 3326223))) (node (node (lf 10805780617) (lf 1008923970718318603) (lf 130851950936086) (lf 10805780617)) (node (lf 21475369022) (lf 7379517383576880857140) (lf 21475369022) (lf 21475369022)) (node (lf 123710025162959) (lf 1035933475868033088) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195205) (lf 1130511270018580522) (lf 3195205) (lf 3195205))) (node (node (lf 125905692565637) (lf 6715389545532692463640) (lf 7453376408669798318116) (lf 125905692565637)) (node (lf 127007083520195) (lf 8412724202890844700724) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 9150611993433217990732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3416479) (lf 138004682096744) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900803497418096664) (lf 7305604282303086018568) (lf 77978150488493595035746308)) (node (lf 1368201) (lf 810731502924365848) (lf 7010555475006696325162) (lf 1368201)) (node (lf 57729259970569) (lf 100061598400566) (lf 57729259970569) (lf 57729259970569)) (node (lf 876589) (lf 1026937270387376212) (lf 876589) (lf 876589))) (node (node (lf 1269899) (lf 98965107228724) (lf 7231862344203410636812) (lf 1269899)) (node (lf 1450033) (lf 1008889886529028120) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 100064014712886) (lf 7449862223) (lf 7449862223)) (node (lf 1117028512710705334) (lf 1130517864806744072) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46732801155093) (lf 105562445267008) (lf 7674728321559367811092) (lf 46732801155093)) (node (lf 16711688375) (lf 900814490588217388) (lf 16711688375) (lf 16711688375)) (node (lf 12618104422856248672278) (lf 8412616123096857378880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522845) (lf 137999044902938) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 136347495645195) (lf 7305766421785276301338) (lf 4228112411)) (node (lf 15235342531) (lf 7379562419573154644020) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 8265105225299742343240) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 1130512370872401982) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 810742500255236140) (lf 8191102041038283653128) (lf 1089541)) (node (lf 95669055742090) (lf 1116976278525132824) (lf 130853293113386) (lf 95669055742090)) (node (lf 50033081294923) (lf 9150449851752004452406) (lf 50033081294923) (lf 50033081294923)) (node (lf 1949872) (lf 1026938371241181270) (lf 1949872) (lf 1949872))) (node (node (lf 647185) (lf 1026920777309929483) (lf 104463000387596) (lf 647185)) (node (lf 1450129) (lf 7822230229749414133804) (lf 1450129) (lf 1450129)) (node (lf 53331750363153) (lf 1026930672914726970) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884563509310) (lf 1130517865075179532) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47830836387863) (lf 109958276907019) (lf 855771900197453846) (lf 47830836387863)) (node (lf 1414164371814629402) (lf 8486457131592242069548) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909840411) (lf 8265096213702441074752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 16845635688) (lf 3178801) (lf 3178801))) (node (node (lf 3422871587) (lf 1035953265466703879) (lf 909817295420342308) (lf 3422871587)) (node (lf 125907840344261) (lf 900818888634728500) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1035937872572366920) (lf 7047258181) (lf 7047258181)) (node (lf 3490145) (lf 1130534361507938372) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 1026915279751708679) (lf 107761266884616) (lf 11074183301)) (node (lf 103915460059277) (lf 8265042148516679974936) (lf 111063425695806) (lf 103915460059277)) (node (lf 113263322349706) (lf 954863182601158710) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056439) (lf 136347495776346) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 9060433978) (lf 7010438369321756573716) (lf 5435957261)) (node (lf 1482805) (lf 8412535047308448284716) (lf 1482805) (lf 1482805)) (node (lf 15101206673) (lf 1117009263874179130) (lf 15101206673) (lf 15101206673)) (node (lf 3260681) (lf 1130517865612050452) (lf 3260681) (lf 3260681))) (node (node (lf 153933305790484) (lf 112158642372615) (lf 855766399552307222) (lf 153933305790484)) (node (lf 34638576148511) (lf 9150593961442522431532) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825498701903) (lf 1116998268757950528) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522875) (lf 1130511269750145062) (lf 3522875) (lf 3522875))) (node (node (lf 10773132750418740527108) (lf 126452897923174) (lf 13959954512) (lf 10773132750418740527108)) (node (lf 47833655337027) (lf 9150539922645040398388) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798918) (lf 963882478899740748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424627) (lf 1130525566220091472) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9739988966106397196292) (lf 954862086109429812) (lf 7231790286609372577804) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 954846691000483864) (lf 122059079008326) (lf 4228243499)) (node (lf 121509793800333) (lf 1035927976699183158) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 126452293779558) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 8456192007) (lf 6272631656766815633428) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 7379562415175108132908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531270608053633044) (lf 1117015860944044090) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 1130525562327777302) (lf 3277079) (lf 3277079))) (node (node (lf 6107160603) (lf 1035945568885194763) (lf 855771900465889306) (lf 6107160603)) (node (lf 106115691323553) (lf 8264961099116549947444) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967029966) (lf 7822338331533634011208) (lf 14967029966) (lf 14967029966)) (node (lf 3260743) (lf 1130517867088445482) (lf 3260743) (lf 3260743))) (node (node (lf 56628540203047) (lf 7527046284777389129752) (lf 122056797306916) (lf 56628540203047)) (node (lf 127008023044291) (lf 1008905281033994292) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500755017) (lf 1117004865827848268) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441023) (lf 6493884492663606050824) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 963853892201398296) (lf 909815094786473992) (lf 1335429)) (node (lf 1450121) (lf 7084369463003828371480) (lf 7453340383171314171946) (lf 1450121)) (node (lf 12101532530700077006856) (lf 100062672142390) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1957999) (lf 1035944470984310868) (lf 1957999) (lf 1957999))) (node (node (lf 5167489029) (lf 864791193073483830) (lf 7453232280287582666764) (lf 5167489029)) (node (lf 1369121227842879504) (lf 9150611964845915668504) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040730831) (lf 954868679756480570) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 137997836943368) (lf 25233924214) (lf 25233924214))) (node (node (lf 117110136283283) (lf 918844284206678088) (lf 108861583835156) (lf 117110136283283)) (node (lf 1581237) (lf 7896125292435443646508) (lf 1581237) (lf 1581237)) (node (lf 122609976631495) (lf 900825487046672448) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162407) (lf 138000119103530) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 9329164378) (lf 7453367395972985421850) (lf 6375858207)) (node (lf 1613893) (lf 864790090541957172) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1008916274136957000) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 16845881406) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 94567328596012) (lf 7305676339897124077576) (lf 4630585349)) (node (lf 26941055131685) (lf 7822284261949826400280) (lf 111062486171696) (lf 26941055131685)) (node (lf 50033081278531) (lf 8486403093894271664182) (lf 50033081278531) (lf 50033081278531)) (node (lf 974947) (lf 1117010363385987158) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 100064618692662) (lf 108861046964236) (lf 1187975)) (node (lf 3959857203) (lf 8412526040109193527340) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632502259728) (lf 109959619084346) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227907) (lf 137998105378828) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 109959619084295) (lf 7453223278585886048278) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 8265105209906579554348) (lf 12685058221) (lf 12685058221)) (node (lf 1558295504352788506) (lf 9150539929242110165056) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375413) (lf 1130500274499485732) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 125351439925259) (lf 909820593955225642) (lf 12013838499)) (node (lf 125907571875973) (lf 918833286070501428) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134550210374361710628) (lf 109959619362888) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408231) (lf 16845946950) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1105927) (lf 1035922481624170540) (lf 7674755336560062316552) (lf 1105927)) (node (lf 6936768500368374268044) (lf 900803496814116888) (lf 114361960628286) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 954863183674900534) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 1026943867457142880) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 125351036928011) (lf 6051225691885624573972) (lf 9731940489)) (node (lf 169328347742228) (lf 864785690750566444) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107603027) (lf 1026938369496236090) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 1130534358286712852) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 1008922873824018516) (lf 8191246163922941165590) (lf 84122774184073)) (node (lf 96114251522628260181950494) (lf 1026915281496997932) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364451407) (lf 1008911876761583680) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309887) (lf 1130517866820010022) (lf 3309887) (lf 3309887))) (node (node (lf 11611185315) (lf 136348770959466) (lf 7010510435711887654948) (lf 11611185315)) (node (lf 47834057990211) (lf 963869283418030132) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143526567) (lf 1117004865827717196) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408249) (lf 16846143582) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205143287027277830) (lf 98962086723595) (lf 7453160222693544607756) (lf 9740205143287027277830)) (node (lf 7449600047) (lf 8265105198911463276568) (lf 8191291228506517274698) (lf 7449600047)) (node (lf 990904631520952460) (lf 8412724203990356328502) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 1130485978969063432) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 900825487650652224) (lf 91269397528596) (lf 12013707411)) (node (lf 12819292327) (lf 864785692495446060) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 1117018059967332410) (lf 121510330671253) (lf 121510330671253)) (node (lf 3424537) (lf 1130493676758532122) (lf 3424537) (lf 3424537))) (node (node (lf 50029859659795) (lf 117656804900950) (lf 6272631660065350516762) (lf 50029859659795)) (node (lf 12953460897) (lf 819754096684089396) (lf 12953460897) (lf 12953460897)) (node (lf 193520556818512) (lf 8486421118188385828936) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490121) (lf 1130534359763107882) (lf 3490121) (lf 3490121))) (node (node (lf 10847144912193109417990) (lf 8412490000317058220056) (lf 7453250308979743342630) (lf 10847144912193109417990)) (node (lf 8486466154191170060422) (lf 1026919679543509044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598311496) (lf 963886875604074580) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 126452897726475) (lf 8190984947447971807240) (lf 126452897726475) (lf 126452897726475)))))) (node (node (node (node (node (lf 286725) (lf 810731504870522904) (lf 81372987424776) (lf 286725)) (node (lf 127005875298467) (lf 810731499703140376) (lf 7453376409769309945894) (lf 127005875298467)) (node (lf 57729259987013) (lf 98964503085108) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181459531) (lf 116556688998484) (lf 7181459531) (lf 7181459531))) (node (node (lf 7379382255801213173892) (lf 1026919680415924276) (lf 84671790792716) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 1008889885857890328) (lf 13959495760) (lf 11745452199)) (node (lf 6376005711) (lf 1026920777712959542) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 1130496974085505032) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 105559156588555) (lf 93468420816916) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 7527172396562072010796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 8456585274) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3244315) (lf 1130511268944838682) (lf 3244315) (lf 3244315))) (node (node (lf 1812111373) (lf 126452897726554) (lf 6494019610548032061466) (lf 1812111373)) (node (lf 5033746499) (lf 963869282075623476) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 8265096218100487585864) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244369) (lf 16443113520) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 83569997447179) (lf 7010501413119470108680) (lf 1204363)) (node (lf 58827831894059) (lf 864774695634288664) (lf 891806191687614506) (lf 58827831894059)) (node (lf 114362699792580) (lf 7822284278442500816950) (lf 114362699792580) (lf 114362699792580)) (node (lf 13503516619794991923246) (lf 1035945568885227606) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918813498284261508) (lf 954863185621057590) (lf 93467883945996) (lf 918813498284261508)) (node (lf 1450159) (lf 83571340296216) (lf 1450159) (lf 1450159)) (node (lf 16040714439) (lf 1035933474257109050) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 1130493675819008012) (lf 2007261) (lf 2007261))) (node (node (lf 954846693886673028) (lf 1008916276754251848) (lf 9932963860) (lf 954846693886673028)) (node (lf 1581209) (lf 918828889097732140) (lf 1581209) (lf 1581209)) (node (lf 135804116066455) (lf 8412634137495366893632) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326247) (lf 138001998151750) (lf 3326247) (lf 3326247))) (node (node (lf 123158188531864) (lf 123154362876000) (lf 111061009776666) (lf 123158188531864)) (node (lf 97926681115943860034904068) (lf 9150449850652492824628) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1035953273856082082) (lf 8412724213885960978504) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244383) (lf 1130512371275055172) (lf 3244383) (lf 3244383)))) (node (node (node (lf 9463472261) (lf 918828887084204039) (lf 96766150443016) (lf 9463472261)) (node (lf 26941055082509) (lf 8486367048604578218008) (lf 7305793463174249873470) (lf 26941055082509)) (node (lf 99740291233317385855918090) (lf 7896125297933001785398) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 1117015860944044122) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 100064618856502) (lf 114358605185036) (lf 1433735)) (node (lf 3959840803) (lf 819749694074175532) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556937) (lf 112157300195386) (lf 123709085556937) (lf 123709085556937)) (node (lf 3449251) (lf 1130493676355878932) (lf 3449251) (lf 3449251))) (node (node (lf 819738705199775878) (lf 1008918475777507404) (lf 93468555034646) (lf 819738705199775878)) (node (lf 35738356244511) (lf 1026915279752085548) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 963875880487796800) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 1130517866685792292) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 125352782102539) (lf 12751994942) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 918833288486420532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134155788124324) (lf 9150539935839179931724) (lf 134155788124324) (lf 134155788124324)) (node (lf 3441003) (lf 16443326538) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122439) (lf 819754091852234763) (lf 122054918258696) (lf 1122439)) (node (lf 846773498580074636) (lf 8486421091800106762264) (lf 122058944790596) (lf 846773498580074636)) (node (lf 5436448781) (lf 8412679167994082541622) (lf 5436448781) (lf 5436448781)) (node (lf 1728691) (lf 1035953265735155812) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 7114014727) (lf 747685509006147604) (lf 11879456905)) (node (lf 12148056213) (lf 94564040261676) (lf 12148056213) (lf 12148056213)) (node (lf 14295916739) (lf 126450683035706) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 1130496975025029142) (lf 3244303) (lf 3244303))) (node (node (lf 88520954912905) (lf 116556688949259) (lf 114359276273686) (lf 88520954912905)) (node (lf 12819284142) (lf 1116987274044571692) (lf 12819284142) (lf 12819284142)) (node (lf 105785658228184424664121374) (lf 9150611986836148224064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506497) (lf 1130534359494672422) (lf 3506497) (lf 3506497))) (node (node (lf 15369347237) (lf 136347898544139) (lf 792723701350400036) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 98963160776756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 1008918475173527628) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539321) (lf 134705073422430) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 864774700399067160) (lf 82472499068936) (lf 286739)) (node (lf 1368229) (lf 8264952076524132401176) (lf 114360350015526) (lf 1368229)) (node (lf 57729259986953) (lf 918834384642457654) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164155175485482) (lf 9150593983432754987092) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 352267) (lf 1116991672695062580) (lf 909815095054909452) (lf 352267)) (node (lf 16040452263) (lf 83571340165144) (lf 15972810856) (lf 16040452263)) (node (lf 7449731147) (lf 9150620988537844842550) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 1130512367248523272) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704425491) (lf 1026926277485690944) (lf 7453340371076686266388) (lf 5704425491)) (node (lf 16711606453) (lf 8265042159511796252716) (lf 16711606453) (lf 16711606453)) (node (lf 52232641372183) (lf 7896107289032050409536) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391773) (lf 1130517866014703642) (lf 3391773) (lf 3391773))) (node (node (lf 156132396138508) (lf 7114276875) (lf 8191120065332397817882) (lf 156132396138508)) (node (lf 15235326147) (lf 98963160514612) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714698912) (lf 9150539933640156676168) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424597) (lf 138000521297968) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597587) (lf 83571944439832) (lf 7305658325498614562824) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 1008889885857628184) (lf 114360618450986) (lf 90068884532267570048622602)) (node (lf 114362699792520) (lf 8412580088802280210486) (lf 114362699792520) (lf 114362699792520)) (node (lf 131407076245678) (lf 1008923972731666518) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 139275) (lf 1008906381149601846) (lf 96766418878476) (lf 139275)) (node (lf 12953460909) (lf 7084360466799689891884) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 954873077803057210) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438225983) (lf 1130507969470382092) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087250813060) (lf 1035937872303685643) (lf 7453178242589612261398) (lf 954862087250813060)) (node (lf 1116998272919437464) (lf 954857685043019820) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1108003719927611542) (lf 918839885556187200) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260715) (lf 134705073881182) (lf 3260715) (lf 3260715))) (node (node (lf 2617548835) (lf 1117015862219309152) (lf 122056126218266) (lf 2617548835)) (node (lf 125907840311491) (lf 8265042163909842763828) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806341) (lf 1026930673317609544) (lf 6778806341) (lf 6778806341)) (node (lf 3375457) (lf 1103503967650562116) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000375941) (lf 954857688331354156) (lf 104462731952136) (lf 10000375941)) (node (lf 97318390292645) (lf 7822320290746845429784) (lf 7453376422963449479230) (lf 97318390292645)) (node (lf 927853687049044106) (lf 918834386655871030) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 125352782102618) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 112155286781959) (lf 5682272796012252938260) (lf 1187857)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 14027432081) (lf 1008922871206674490) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 1103489670777962516) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 1035940071326973963) (lf 7453340372176197894166) (lf 963870385950048390)) (node (lf 69823350956087) (lf 94566456442924) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034719) (lf 1026926274868363328) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391803) (lf 1130496976098770982) (lf 3391803) (lf 3391803))) (node (node (lf 55528894275619) (lf 1117019160485757030) (lf 936859783905542218) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 8412670159695316156468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273252903) (lf 8486466156383682871372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3482023) (lf 1130534361910591562) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 864790088797028363) (lf 5682263784414951669772) (lf 1122313)) (node (lf 4228259887) (lf 954846689926742040) (lf 8191264204709729747014) (lf 4228259887)) (node (lf 121510062301381) (lf 963870384271835190) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007253) (lf 125352782151780) (lf 2007253) (lf 2007253))) (node (node (lf 14027202705) (lf 136347495383047) (lf 909815095591780372) (lf 14027202705)) (node (lf 34638307581975) (lf 94565114003500) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1026943867054456890) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 1130514567211335702) (lf 3162391) (lf 3162391))) (node (node (lf 720660063086346376) (lf 1026938369496236039) (lf 738678310154043418) (lf 720660063086346376)) (node (lf 21475369008) (lf 7822239241346715402292) (lf 21475369008) (lf 21475369008)) (node (lf 15034212566) (lf 1116998268758081600) (lf 15034212566) (lf 15034212566)) (node (lf 3162439) (lf 1130512369530224682) (lf 3162439) (lf 3162439))) (node (node (lf 8412526040113556504708) (lf 774702702684110872) (lf 108862657576996) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 8486511179185817124916) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 1026932873683042380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359103) (lf 720652915320127496) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1106053) (lf 918817895927611416) (lf 7453178234893030866952) (lf 1106053)) (node (lf 1450149) (lf 9150395792063801491480) (lf 7453277332776530870314) (lf 1450149)) (node (lf 57729796874249) (lf 1008906378532044854) (lf 57729796874249) (lf 57729796874249)) (node (lf 827469) (lf 9150611997831264501844) (lf 827469) (lf 827469))) (node (node (lf 1400971) (lf 98964502642699) (lf 7453223273088327909388) (lf 1400971)) (node (lf 35737416605713) (lf 1008889887871205400) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448523) (lf 1116992771602710582) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 16442785800) (lf 2039929) (lf 2039929))) (node (node (lf 3556941829) (lf 1116998269764829248) (lf 107762072190996) (lf 3556941829)) (node (lf 1499289) (lf 9150485875051465343020) (lf 1499289) (lf 1499289)) (node (lf 12618104419007622332438) (lf 8486403099391829803072) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178789) (lf 1130534358689366042) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 136348770959450) (lf 7453340374375221149722) (lf 6375596059)) (node (lf 14161633475) (lf 7527136372163099492404) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 8412679177889687191624) (lf 6913040483) (lf 6913040483)) (node (lf 3408215) (lf 1130514569895690302) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 8781397851398063046664) (lf 872488965)) (node (lf 94569476931722) (lf 83571339903000) (lf 7453340386469849055280) (lf 94569476931722)) (node (lf 58829174317131) (lf 864791192469504054) (lf 58829174317131) (lf 58829174317131)) (node (lf 15973613744) (lf 1035945569153761366) (lf 15973613744) (lf 15973613744))) (node (node (lf 385055) (lf 1035927976698888203) (lf 7453367388276404027404) (lf 385055)) (node (lf 12953460881) (lf 7896017206044386557996) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 1035937872303685690) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 16442818572) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 109960491778120) (lf 909815095725998102) (lf 47832447000599)) (node (lf 1414164371814563866) (lf 954857686116761644) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 8412670166292385923136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211569) (lf 138004682506350) (lf 3211569) (lf 3211569))) (node (node (lf 6644097059) (lf 1035953265466703883) (lf 11007164452) (lf 6644097059)) (node (lf 112713432342661) (lf 9150485879449511854132) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 9150620998433449492552) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 1130514570432561222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 1026915279751708683) (lf 7453376393276635529224) (lf 13221666949)) (node (lf 97318390243469) (lf 8412616101106624823320) (lf 8191264200311683235902) (lf 97318390243469)) (node (lf 1679437) (lf 8265096208204882935862) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 8456585306) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 6040272907) (lf 7453160227091591118868) (lf 3288473609)) (node (lf 169328347856932) (lf 8486322023603420708908) (lf 169328347856932) (lf 169328347856932)) (node (lf 8265082710607389065360) (lf 116556688949306) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293449) (lf 16442884116) (lf 3293449) (lf 3293449))) (node (node (lf 153933305790472) (lf 112158642372619) (lf 107762206408726) (lf 153933305790472)) (node (lf 69823216705591) (lf 8486529189186280128556) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 105561572720704) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211583) (lf 1130512369261789222) (lf 3211583) (lf 3211583))) (node (node (lf 10773348927599370608674) (lf 126452293746699) (lf 14899478622) (lf 10773348927599370608674)) (node (lf 56629748359235) (lf 954862085505450036) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 1008918473160212556) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506547) (lf 138002668781648) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79791760533807327459983364) (lf 954862086377865268) (lf 7453151215494289850380) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 9150539907251877609496) (lf 13288407110) (lf 7449468971)) (node (lf 990906280989769924) (lf 100062672404534) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147495) (lf 1117019159881777254) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 9060728890) (lf 90169885884436) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 7527136367765052981292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1531270608053633044) (lf 123153758814266) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293463) (lf 137998776467478) (lf 3293463) (lf 3293463))) (node (node (lf 3959644179) (lf 117654858416139) (lf 891800697484918810) (lf 3959644179)) (node (lf 12953559217) (lf 8412535051706494795828) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 7896125307828606435400) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 16845717546) (lf 3293511) (lf 3293511))) (node (node (lf 10846928735012479320070) (lf 7822194189957278826520) (lf 11006705700) (lf 10846928735012479320070)) (node (lf 127008023109831) (lf 8486529193584326639668) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 112158642618444) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506559) (lf 7010393326728413020168) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 83572212580376) (lf 10738532360) (lf 1597573)) (node (lf 96768164659336) (lf 819738701105381400) (lf 104465013653546) (lf 96768164659336)) (node (lf 114912455614661) (lf 1116992771199549494) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324327) (lf 1117009263874359380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5167751181) (lf 864791188308672523) (lf 91268860657676) (lf 5167751181)) (node (lf 1369129474381430800) (lf 1026904286380720152) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13893198023) (lf 963875879145439290) (lf 13893198023) (lf 13893198023)) (node (lf 25233924200) (lf 1130534357481406472) (lf 25233924200) (lf 25233924200))) (node (node (lf 117108257235077) (lf 954873081225707592) (lf 7674755343157132083220) (lf 117108257235077)) (node (lf 12953493657) (lf 918828888023990316) (lf 12953493657) (lf 12953493657)) (node (lf 122609976631447) (lf 7822338327135587500096) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211559) (lf 138000521756720) (lf 3211559) (lf 3211559))) (node (node (lf 123705863905425) (lf 1026943869403299936) (lf 107762474844186) (lf 123705863905425)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 1026930672914874440) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 1103503967247908926) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 900814488306286599) (lf 7453250292487068925960) (lf 1409392645)) (node (lf 26941055131661) (lf 7896071238244798824472) (lf 114361021104176) (lf 26941055131661)) (node (lf 58829979639883) (lf 900819988146356278) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 117656200757334) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 100062672109579) (lf 7674755338759085572108) (lf 1433745)) (node (lf 3557187619) (lf 8486313016404165951532) (lf 3557187619) (lf 3557187619)) (node (lf 123709085573325) (lf 112156226453562) (lf 123709085573325) (lf 123709085573325)) (node (lf 3252619) (lf 1130534357749841932) (lf 3252619) (lf 3252619))) (node (node (lf 100615582834835) (lf 109960223506504) (lf 90170020102166) (lf 100615582834835)) (node (lf 105565801316524) (lf 8412679162496524402732) (lf 105565801316524) (lf 105565801316524)) (node (lf 12765570287405265141786) (lf 954868682575216704) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391797) (lf 1130507971080994852) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 125353654567012) (lf 11409817642) (lf 15235063971)) (node (lf 125908377247941) (lf 8265060178308352278580) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 1117002667207360584) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457383) (lf 1130525565549002822) (lf 3457383) (lf 3457383)))) (node (node (node (lf 73735) (lf 94567328989228) (lf 111059801817096) (lf 73735)) (node (lf 846773498580123812) (lf 7822338305145354944536) (lf 122058542137406) (lf 846773498580123812)) (node (lf 42336231399437) (lf 9150539923744552026166) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1026943868799320160) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 125353654517818) (lf 6272586620770541846548) (lf 10805715085)) (node (lf 12148170901) (lf 900814488306401324) (lf 12148170901) (lf 12148170901)) (node (lf 6107619411) (lf 117654858416186) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 1130488178931875862) (lf 3244301) (lf 3244301))) (node (node (lf 10268893333) (lf 1035944469373550603) (lf 7674755344256643710998) (lf 10268893333)) (node (lf 105565935550638) (lf 1035922479409578028) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825364451359) (lf 9150593972437638709312) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 16443031590) (lf 3350935) (lf 3350935))) (node (node (lf 15369281699) (lf 9060728938) (lf 7010528450110397169700) (lf 15369281699)) (node (lf 56630151012419) (lf 963869284760207412) (lf 56630151012419) (lf 56630151012419)) (node (lf 127008828350631) (lf 112158642487372) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424633) (lf 2007144) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10268778629) (lf 98965375369268) (lf 82472767504396) (lf 10268778629)) (node (lf 11879702699) (lf 8412679151501408124952) (lf 122059347443786) (lf 11879702699)) (node (lf 990906280989720716) (lf 8486511180285328752694) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 1130488177992351752) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 918839882200645643) (lf 747678908983590932) (lf 14161191059)) (node (lf 12819292311) (lf 8412580083304722071596) (lf 12819292311) (lf 12819292311)) (node (lf 1098999269653364932) (lf 125352782102586) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3490073) (lf 1130494776270176282) (lf 3490073) (lf 3490073))) (node (node (lf 50031738740763) (lf 117656200593419) (lf 7453223280784909303834) (lf 50031738740763)) (node (lf 869299194305052832) (lf 864790088797077556) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 193520556818512) (lf 918844282260521032) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195211) (lf 1130507971886301232) (lf 3195211) (lf 3195211))) (node (node (lf 88859811120685952352403462) (lf 8486276976612030644248) (lf 7453277330577507614758) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 1035926877456089140) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1621361843598295112) (lf 963886876946251860) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 136348770959367) (lf 5534689829625983565832) (lf 136348770959367) (lf 136348770959367)))))) (node (node (node (node (node (lf 548869) (lf 810731505138958360) (lf 8191020976244990836744) (lf 548869)) (node (lf 127005875364007) (lf 7084360455804573614104) (lf 108862791794726) (lf 127005875364007)) (node (lf 40136939708425) (lf 1116991672091082804) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181459499) (lf 8412724220483030745172) (lf 7181459499) (lf 7181459499))) (node (node (lf 1138699) (lf 1035926877187244043) (lf 765699906978791436) (lf 1138699)) (node (lf 12819226795) (lf 1026904284635807768) (lf 130855843250256) (lf 12819226795)) (node (lf 7449747535) (lf 9150611981338590085174) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 1130500272620437512) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1008911878707740736) (lf 7010555462912068419604) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7822320301741961707564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 136347898544186) (lf 1761367) (lf 1761367)) (node (lf 3277083) (lf 1130512368456482842) (lf 3277083) (lf 3277083))) (node (node (lf 156132396138508) (lf 126450683035659) (lf 7010528444612839030810) (lf 156132396138508)) (node (lf 13356277955) (lf 98962086772788) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 8412670170690432434248) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342673) (lf 16845766704) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335435) (lf 1116976279532273688) (lf 90169080578056) (lf 1335435)) (node (lf 58827831861283) (lf 900803493190123544) (lf 7674755355251759988778) (lf 58827831861283)) (node (lf 936859236700815496) (lf 7896071254737473241142) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503584176538181550126) (lf 117656200626262) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046280383705464964) (lf 954863182198259723) (lf 765688909446594572) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 1116976278928293912) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 105560230330426) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 1130494775330652172) (lf 2007229) (lf 2007229))) (node (node (lf 954862087250813074) (lf 1008916274136809483) (lf 130851816718356) (lf 954862087250813074)) (node (lf 2040001) (lf 9150503889449974857772) (lf 2040001) (lf 2040001)) (node (lf 1108007568553951430) (lf 8486421113790339317824) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162411) (lf 138002266587210) (lf 3162411) (lf 3162411))) (node (node (lf 123158188531856) (lf 123152416636939) (lf 8191264180520473935898) (lf 123158188531856)) (node (lf 117111478853827) (lf 864790092957876276) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 8486511190180933402696) (lf 1876069) (lf 1876069)) (node (lf 3277151) (lf 1130514570298343492) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 918828891043889196) (lf 7231979435594699227144) (lf 10000343173)) (node (lf 3288703013) (lf 864774698452910104) (lf 7453367415764194721854) (lf 3288703013)) (node (lf 99740291233317385788735498) (lf 8265060179407863906358) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 123153758814298) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695879) (lf 105562176487482) (lf 122055186694156) (lf 1695879)) (node (lf 12282405043) (lf 7084369473998944649260) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 1117004865827602490) (lf 14027432137) (lf 14027432137)) (node (lf 3514795) (lf 1130494775867523092) (lf 3514795) (lf 3514795))) (node (node (lf 963853893275631750) (lf 1008918473160097803) (lf 7453277321781414592534) (lf 963853893275631750)) (node (lf 69823350956091) (lf 1035922479141044268) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 9150548936441364922432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424567) (lf 16443015204) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 125353654730852) (lf 13154648132) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 7896161325630509187124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 954875279644983372) (lf 1892455) (lf 1892455)) (node (lf 3539307) (lf 16845979722) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 819754097556504628) (lf 9127657480) (lf 1237127)) (node (lf 1433647) (lf 918817893981454360) (lf 13154189380) (lf 1433647)) (node (lf 114912724082885) (lf 8486466144289054965814) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056518695862450) (lf 9150621013826612281444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940553) (lf 9060565050) (lf 765699907515662356) (lf 14026940553)) (node (lf 9002857884217955877012) (lf 1008900880973905964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 7114276922) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 1130500273559961622) (lf 3260687) (lf 3260687))) (node (node (lf 10805780629) (lf 117656804606038) (lf 122055857782806) (lf 10805780629)) (node (lf 1581121) (lf 819754092120686644) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 1026926276613275712) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522881) (lf 1130500274902138922) (lf 3522881) (lf 3522881))) (node (node (lf 15369412773) (lf 136348771008632) (lf 7453340379872779288612) (lf 15369412773)) (node (lf 98531217821735768159698950) (lf 1116991671688183860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 8486529206778466173004) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3187075) (lf 138003608305758) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 864774695634010123) (lf 720660611901636616) (lf 548883)) (node (lf 11208532105) (lf 8412526029114077249560) (lf 122056931524646) (lf 11208532105)) (node (lf 57729796874309) (lf 954863182198292534) (lf 57729796874309) (lf 57729796874309)) (node (lf 876645) (lf 1008922873220038740) (lf 876645) (lf 876645))) (node (node (lf 614411) (lf 1116991671687872523) (lf 10738565132) (lf 614411)) (node (lf 16040583343) (lf 8412724187497681911832) (lf 16040583343) (lf 16040583343)) (node (lf 6375989319) (lf 1035927978309894198) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 1103492968507588616) (lf 16577781943) (lf 16577781943))) (node (node (lf 3556974613) (lf 1035933474257109003) (lf 104463537258516) (lf 3556974613)) (node (lf 1581239) (lf 8412616112101741101100) (lf 1581239) (lf 1581239)) (node (lf 65426780905495) (lf 900825484630753344) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440925) (lf 16845586458) (lf 3440925) (lf 3440925))) (node (node (lf 19059081228) (lf 9329000538) (lf 7453277323980437848090) (lf 19059081228)) (node (lf 13624729795) (lf 1116991671687921716) (lf 13624729795) (lf 13624729795)) (node (lf 123709957996704) (lf 954873080621727816) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490133) (lf 1130534360165761072) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 83572212875288) (lf 7453232278088559411208) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 1026904284635545624) (lf 122057199960106) (lf 90068884532267569981440010)) (node (lf 114362699776136) (lf 8486367065097252634678) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040730801) (lf 8486529212276024311894) (lf 16040730801) (lf 16040730801))) (node (node (lf 253969) (lf 1008906378532012043) (lf 792710507210866700) (lf 253969)) (node (lf 11879686289) (lf 7379508371979579588652) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 109957203165242) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563640414) (lf 1130512367516958732) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 109958276907015) (lf 84672461881366) (lf 1237015)) (node (lf 34638576050203) (lf 8265096202707324796972) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568553853078) (lf 7896161332227578953792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3309867) (lf 138003608764510) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 123154363039840) (lf 10335617050) (lf 2885984291)) (node (lf 125908377182403) (lf 8412616116499787612212) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806309) (lf 9150611991234194735176) (lf 6778806309) (lf 6778806309)) (node (lf 3408225) (lf 1130525565414785092) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074117765) (lf 94567328858156) (lf 8781505937789120135176) (lf 11074117765)) (node (lf 103915728511147) (lf 7896107267041817853976) (lf 108864402407486) (lf 103915728511147)) (node (lf 113263389532298) (lf 918834387998048310) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007251) (lf 126450951569498) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 112159514787898) (lf 720658413683654676) (lf 1140957193)) (node (lf 12282388627) (lf 7896026213243641315372) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 1026937269984591930) (lf 15101206729) (lf 15101206729)) (node (lf 3211529) (lf 1103492969312894996) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 112159515033676) (lf 104463671476246) (lf 1253401)) (node (lf 69823350956079) (lf 8412724198492798189612) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701911) (lf 1035933474257322048) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440955) (lf 1130500274633703462) (lf 3440955) (lf 3440955))) (node (node (lf 55528894341157) (lf 1117019159478976523) (lf 13557301322) (lf 55528894341157)) (node (lf 8412670172896167501956) (lf 8486457135990288580660) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61029808365607) (lf 963882477557563468) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359091) (lf 16443375696) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40133852209157) (lf 864790093830291508) (lf 6272559594774731063308) (lf 40133852209157)) (node (lf 7449485359) (lf 8412670144302153367576) (lf 8781560015069509140550) (lf 7449485359)) (node (lf 114912724033677) (lf 1008906378532306998) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 1117018060370149476) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 136347495383051) (lf 10738630676) (lf 1204243)) (node (lf 11437260579116744491030) (lf 1116987273641410604) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 186922681647172) (lf 1035951066443415610) (lf 186922681647172) (lf 186922681647172)) (node (lf 3211543) (lf 1130517865746268182) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1026938369496236043) (lf 765699907918315546) (lf 1269787)) (node (lf 12953575601) (lf 7896026217641687826484) (lf 12953575601) (lf 12953575601)) (node (lf 15034212558) (lf 105561572851776) (lf 15034212558) (lf 15034212558)) (node (lf 3211591) (lf 1103492970789290026) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 7084324427007554584600) (lf 111061680865316) (lf 1368103)) (node (lf 127007486189767) (lf 1008905279691817012) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 1035940071595622476) (lf 66527500755045) (lf 66527500755045)) (node (lf 3383707) (lf 6051162634893771505672) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 954846692946640920) (lf 84671522357256) (lf 1138821)) (node (lf 11879620745) (lf 810731504266543128) (lf 792726999885283370) (lf 11879620745)) (node (lf 12101532530700077023300) (lf 1026920777309962294) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 827437) (lf 1026937271729553492) (lf 827437) (lf 827437))) (node (node (lf 1663115) (lf 98965375664180) (lf 738667311682322444) (lf 1663115)) (node (lf 11215908654132681342992) (lf 8486529178191163850776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448519) (lf 900825483422728250) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161192) (lf 16845438984) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704687637) (lf 1116998270033264704) (lf 882786897804951572) (lf 5704687637)) (node (lf 2039991) (lf 900814491930394668) (lf 2039991) (lf 2039991)) (node (lf 12618104422856248573974) (lf 900825485704495168) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195173) (lf 137999716450340) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 9060728922) (lf 104463939911706) (lf 4228112407)) (node (lf 15235375299) (lf 7822284277342989189172) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 963880278534307912) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 1130517868430622782) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 819749699509993516) (lf 6494019600652427411464) (lf 1409359877)) (node (lf 95668988559498) (lf 7379562404179991855128) (lf 107763951239216) (lf 95668988559498)) (node (lf 50032947060803) (lf 7822320307239519846454) (lf 50032947060803) (lf 50032947060803)) (node (lf 15973613744) (lf 9150621006130030886998) (lf 15973613744) (lf 15973613744))) (node (node (lf 81605370723245044590002182) (lf 1035927979182309430) (lf 107761535320076) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 810742496966901804) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 109958276907066) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 16845471756) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 1117002667811340360) (lf 10738647062) (lf 84022336846697872777953286)) (node (lf 1414162721943142426) (lf 9150539918246993887276) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 8486457142587358347328) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244337) (lf 1130494776941264932) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 1035953267949748324) (lf 909818394931970086) (lf 11208532131)) (node (lf 125908377215173) (lf 900818889976905780) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 1035937873914544200) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539297) (lf 1130517868967493702) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 1026915282369413164) (lf 108860778528776) (lf 13221798021)) (node (lf 103915728511117) (lf 8486403077401597247512) (lf 909831585313407038) (lf 103915728511117)) (node (lf 44535388921925) (lf 8412670160794827784246) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 136347898544218) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 9328869434) (lf 82473304375316) (lf 5435957257)) (node (lf 169328347856916) (lf 819749697295401004) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728595) (lf 117653784674362) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 134700107366420) (lf 3326217) (lf 3326217))) (node (node (lf 153933305774088) (lf 963886877550231636) (lf 7453376400973216923670) (lf 153933305774088)) (node (lf 69823216705567) (lf 1026915280154820652) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938767) (lf 8412724209487914467392) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244351) (lf 1103492970520854566) (lf 3244351) (lf 3244351))) (node (node (lf 10773348923200854310916) (lf 126453166358630) (lf 1310824) (lf 10773348923200854310916)) (node (lf 56630151028807) (lf 963869282344288308) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214755541699262988326) (lf 1026932871938129996) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3252619) (lf 1130534362313244752) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 963869285364187188) (lf 7674512144379207122956) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 954846692342661144) (lf 130855172161606) (lf 4228243495)) (node (lf 936861435992506508) (lf 1116992771199811638) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 136347898544234) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 8456192011) (lf 6272640663966070390804) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 7822284272944942678060) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 186922681532436) (lf 1035953265466703930) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326231) (lf 1130534358420930582) (lf 3326231) (lf 3326231))) (node (node (lf 6107127827) (lf 1117010364392734806) (lf 909815095994433562) (lf 6107127827)) (node (lf 12953559201) (lf 8486322028001467220020) (lf 12953559201) (lf 12953559201)) (node (lf 193520556818512) (lf 918844281186779208) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342663) (lf 1130525563669954602) (lf 3342663) (lf 3342663))) (node (node (lf 10847144907794593103878) (lf 7895981166252251250712) (lf 130852890460196) (lf 10847144907794593103878)) (node (lf 7896134315035445444742) (lf 1026919678201331764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621361843598311524) (lf 1117004866230616140) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3539327) (lf 7453115184498247565320) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204359) (lf 1008889888475185176) (lf 87970057879560) (lf 1204359)) (node (lf 1400875) (lf 8412535036313332006936) (lf 7453367404769078444074) (lf 1400875)) (node (lf 110514274869385) (lf 100064014319670) (lf 110514274869385) (lf 110514274869385)) (node (lf 61030076833839) (lf 116556689129556) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81000834017446539126980612) (lf 900819990092513334) (lf 6494019602851450667020) (lf 81000834017446539126980612)) (node (lf 1369129474381414416) (lf 1035911484293300248) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14966972619) (lf 105559156588602) (lf 14966972619) (lf 14966972619)) (node (lf 16712122612) (lf 1130484879725854732) (lf 16712122612) (lf 16712122612))) (node (node (lf 117110136316053) (lf 963880280480464968) (lf 111060607123476) (lf 117110136316053)) (node (lf 1482905) (lf 8265060173910305767468) (lf 1482905) (lf 1482905)) (node (lf 118211661586583) (lf 7896125303430559924288) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227943) (lf 134702926397502) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454617) (lf 1026943867054456843) (lf 7453376403172240179226) (lf 123708011454617)) (node (lf 55530505183301) (lf 8412580087702768582708) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 1035937872303833160) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 1130525565012131902) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 900814492534374444) (lf 93467615510536) (lf 2483134469)) (node (lf 3288703019) (lf 864774697379168280) (lf 122057602613296) (lf 3288703019)) (node (lf 58829979607107) (lf 9150485880549023481910) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 1117010363788755030) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 100064887128118) (lf 111060070252556) (lf 1695889)) (node (lf 3557187603) (lf 810742498040643628) (lf 3557187603) (lf 3557187603)) (node (lf 14027448525) (lf 1008918473160097850) (lf 14027448525) (lf 14027448525)) (node (lf 3260675) (lf 1103464382010146836) (lf 3260675) (lf 3260675))) (node (node (lf 118207768879251) (lf 109959619084299) (lf 7010510428015306260502) (lf 118207768879251)) (node (lf 1564735) (lf 8486466138791496826924) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 963875879414054976) (lf 15101305045) (lf 15101305045)) (node (lf 3424565) (lf 1130512369127571492) (lf 3424565) (lf 3424565))) (node (node (lf 11476983971) (lf 1117018059967332363) (lf 909823892490108976) (lf 11476983971)) (node (lf 117111747289221) (lf 8412634130898297126964) (lf 117111747289221) (lf 117111747289221)) (node (lf 134155788370116) (lf 8412670172889455689804) (lf 134155788370116) (lf 134155788370116)) (node (lf 3178857) (lf 138001997692998) (lf 3178857) (lf 3178857)))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 8191264170624869285896) (lf 188423)) (node (lf 792728653582860428) (lf 7896125281440327368728) (lf 12751536190) (lf 792728653582860428)) (node (lf 5167996941) (lf 954863185017077814) (lf 5167996941) (lf 5167996941)) (node (lf 2056371) (lf 1035951068054077536) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 126452897726522) (lf 6493947549655459119124) (lf 11879456909)) (node (lf 99517816152213) (lf 918828887084318764) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151171) (lf 117656200593466) (lf 5839151171) (lf 5839151171)) (node (lf 3326221) (lf 137999447932950) (lf 3326221) (lf 3326221))) (node (node (lf 88520954929289) (lf 116555346771979) (lf 111060741341206) (lf 88520954929289)) (node (lf 12886466742) (lf 9150620983040286703660) (lf 12886466742) (lf 12886466742)) (node (lf 69825364418639) (lf 1008911878103760960) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375425) (lf 16845684774) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565667) (lf 8456585227) (lf 7453250307880231714852) (lf 125905692565667)) (node (lf 56630687883331) (lf 1008905279020679220) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 8412724216084984234060) (lf 135805726941383) (lf 135805726941383)) (node (lf 3449251) (lf 2056296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490004101) (lf 1008905281637974068) (lf 720660612170072076) (lf 13490004101)) (node (lf 11879702695) (lf 8486466127796380549144) (lf 13556842570) (lf 11879702695)) (node (lf 1695823) (lf 1008906379203444790) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 137999447818248) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 954868683179196480) (lf 6494019607249497178132) (lf 10403111059)) (node (lf 16577454263) (lf 8486367059599694495788) (lf 16577454263) (lf 16577454263)) (node (lf 1098999269653364884) (lf 126450951569466) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3522841) (lf 1130496975293464602) (lf 3522841) (lf 3522841))) (node (node (lf 85232590957989897410068490) (lf 123154362794074) (lf 6272640667264605274138) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 900818886352912436) (lf 1597507) (lf 1597507)) (node (lf 23623114832) (lf 9150503904843137646664) (lf 23623114832) (lf 23623114832)) (node (lf 3293515) (lf 1130512369932877872) (lf 3293515) (lf 3293515))) (node (node (lf 15503515811) (lf 774702705905336344) (lf 7305766428382346068006) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 9150620987438333214772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960547) (lf 1008922871206723668) (lf 7449960547) (lf 7449960547)) (node (lf 136348502523915) (lf 720657313366704136) (lf 136348502523915) (lf 136348502523915)))))) (node (node (node (node (node (lf 286727) (lf 819738704393715736) (lf 7010438362724686807048) (lf 286727)) (node (lf 8486322024707295297670) (lf 7379508360984463310872) (lf 111061815083046) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 864791188308705334) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 8486511196778003169364) (lf 7181262891) (lf 7181262891))) (node (node (lf 106507) (lf 98965107064884) (lf 855771899526365196) (lf 106507)) (node (lf 16040452267) (lf 83569997987864) (lf 14899019870) (lf 16040452267)) (node (lf 5302214727) (lf 1026920779055136822) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 1130507969201946632) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677893651) (lf 1008911876090232843) (lf 7453277320681902964756) (lf 1677893651)) (node (lf 1499317) (lf 7896107278036934131756) (lf 1499317) (lf 1499317)) (node (lf 52232641470487) (lf 7527172407557188288576) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293467) (lf 1103492969715548186) (lf 3293467) (lf 3293467))) (node (node (lf 19059130388) (lf 126453166162010) (lf 7453250302382673575962) (lf 19059130388)) (node (lf 13624713411) (lf 1008905279020417076) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095056) (lf 8486457146985404858440) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375445) (lf 1103503966308384816) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597579) (lf 1116976278524854283) (lf 6272640657369000624136) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 954846689523875864) (lf 111062083518506) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 864791190053584950) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 8412724221582542372950) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401546) (lf 963870384875814966) (lf 7010555458514021908492) (lf 918828891648401546)) (node (lf 12953460909) (lf 6715425585324827770924) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 1116998268757737530) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1810621) (lf 1130496974353940492) (lf 1810621) (lf 1810621))) (node (node (lf 7822230218758660702340) (lf 1026930675263766600) (lf 6272586621870053474326) (lf 7822230218758660702340)) (node (lf 16711688345) (lf 918828890439909420) (lf 16711688345) (lf 16711688345)) (node (lf 999917328870719638) (lf 918839884214009920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195179) (lf 138002669240400) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453030032) (lf 1117015861950873696) (lf 909811794104107034) (lf 1008911880453030032)) (node (lf 125907571876035) (lf 7527172400960118521908) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047258211) (lf 1008916274808094792) (lf 7047258211) (lf 7047258211)) (node (lf 3318163) (lf 1130517868833275972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 918828887084204043) (lf 7305766411889671651336) (lf 11074084997)) (node (lf 3288702989) (lf 864774699795087384) (lf 107764890763326) (lf 3288702989)) (node (lf 113813212455107) (lf 8412634131997808754742) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023669) (lf 125351439925338) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 105557411708939) (lf 9396092940) (lf 1695919)) (node (lf 12148170915) (lf 7379517379178834346028) (lf 12148170915) (lf 12148170915)) (node (lf 15101206733) (lf 112158642372666) (lf 15101206733) (lf 15101206733)) (node (lf 3547567) (lf 1103478675661520916) (lf 3547567) (lf 3547567))) (node (node (lf 7896026202252887867526) (lf 1026932871938015239) (lf 96767089967126) (lf 7896026202252887867526)) (node (lf 35738356211759) (lf 94565114265644) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034767) (lf 963875881829974080) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522871) (lf 1130525563267301412) (lf 3522871) (lf 3522871))) (node (node (lf 8338730055520019054755) (lf 126450951569419) (lf 909835987118014534) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 954862083089530932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616135) (lf 963882476483821644) (lf 61029942616135) (lf 61029942616135)) (node (lf 3285391) (lf 1130525565817438282) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 98965106671668) (lf 130851011411976) (lf 1368199)) (node (lf 3288719403) (lf 918817895323631640) (lf 7674755370644922777670) (lf 3288719403)) (node (lf 114912724082829) (lf 963870382929657910) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 1035953267077333092) (lf 2040053) (lf 2040053))) (node (node (lf 11879587985) (lf 7114014731) (lf 855771900063236116) (lf 11879587985)) (node (lf 1499191) (lf 1026915279751823404) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 136347495645242) (lf 14430134467) (lf 14430134467)) (node (lf 3293455) (lf 1130507970141470742) (lf 3293455) (lf 3293455))) (node (node (lf 10268876937) (lf 1008923973335646294) (lf 10067181590) (lf 10268876937)) (node (lf 175926223028272) (lf 7084369478396991160372) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658223678075989245982) (lf 1035933474525855808) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 1130507971483648042) (lf 3547567) (lf 3547567))) (node (node (lf 15369281669) (lf 6641602569237720039448) (lf 7453367401470543560740) (lf 15369281669)) (node (lf 118210990497987) (lf 98964502954036) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108012517094375590) (lf 1026932872340865100) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 864774700667502616) (lf 7010456377123196321800) (lf 548899)) (node (lf 1450151) (lf 8486313005409049673752) (lf 11140923430) (lf 1450151)) (node (lf 44535120437257) (lf 963870381587251254) (lf 44535120437257) (lf 44535120437257)) (node (lf 876621) (lf 8486529211176512684116) (lf 876621) (lf 876621))) (node (node (lf 1155211) (lf 1116991672963498036) (lf 7010501415318493364236) (lf 1155211)) (node (lf 8781505959783715651750) (lf 8486511163792654336024) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731143) (lf 1116992771199942710) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 1130514566271811592) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704458261) (lf 105560230330379) (lf 7453367392674450538516) (lf 5704458261)) (node (lf 12953510041) (lf 8486403088396713525292) (lf 12953510041) (lf 12953510041)) (node (lf 12618104422856248672326) (lf 8265042170506912530496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3490077) (lf 1130525562596212762) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 136348502523994) (lf 96767358402586) (lf 2080595991)) (node (lf 14161600707) (lf 98964502691892) (lf 14161600707) (lf 14161600707)) (node (lf 123709823778976) (lf 963880277460566088) (lf 123709823778976) (lf 123709823778976)) (node (lf 3539285) (lf 1130511271360757822) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 810742494416699403) (lf 91268592222216) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 83569997725720) (lf 11409358890) (lf 783720904639398026)) (node (lf 1663051) (lf 864791191127326774) (lf 1663051) (lf 1663051)) (node (lf 1949904) (lf 1026938369899003990) (lf 1949904) (lf 1949904))) (node (node (lf 385041) (lf 1026920777309929479) (lf 7453340366678639755276) (lf 385041)) (node (lf 1581233) (lf 7527082324569524437036) (lf 1581233) (lf 1581233)) (node (lf 53331750395977) (lf 1008916274136809530) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563640382) (lf 1130514566540247052) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47830433718291) (lf 109960223342664) (lf 8191048005539336503318) (lf 47830433718291)) (node (lf 1414164371814629418) (lf 8412670155297269645356) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076798001593970114710) (lf 954868680159297600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326251) (lf 16442982504) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 123153758814219) (lf 130852219371546) (lf 2886000675)) (node (lf 117111747322053) (lf 8486403092794760036404) (lf 117111747322053) (lf 117111747322053)) (node (lf 55531981545509) (lf 1026930674659786824) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440993) (lf 138001863475268) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221601413) (lf 1008900883591462956) (lf 7453367386077380771848) (lf 13221601413)) (node (lf 97318390292621) (lf 900803494398197784) (lf 7674755366246876266558) (lf 97318390292621)) (node (lf 112163810721930) (lf 7896161326730020814902) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007219) (lf 126452293746778) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 117656804573242) (lf 6272568606372032331796) (lf 3288473613)) (node (lf 819754100241744018) (lf 819749696221659180) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14027399313) (lf 116555346772026) (lf 14027399313) (lf 14027399313)) (node (lf 3227913) (lf 1130514567077117972) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 1117004867103031372) (lf 8191210135125922136086) (lf 13745439023113)) (node (lf 69823350956063) (lf 1008900881645305900) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690001951) (lf 105560230543424) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506491) (lf 1130507971215212582) (lf 3506491) (lf 3506491))) (node (node (lf 55528894275589) (lf 1117019160754192486) (lf 111061412675658) (lf 55528894275589)) (node (lf 1630279) (lf 954862084163272756) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 9150548943038434689100) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391859) (lf 16846028880) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40133852274697) (lf 900818890580885556) (lf 7010429357724455305228) (lf 40133852274697)) (node (lf 3154468903) (lf 8486457120597125791768) (lf 114362497499206) (lf 3154468903)) (node (lf 121510062301325) (lf 1026920777310224438) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023543) (lf 1117019159479009382) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 136348770959418) (lf 87970863185940) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 94566456180780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 186922681647124) (lf 123152416636986) (lf 186922681647124) (lf 186922681647124)) (node (lf 3227927) (lf 16442900502) (lf 3227927) (lf 3227927))) (node (node (lf 3959676955) (lf 1035945571099918422) (lf 792721505682587674) (lf 3959676955)) (node (lf 12953575585) (lf 819754094268170292) (lf 12953575585) (lf 12953575585)) (node (lf 123160269340878) (lf 1116998269160849472) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227975) (lf 1130514568553513002) (lf 3227975) (lf 3227975))) (node (node (lf 56628540137507) (lf 7379472332187444281368) (lf 114360215797796) (lf 56628540137507)) (node (lf 127008023060679) (lf 9150593965840568942644) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 1035940072937799756) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408255) (lf 6272523563778688778248) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 954846693215076376) (lf 8191047997842755108872) (lf 1204357)) (node (lf 1351817) (lf 819738698957897752) (lf 7305766430581369323562) (lf 1351817)) (node (lf 12101532526851584983048) (lf 1035927976698921014) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 630829) (lf 1035944469642133588) (lf 630829) (lf 630829))) (node (node (lf 1155085) (lf 100064886734902) (lf 7010510422517748121612) (lf 1155085)) (node (lf 1369129474381430828) (lf 1026904285038542872) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966989007) (lf 918839882200645690) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 1130525561388253192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108257235091) (lf 105562176995392) (lf 7453376399873705295892) (lf 117108257235091)) (node (lf 16711606425) (lf 7822338316140471222316) (lf 16711606425) (lf 16711606425)) (node (lf 103367511432038389123694614) (lf 9150485886046581620800) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227941) (lf 137999850668070) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 8456454155) (lf 8191210137324945391642) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 7896071253637961613364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 963880279876485192) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 16443228222) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 94561892663303) (lf 7010528434717234380808) (lf 2483101701)) (node (lf 1417261) (lf 7527136356769936703512) (lf 108863462883376) (lf 1417261)) (node (lf 58829979623499) (lf 8412616117599299239990) (lf 58829979623499) (lf 58829979623499)) (node (lf 1704112) (lf 1035945570495938646) (lf 1704112) (lf 1704112))) (node (node (lf 1187979) (lf 100062672109575) (lf 7453376395475658784780) (lf 1187979)) (node (lf 3691421747) (lf 8264952087519248678956) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502292496) (lf 1117002666804314170) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3195139) (lf 1130525561656688652) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 1117002668079775816) (lf 87970997403670) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 954857687458938924) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224209946) (lf 954868681233039424) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 1130496975964553252) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 125351439925255) (lf 11141382182) (lf 11476967587)) (node (lf 117111478853765) (lf 7822338320538517733428) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1117002666804592712) (lf 6778560549) (lf 6778560549)) (node (lf 3391845) (lf 16443293766) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7231862348606289805445) (lf 1035922479140667403) (lf 8781541966586139164680) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 900803495471939608) (lf 8781560010671462629438) (lf 103915460010125)) (node (lf 5436448843) (lf 8486457137089800208438) (lf 5436448843) (lf 5436448843)) (node (lf 2023603) (lf 8486529217773582450784) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 123154631229498) (lf 720660612706942996) (lf 5436219409)) (node (lf 1387137825643986964) (lf 819749698637578284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5839167571) (lf 1008923970718318650) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 137998642249748) (lf 3178765) (lf 3178765))) (node (node (lf 88520954929301) (lf 116557561413716) (lf 108861718052886) (lf 88520954929301)) (node (lf 96111964126363120197550110) (lf 9150611975841031946284) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451415) (lf 8486511185782886891584) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277119) (lf 1130514568285077542) (lf 3277119) (lf 3277119))) (node (node (lf 10773348927598900822020) (lf 136347495776267) (lf 15973220462) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 8412679166894570913844) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 112157300310092) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375481) (lf 16443490398) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205143286557491204) (lf 98965106933812) (lf 81373255860236) (lf 9740205143286557491204)) (node (lf 7449468967) (lf 963853889181499416) (lf 114362765934666) (lf 7449468967)) (node (lf 990906280989769868) (lf 100064014581814) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147447) (lf 1130480481410842632) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 9329164346) (lf 7453232284685629177876) (lf 10403094675)) (node (lf 12282388631) (lf 7896071249239915102252) (lf 12282388631) (lf 12282388631)) (node (lf 117112149942421) (lf 125351439925306) (lf 117112149942421) (lf 117112149942421)) (node (lf 3408153) (lf 137999447965722) (lf 3408153) (lf 3408153))) (node (node (lf 6107389979) (lf 1117010364661170262) (lf 10738679834) (lf 6107389979)) (node (lf 106115557105825) (lf 819754095341912116) (lf 106115557105825) (lf 106115557105825)) (node (lf 23623114846) (lf 8412634141893413404744) (lf 23623114846) (lf 23623114846)) (node (lf 3457353) (lf 138000118644778) (lf 3457353) (lf 3457353))) (node (node (lf 10847144912192639614982) (lf 774702704831594520) (lf 7010528451209908797478) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 9150611980239078457396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621353597059760200) (lf 963886874530332756) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 117656804573195) (lf 76974940848136) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 1335431) (lf 1026904286984699928) (lf 6272631650169745866760) (lf 1335431)) (node (lf 32438747504683) (lf 819738702179123224) (lf 7453376411968333201450) (lf 32438747504683)) (node (lf 114912455614601) (lf 7379562420672666271798) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324303) (lf 1117009264277127252) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 918834388870463542) (lf 7010528436916257636364) (lf 112711552835717)) (node (lf 11879702701) (lf 1035911485635477528) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 1008911876090232890) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 1130488178260787212) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283269) (lf 109960491647048) (lf 114359142055956) (lf 117110136283269)) (node (lf 2039989) (lf 8412634126500250615852) (lf 2039989) (lf 2039989)) (node (lf 135804653068487) (lf 918839883140268096) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260711) (lf 138001461280830) (lf 3260711) (lf 3260711))) (node (node (lf 105563922038928) (lf 1035951068658057312) (lf 108861986488346) (lf 105563922038928)) (node (lf 55531042054213) (lf 8486367063997741006900) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 1117002666804461640) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 138001460822078) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 900814488306286603) (lf 8191120055436793167880) (lf 2483200005)) (node (lf 24741897609229) (lf 8265006119719660945432) (lf 11812012080) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 900819989488533558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1026943867054456922) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 1116992772206690358) (lf 909804097522712588) (lf 1433739)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 1026932871938015290) (lf 14027448521) (lf 14027448521)) (node (lf 3293443) (lf 1130488178797658132) (lf 3293443) (lf 3293443))) (node (node (lf 118209782161559) (lf 963882476215304203) (lf 91269531746326) (lf 118209782161559)) (node (lf 35738356244535) (lf 963864885371519020) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 8412679173491640680512) (lf 15101305037) (lf 15101305037)) (node (lf 3506485) (lf 1103492970386636836) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 1117018061242564708) (lf 11812470832) (lf 12013854883)) (node (lf 125907840311429) (lf 918833287144243252) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370084) (lf 8486457149184428113996) (lf 134155788370084) (lf 134155788370084)) (node (lf 3309929) (lf 1130534361642156102) (lf 3309929) (lf 3309929)))) (node (node (node (lf 319495) (lf 819754091852234759) (lf 8781559980984648679432) (lf 319495)) (node (lf 846773498580123788) (lf 8265060162915189489688) (lf 108864805060676) (lf 846773498580123788)) (node (lf 5436448837) (lf 963870381855916086) (lf 5436448837) (lf 5436448837)) (node (lf 1859795) (lf 1117015860944126048) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 126450682773515) (lf 7453178241490100633620) (lf 14026940557)) (node (lf 12685058213) (lf 954857684640153644) (lf 12685058213) (lf 12685058213)) (node (lf 5839151123) (lf 123151745499194) (lf 5839151123) (lf 5839151123)) (node (lf 3162383) (lf 1130493676490096662) (lf 3162383) (lf 3162383))) (node (node (lf 10805780631) (lf 116557561544788) (lf 8191264178321450680342) (lf 10805780631)) (node (lf 12886466734) (lf 1116987273641803820) (lf 12886466734) (lf 12886466734)) (node (lf 69825364418591) (lf 8486529200181396406336) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408193) (lf 1130525563401519142) (lf 3408193) (lf 3408193))) (node (node (lf 12148121765) (lf 9329164394) (lf 765702103586127908) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 1026919677798596660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 8486511192379956658252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473785) (lf 16443621486) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13490069641) (lf 1008905281906409524) (lf 6272586616372495335436) (lf 13490069641)) (node (lf 12819243183) (lf 963853890255241240) (lf 130855440597066) (lf 12819243183)) (node (lf 5436465227) (lf 1008906380545622070) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 1130493675550572552) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 954868679756480523) (lf 7010528441314304147476) (lf 12013723795)) (node (lf 12282290327) (lf 864785693569187884) (lf 12282290327) (lf 12282290327)) (node (lf 1098995421161226388) (lf 126452293746746) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162395) (lf 1130500273828397082) (lf 3162395) (lf 3162395))) (node (node (lf 1269898) (lf 123151745499147) (lf 7010510430214329516058) (lf 1269898)) (node (lf 4765294659) (lf 918833285130829876) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 918844283602698312) (lf 123710025212113) (lf 123710025212113)) (node (lf 3342667) (lf 1130514568956166192) (lf 3342667) (lf 3342667))) (node (node (lf 12282355879) (lf 9150359763266782461976) (lf 7453340380972290916390) (lf 12282355879)) (node (lf 1646665) (lf 1035926878798266420) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 1026937269984641108) (lf 7449960523) (lf 7449960523)) (node (lf 774702701744422923) (lf 6124985639985762959368) (lf 774702701744422923) (lf 774702701744422923)))))))
set_option maxRecDepth 524288 in
private def p36261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf43048f08a56f4adc73d455b88fa127c24c84a50ab64db406b8fd11f8214c4785455b82f6156c7874b419692155c5a05439a55e18daa1bc6590ca250d62f3862aa867126406453bb894a15b29cfc05d1eea3dac9dd8197273d50c61c18010a82712342449412a85f0bec1b1542d81b24f72a12c065284950aea139429851a502aa13c2910c61509617d8142a84705a41b7942181c2067aa07c2b9281d507e05a938d0e4d50663f28724a7ff50649ff8ea6a83b3dbc9778f6aa72f024c1428231046a08dc0d49396a75b02d49d6936ea8371f5438e5419848608ec79b54178faa1b3a9fec05f27f95056245848f28273d5c9778f52a823017405a93af02711ad635a87310535503e16981c1066150363f68748a8170d7c1868362a8130254977844d1d5a119c7da540781a639f29d9d34d0d2d1b669d986d8a80b08e4a01c22928031c9c9d9d3b305314ffe11c8ea2a5bf011496f53fd806a01c29a7d34f0d2d4fee7ab85cf1f654fe69da809ca7ef1f9c36c53f585ce4dba9f9cfb5278a3f429f8c0df270d4fbe13693bea7db022c02f81af27924fae114871b27d31f9c39353ada75a1c729f3c05f27914f1625093c4a7cb4dec31a53e38dbe1f9436b53e1809e02929efc0cf04860a629eec08f008602829bdc49326f54e8e245848f1f651b0638c87210d6a1b04365877327451aee35d93db8dc602d29ecc0b50dbe1b8c35a86bb0d961dbc9d1d3a300e94f5e05a83e10dc64f563ea876ea7a71c649e453d18e421e9c3b953cfa7520a629e6c05f00c23d4a9e5c1a904694dce9b98f2ca79306bc0fa537b811e4dea9e3c3830a160f929e2c5210ae14f0e2e48f8aa7833dfc9778f7ca77f02d436f86b50e620a629ded2ef1f754eee07680f326c23bf29dcc071000204d29dbc0d7090a4db29dac6d927671f9c39953aba75602d29d8c7d50ddd4ebe37793ad8faa1b8a9d5c6e525b604d29d4c6c10e6d4e9e9578634a74b063c0c98ef0a74700141f053a18112022c77e536b811e4daa375c7e50dd54e7e2858138a73b1f1c382539b837a08d29ccc41b078d0be61b682f906b94e5e134805f016a4db437183650d760d7438e82e703e54df69be8718a72b063c09a53938fca1c6295dc45325de11a42338fbf1f623f54030848106fe10049c78fe7093a15b42b885730a0a4aea9c8c7e50ed54e3e2408061032602d436f86e30d6a1aec3c0876f096615141ef538d8fce1b829c5c27f06e20d7a9c4c36f06bd4e1e02680a0a70b03d40a153838de21f1c38f5381826a01c49bfc6eb26fb1f94365537581264dd29bdc46708994b5604a92d4a6f31b0439053778e4202d436086e6a6eb0a14118537385f60dbc1ae5371812205fa0c0c09103014dbe0d781f2830303f40c0536d852a02d439887e50dbd4dae02580a0a6d3123424493679f7e4bbc7e55365a53e1a529b1c6590ca208042f1536181220602951c67125454d7e32d865107ee0fe42508528a6430a341af47478cd60ebc2a084fa8d8f1b1c3a341c1a6421d220dfc1bf038219929aec4ef26b71e3434c86c58d8a1f829acd32926594d26338935126534d243f54799855e18da364d3290d921d243cc93578662190c29a535582ee061a9a9c78d05721b1439f82d4a6a319c43585311a6221d229a7c2d5269b1f6439dc7e90e754d2e3ec8698a6931b243eb8698a68f1ad43c084b4a68b135c27753438cfe0f5c2875341895218d299fc689261d4cf6347930ea677190c16a53398ce21a6299bc1b9005d4cd6364875ca6671e2c27753318f621b143b18368a65f136429a532d8cfa1ac2995c6c926531d741b4532786d20bc4992c75d0e871fb43a1473d8f121fa43d646c38e7a0da43618760a6471fac990c7ed0e714c7e254862ea63b0adc16a531b810210aa98cc13305e11f463e88644a62f1c343c5c7dd0f154c563cc87ed0e111bee36286fa8e9f1e7c3d9874ea6271fb43cc53118fda1f5a987c6670d394c36361874505e11e463f68790a6174c1c33253098e1a0ace3ee873c854b0acc15280c8a60f00a401585a2a60b0714143822ea6071a0c980c1330a214bfe141822ea5fb194c325869ca5f715d497cc7db0fba1eba97bc6690b794bd633e834b05dd4bce26b84eca5e3005c01583c485bb0b7407c812088930e3422452ef812a126c1c68450a5db055c975c0f502414ba6830840720a94b9e14c871925cb1f9439852e3866e1aa2970c0bd03414b7e03180e102c6020a96ec77125b71f1c37841bb8182031401741b9837206ec33252d980d2126c1fa52d7812a3a5c96ac49d08a14b4e1718120a5a301a434e86850d0e0ff2967c0e102ba067a966c62f0c6e0a04965c4a501914b2629f8476a58f194c32f8528896f11fc25b52c58a9215e2961c0e102ba0682960c16505c604aa95fd2af256d4af629f847aa5770f7c259852d8ed61f943c04449812a126c22445278a5a195429352b98b0a1aa295bce8f0a623a5a95ac66d03ca170a959c5290a4e1a2c95852a9812a0e1c95452b1892a01a420d838507ed4abe2c192ad892e15b2955c06301ca108404152a988ca124c22447b78fd21eda953c65b0c9a4a9629f86a8a5471a5c950c6af253f1f5c94ec7ed0fd54a6e33a8698a53319dc34c529789c613940175295857e0cfc1975293837a0a0c10352918a8a4a3e26d8532a51b12bc20ac3d70829) (ReplayFast.packedGroup 6 0x518e13d8f4a849f023c1278230a7c74f8c05a54618dc202d2a2fc2810c5d517604992e49d934cac1b54ec38126092c1194e9d806600d47618e9d266a3b22a2dd4170db5515e0798134a8ab0cb4113545389b6151429a54478a8a396aa22c08b044d4ede31386590ca2178424a862ea74f0d141b353878fde1d2e3f4874a8dbb1d6c36e5335811e03741299386a6571f6c3b052e5837a0a0c11a4f0b9e0628440878bce9e07043408a8a708d7f1e9c35f4eff9de21aac77a4ebf89b24d72362c6c50f19244697c857691c719c434b48b98fde1e6e3f4879a8e934cac3a447db8fba1f6a3c4c7970f661fca10fc7e90f1107fe15c82d482ff087c471817f03fd0d5606480df0c6d05fe45c817e83ff3c0c78081ff06aa156e1b29335288a340a1aac21f1e063c040ff891111c63bfc13586a106aa3bf49d0945304b63bec10b81af1cf608a4069872525ca0a521aac6a111c63c0c78081ff13b60dec19183190ab6030c77f821f0d3e192432d8283050e3bec789805f274e0d546018aa319220bac76d814301ea515475f435584d60d4c1aa86ab11763c3c9db92af1e1507fe2ad88e31dfe3c0c780826b043e0b9c0ff8efb00be0c341838313288e08741438ef71e263bfc13593a728ae35b41aa86ab1e1e4abc785890f276d4e9e7898d030d564e9c78754578d3e192432d834518062a8c15c83350e921fb439c82d5020a515608884fd1c39511e02f8efd27424fae0d7939ba7d64dba2adcf0311c6087c9cd855b1df54e6e78088b92736514ca238aeb16c20d141868afea88f1a84a2354539e021a8448894478416096a4edd33519492446a238aea8ab7087c47188b91e061a840f6891106ca0dec18683250646156a45cc6a10126023c12f885a8ab7017c4718eff1e063c04135821f28aa276c45c8c91117631cca2987190fca1cc414a80cb01ae0324785855b255e3c4c3558f0e93b751544718eff1e063c04135821f0d420d4c1758b6113b639d476d8143005208d477e825b27da078c78885ed1cd551564718eff1e063c04135821f0d422bac4728c191a020bac76d8143005208d477e825b27da078c78885ed19ed244677d88e31dfe3c0c780826b043e1a8477b89111a062bac47488e7194a0d2c60c94530e3a0c4c3ea872904563bf411a81b704c6277e06d819e92233bdc7818efb11c63bfc780821f266a0c4c48880cb033d244699a82e704d624441a289df25ce514e02f94529223017c48882950e6a1f5438e9453a6de07cc9e58efca8834cd460c48e3855e087c4718f3ba8820d7a471c2a91e763c044718b61068a0abc57f4f3b91c619743288181041e0c1479d9335054e511e5b0835315a94cd699a833f06a635b299acc91068a30ba79dc6590c92084c2df81810cba194410783051e763e7ca2393350b66320a99ac8e305220afc99a8330a88f0abc1548afea66b0d9c99a874891c70aa4575421f91c6087c77cd4412885087e471821f1a06192432c93711e02084c77c85bf19ee07345c58319060e3294a22c34b1831238e9b888e29d3f4d3416948e39dfe087ca228f0111d2340c11b94470176031c4718ef90472090c77e8e9f04660a1c00c8f13014a1aac787856d2897131c31a48e3843e511477f88e9046e082c10b8e7b01a6512c77d8f011dfe09ac47388e31a06514c77e544784d6087c47388e911c6340c11b82311dfa08e4a238ef91cf6082c0698efb28a706bca28c22d0e521c9c3ea87e70e3a1ccca24d36f06960a6aa22d44126e24e2477b5443855e0d7aa05c67b0a9a1ac210fc21f1e075104a05421fa886087ca2487490fda1d747818f7b04263cec1b394549e07510c10f8f01046e3c0c7b394490e921fb439c8239288a513e15c82d2a8874dc4a21544d9f26122c7d04f0381223c0aa25c1b70465510e173821f1e020b0ea208362843f08dc10f82c305ce0d4c19f89df13b635b49b88efd046600a40de8efb05d60c8c0a18eda9e0708cc0149360858751243a487ed0e720b0c781834528853c0e10f833d046e277ca2581811dfa3c0c0d48232a887192432c9443061a0c1c5d082d3039216fca2954438c921964617944305a60724a2642c3843e0cf4161944ea893512419e821f066a0b0c15f944f85723c0c0c0944b068a510c5d08307185d3c0e11b8efd012608cc1188019005a06dc0de80bb018e099413d828708a23be477d8eff1e263c24121805f03e602342458e9f0e4202943d384530efa11041c08f0308da18d210fc21f26e25144a27834528ae511c10582131cf63bec77f805b01a61ad69b786b50e315166208803900e9515e77c94558c9219642df9453185e320c0e69442a8a70c341838ba1039a3582a27c6490cb23244a298ef9060e513aa29c9df046e084c18683131dfe08ec74f8ef701b6013431b80a5098e069aa28d371067a08dc35086490cb20b9c1a9833f13be276c6b694510416084c18c83231df63bfc1bd8c0315460bac11d8edb1d3e050c06d804d26d600a40528ebf03d604442de83bb1c39514632486591df20c64a27cc03039a16fc735544d839a16fc641544b8c92197432c865119220c1410585bf0c2a39aaa24c331057e0ae4a2254478432085c77f82391df15116a2293711e015116a20835f28870c3418c8b76a8830a34a1fc27f0c6150f615f835306614dae06d936a8fd71fb43f59350a877)) (q (ReplayFast.packedGroup 6 0x8f411354a781a612342e594ae8e6f0d541468265018e02fc298873729823e4c7ca844d08a2114c1be938e8e6f0d54145828104ca031c05f8531032605dc044805b0e6e529c977844d08a2114c1be838729b23e047da8fa701a61234a5a54ed880a52faa6cc1930112016c06a8483271e02d47d186df081e4d1aa5bc40527b1529e02d8fc11efe3d5c06a8483035e02d436f86e10fca1f9c398872705324e5e308822c8e6f0d5414380c30a62064ca6c43558a62064c044805b06aa4e5c24c862b0c5a1714a6d94eb1f263dbc7bf835f01a6099c1b2829b0e6a1cdc3ea87a70e3a1b9c9e480b51eae1234a3c8fb2a72f1a7c9cb94b7012a529aa72ccb90a9232baa5bc3550a623e4c1af836d0c6d4e5e0bb8355272e14c40c980890d3e194432d847d0946127c7d98f9329de3f041b1852f298a52dc06a82e701e6142c2a4941119ae099c2c5938b1efd4e5e2988193011253949cb809529ce11447b3802106be0a9431b53979f263f047b7835f01aa120c0499396a9cb0224060847d093e3e4c7e08f6f06be03549cbd2e504623d5c9cb82a71efd0d56298817706aa12a424c862b0c5a1714a6d94e5286e53ae04a94e988a20084a765437893218b4a6d94f329d203240338069286d53a67bf86a129f15396298819301125074a6694cb1eee1234066826b295d536e0498235003e53a21aac69f06aa025424f94a7a9d611321aad4db04e20d54298819302ee022402d94c51f82035424180b50dbe1b8437187e50fce1f5436587810e4e1dbc38e94a70c561714a7b8fb328f23d5c17581af03f5529e7e080d5294d536e298819301125394a6d8095093e008422843558a6205dc350806506aa126431694e929da3dbc7bf94f3019253e60478eaf04be08ec41c54f381d23c92a76c09529da1132a74c6a1012608c411a80c9036e53a21aac06502ee1a7ca6d827129e6025424f844d08a203241c3835508f553ce29881930112016c7e080d5090602d436f86e30fca1f543c0876f0e3a53cc31585c529ee3ecca3c93c91ead53de24180d500b6102425c854507c553ce04485311f8203540c9805b090602d437087e70e4e1b7c3f287810d96529e06080bd09463ecc20494a729e6089aa7ac505029a0512a53c05b294d53ce34f823729e60284053804f08e553ce7e084830d3e11dc757809b198e152425954db8a62064c04494e529ce5366a0e94d929b553967e08f6f0906024c972823529ae06a4a7254f180420322a75c451070e11ec01080c906ab03741aa53ad9fa2022423f94eb1eea09bc9d654eb9fa211fc044809304624e5c1538f88a8630224350832d1eea024c97282870462539c11a8f5f1f8e06a40db82751e8e00dca188fd1093253aaa18c05b01aa11fc9bb80b50b8a1b8431587e709461adca188fbaa9df3e4c146942ea9db132c06454eb819218b4a74c0df04c5539e0498287046a00b424f8450a9cb016c7d98fc11eae128c06a848304ea538e31594e18b8a4ddaa6cc48d0a62022434f94d7012a127c226845108a600b41be838708f6536406d938f01920a1c7b854d780b63dbc7e0809325ca0a1c06a94d6a9b70f3ca6d94dd1e31537e13594caa9bb126432c865101264b941439434a9b714c434f8f25012a127c226845108a600b41be838708f6025ca6c938f299a0a1c11a538f81120354204938ea9b3099413580c9046a03747b254d7846a10247ab81b704ea3d04a5ec0b5006e52f2a6ad4791efa18b47da54d39fce142c77a54d19d6e4dec7e854cf9d764dec7ea54a99f3a3e547558531295153367ba8ea71ee214c49bd8f6ea9973d943168f70a9933b9c775843d088951de35594768dd31ba405a54c7865a52c6304843d2961531677885311dd5530e77a848b1dd553067c88f9d25de14c47c94effa83a14c47ba4567a742159c674817d01e63bfa2b3d465065a3b8c7ba86ab0a16159aa5fc0b5297b1b7c3f286cb00e952ee229844ca973114c259403180b600c403a54b78cb6150c32883cf0a5e33a466e85310a163baaa1dc17f28763c4a222c609088951d61389474a96b02d436f87e50d96016ca59c039080a01d2a58c22b0c2e110221ec271065a0034007817d087a08b2a57c40b27b3016c9ec54ada5de3f1a9d1d3a31f7e121c7e554ab8dbe02d2a54d37b1f25529e0018074a94b51ec1358f66a94706bc9bb54a1881212e2a4fc489091a3e4ca4ed2ef1f213e867d0827704f23d3a7d0cf6304ea3e829ded3bd1f8d526e11b8298a9333d9c7b786ab0a62393a9dcc5cf277152563049494a92f18246725377a6ee07d2a4ac2290c2e110aa49c165024551be245848f28dd51b6a3680b4a92318247b3548f8c3218c23e7c7e90f9e1912a46c2a90461522e0d7832d046e089aa38d47129130cfc1a58ce8a90f309c6a98353193951fe02d947e86af0cb41ab5485870a0fd2a41c05b00f1520628285730ad551fe01b8070a8fb3de47618f48a8f709c41338f7aa8f3177c31554778c123f1aa3ac2791ef151ce31885df1e454ee620283e0a703016c9dc87a70e4207cc005800327014ee602d86d30de64ee29b4c49126d151c663b8345182151be79292ef1e4551b637287578f8e1d5aa35c489091a3bac9778ee8a8d309fc1b1538d802202d49c686b68e5b1b9c11387a70e59519e140862aa8cb51947894ec3836e3b0aa32c32d1ef1) (q (ReplayFast.packedGroup 6 0x1f9436b826d0112016c13d824f046208d475b8237035200cc7f4d4bd086a05d60ba80108d7708ec35d426d81664e5c1368fe904fa18c295dc5c71fa53fa63108fe90c693da6a5c844e8d7752eca5e46218dce18ba147c03700e909b613693970166188414786bb01a6033406a94a904fe51d235dc0b3272e09b4310828f012a031c228838706fa09949b481930112016c05a86e30faa1dbca1f80b31fc2016ca608f4f27723e3a147c21d067a0a8c1474621a72e1aec31080d3019a0354a5494750dce4e2c7934621816618c405993690112064c13686bb1fc209cc02d80b50dc61f5438e876f0dbe1f943c08651272e4bbc32c85eb0dce3da4310817719fe4aec7c8938b1e454aee2e78f4f27163c5a310d2ef0c42510c7c84f699ed23ed2373c0950dcd3da6139805b1eb23e540d785cf06c60b9c0fd46bb81664e5c136819301120cb435d8fe91ed218d27f4c49329d53da635588f3012a1a7c7b4844d08a20324a75838701ba11ea7b4c4930c5d1aee35d80cd01aa533a35dcf63035e09c432892ef0cb217ac04a936900b602d436f86e10dc61f943f387d50d961e04393876f044e1aec7c68f4904760e1c75d8469089d1aee9778fbf012a4da435d86211faa1b9e24980eb29e21142310c05b0812188235dccff0c4b172c7f44621812a155c2a483df09660df4229844e84db4e5c97780b326d2064c04486510cb618947f0826d28ba3bfc7b3828906c653a417383031dc614bc079850b282205dc66d862119b909b605986251fc24e5c04a93690326022435d826d018e0994142827b08a253047a78f7b070e173c06994b71f1d09b635d80b31fc24e5ca7486e71f4209b413b835f06da3d32373c095046a00b4227845308a2124c118823725de4da40c9808900b602d436f87e50dae528a35dc625272e4bbc05993690326022402d8f791e963d9c13b8f6929d21aec3734f6981663de47a582771dfe4e5c04a80c7089a1144229837d070e4e3ca5a46e78dde0d8c173939f285e3b8a312d397012a02cc9b481930112016c31280c704ca11441c386e728ba09f477f8f691eca00e420280d3297d1b9e9cb8625018e0994373827b2576034c06a9475a9b24dec7c052bb816619449cb92ef012a11441c3844d26d2064c044805b0cb602d436f87e50d963d24355863502ee131c67985450a4a33727a4c05b1f7e52cc7d846e7a72e025431280c708a20df4226845304ca02cc77f8f79271e4aec06694cc8c4b4e5c05994e91e92517477f945d26d202240c9805b28ea02d437387a70f923de435586250b8e3ddaa74c0950196034c06680d5299a08d400f80c909263e041278eb09e9302cc19e8fa1272e4bbc04a93690326022402d80b50dbe1f9436b8f49257608c411a8237005a1144227849308a6528e31a824f294652f6019809ca9473ac47528ead081251462e793d8a5771aac05993690112064c19e8fa100b602d437387a70f923bfc7a585cf0c493d2604a80891ef208c411a8237005a06dc2278f4908a64aec01b809d1d754e5e2988fc48a5b1b9c3d387c91f9609cc9b486ab092a3ecc7e586250b8e3f221aad397044d02ce044805b02ee0d54059809525de127c22694e708a23eec2298f7506fa0e1c7d68039080a14b47e8937b1d6e033435a826505020a2c7c48f5f047606bc113807527c3505c39446b5812a127ca74452d8112016c06a84810a5a09941468f9d032252fa296c48101aa18ac2e284b50a5a5392059c35502ee022402d8fc701661ad4132828105160a341438f891ebe3e747ba80d3035e06449f08fbb294610eca288d02a947016c05a93770dbe17143f292b10d963eb4a2c8fe4a7c3121c9bb85cb1fc91ad6059849906aa3f1c0bb80890c5a3e24a6d8fe51eea1ad40c893a5285e3e7235ac26701a618ac2e2805b02f23eeca3c8f5f035e4f249bb871d08761f54394822c82f3034c24394ae81670d547e3808900b63f4406a847f01660994140828d050e3e247ce8f75032208f49df40b386aa3f4406a805b02f24f847ba94a3016606449d28f9d1e5a0d8c1af938b05ce0c0c1b28f890d6a3d7aa51c62b0b8a0d547e3847f01aa022402d94ed1f3a52f4a538fbb28f23d7c13794a2a94f11fc02d8383294d53b631585c508fe0354044805b04e202d437086e30fce1f5438087270ede1c7421e94e51f7651e49e48f5ea9cb016ca53c40907c14f860498231046a007c06482ad0c6d05e61aa8fc71fa2030405e84a31f760e0c20494a71f3a05e47ba93e1285e4e929f0c35f08120d547e380d502ee022402d93e104ce0db47c453e188fe4f82a5ecfc708fe0354044805b0ede1f5437180b504ce4eb67c4938b1e5905e61b182e706be3f4406a808900b64b9411a8f5f035206dc7a3803700ea1b2c3f286b3002205e49d654a786aa128c7dd8409017a030423f80d502ee022402d81910e6e3dd413893e1816a1b7c37087e50fce1e0439384b508a610dc22a845904563eb475b823727c11cde02d92e5046a3d7c0db8275297a3d1a1aac73706aa031c05f8531032605dc04494a725de113423284c7098a53947d78fa308223ef27d7c40b080a3ebaa6cc0d3019a3aa2a5ac5310326022402d94cd283a3da40668033091a53b2a53c28705160a04132805b1ede3dfc7ab80d3035e18a47e494a71f664ac47d28039082201d436587e50e4a) (ReplayFast.packedGroup 6 0x50fe7df93c51de909b60c8808904d950d69dc833d0cba19449fc8fbf00d24f147a083051dea0bac44b53f980b6538a9dcc4a1094a3efa018c17504e202240c8805b016a1b843f3877b0e4e1c04018939f9ea23f127f4c05b1f63001403a4f51865a09c40c88089296100c60ba832d1ea23ec40188fcb051650dc31b403180620a2c7f04fb182ea09c4044819100b602d437187d50e3a3ec47ab93c90b963f227d8c17504e202240c8805b016a1b8c3ea876f0dc21f9c39387010dbe1f943c0832d016610f47d88f490ae214141ef840b1fb93d460ba82710112064402d80b50dbe1f943c0832d01663fa413e80311f961294a1b856d1f8215cca50403182ea09c4044819100b602d437187d50ede1b843f387270e021b7c3f287810d960cb4059843d1ea2102476f83df08a610dc22c8505006223a41158571046e02f425280a51d753fa61e780b30cb219447f48fcb094a4d7e14094349fd305d413880890322016c05a86e30faa1dbc37087e70e4e1c0436f87e50f020cb4059843d1f623d441408fe09f63016c2048edf07be10dc282822d0ae206bc2528f629ea3016c7a485710a0a0f942e2862b1fc13d2624b84a51fa93b7e02d840907be52042594175832202cc0448175085e0254977849d089a1144229802d070e3b7c79e94e7046a08cc13d82371e924d9c7be8fa3090a00e4a0493f9273d3d26977848f09023ec4a678f490072516c04e4f3d885e50742408f71255e3c6276fc49d0ae2141404a8451070e0df4010802d25de0cf402d8f7325ca539c11a8fa104f602d436f86e30fca1f54365876f1e923b7c79e8f529dbf016c1ef83e5080a173c7a8417581664ee40ba848509163f04751d2af1e4905d60ba828fa8ba3dca0bad3b904f2064405993ad02ea3a8c059819101123d74049827900b602d436f87e50e623fa40618f3d278a3e14147949b04650a3e37187d50e3a1b7c3f286cb00b600b40d481b703ea07cc2e282eb26be3b7c1ff828e9e7b024c37187d50e3a1b7c3f287310d9609e402d8f7d273e08dc1198029035206dc0f98f3d05ce0baca3f8ee9029a050a9cfc27905313fa604986a10d3e08c411a8237003e06dc1318fe9094215b406494db01b6163a7f4c6df0fca1cc413c82991ef93a8e04982790112064402d80b50dc61f5438e876f0dbe1f9436583cf1d463d5c9fd81f503f206a4007800305ce0bac11a83e500e23bac0618505273d3a8e0448f5d0706024c02d80b50dc61f543b785cf07ca14142b880c7046a06a49bb41758126022402d80b5016609ec761824f046208d411b801f035205d47a08ea31f653d0634f84a10ada032407580e70b1d3a8e37087e70d6e1b7c3f286d70112016c79e8ead006e3fa20bac08900b602d437087e70d6e3a8c01b88dd1eae0e0c0ba48dd80b62372751c6e10fce1adc044805b1e823a8c1c1803302e94eb613c80890322016c05a86e30faa1dbc7b78f4b287e3dac9e284a1275a3b8aa1fc05b0706173c1f294a70a0a3dc49ecc4970ae14ee605986211fc14eb62b880f305d61414a08476b8dc61f5438e86df0fca1b2c7bc809325ca3d8c19e8fa100b651f413d81ab28fe08d40f9814d003e00a417382eb02863bd2310c1910112016c252856d0ae64eb4a2e828b28f23dac9b986211eee1dac3b7840b0fca1f543c086e30972537c05a53ad894a09cc9d2c6bb1ee54dd61759380a6e73eb47d98f6b08fe53747da4fad879e121c2408f6f29ba3f027a3c26b04ea3d3235dc28729b618da310c4a50ae2141402d82f907060f942e2862b050e3dca17cc3cf1ede5374a6b4273894a15c4282856d0322022434f86590ca20a44140862b0c5a179c03493c50b1e039c06480931ede3d2ca658ee304ea11fc136c0f305d65042059c0b304da3d1c9778fbb26ea1aec3108f9d04e64dcc9d242739fce0be4139848f0112016c0d788dd8b9e4dda310c6bb0112064419686208d77033406a94d08c433f9c13992ef1f76123c04a805b016a1b7c3f286d70c423e249a08fd126f6124c35d8eb68c434bbc7d68fe71f76123c139805b016a1b7c3f286cb0dc61f543b7871d11ba09f431048dd9fce09cc7dd848f00b619643288f5f0bd606bc2e781fb11ba0f841f182e705d600142828ef100e64e7e0a68148a6eb02cc1368fe71e8e4bbc7dd848f012a02247ba92e51ebe09dc2e793ad26ea3e740c8939ea75b09b47ba8f4701a653a413d8f88a73f3eb497793d91f753eb69778fbb080a10247d692a91fa13d1e059826d1fce022432c86511f8e3d1c06580d3019a03547968f891d6e3f449c5808f1f3a093c7ba8609065a23949cf827d019212547dd85e11fca171c67e539f81a63e240668eb7049e3dd40578fe71ebe06bc11687290faa1c749cf85c91fc94e7e057805b27914e5e2f5938f8b9e33f2127c27b049d3d1e1368fc71e8e4e3c7ce42f99ebe0be4318538f81663be4318537580b6024c972828526ea3d7c11a836306be08dc13b81a905ce0d940f987190fca1cc414a93ac9e8f02cc1368fe70916022402d819104f202d437087e70e021c9c3bd8f4728ba531c7ba4f47816609b47f3848b0112064402d8279016a1b843f387271ebe3d1c7ba8609065a06bc1164f4784da02cc7f3848b0112064402d8279016a4e3c7c4809304f24efc11b8233036e09147a3538f81261b843f386b70dbe)))) (q (q (ReplayFast.packedGroup 6 0x1cde0c8847d018e0304044849f09463ecc7a98275016a1b7c37087e50fce1b5c38087270ef6114421f8005087a159e7b5824f04623ab411b809c88a309d405e80c10112114c22a84591f463ab4127804f1ed6522c05242f98062022402d86590ca20f3c240840905f23d447d085eb08a23e747a78fe10326173c05a8e4f0dbe1b8c3f287d50f021dbc25c854d0db911461e782f91ea23e842048481006202240b6805b032202d437086e30dca1f9c3ea87c70e021dbc3d286dd0a0a1cdc07388dd012a1144010802b019209ec2b3815f0289237637187d50ede1b843f3877b0ca20f3c32c85eb090200c404488dd29ca3f849fd85cf087e3b1622284591d3b3d2c1278ea491bb0e0c1ee8fc71f961aac7274737890210241e78f510dc61f543b786df0fca1e047998737012a11343bac45309691cde240873729ca173c78b473787063c9236ec3cf07be0f8c1be838302ea4fec7e542f9881212041e780310112016c32c865105f23e747a781930dba3f847d085eb0b9e02d472786df0dc61f943ea87810ede12e42a683e28dbb1204018808900b6127c7c983830dba529c2e58f9e8dbb1db43b787e70faa1dec371843f016a116413784a79d56093c7b342f9881212041e784a90522022402d819105f23e8425380b50dbe1b8437187e50fce1f5436587810e021dbc3ba85050e6e237436e814d02ae01cc002803529ca3b642e78ec48dbb031406081450dba00ac2b98f6891bb0314018805b285205140a6815b00e600dc74e47378112064402d80b50dca1f1c3d286e10fce1c0406380c1006205b42b394d30e6e08d428581a911ba3b823bac6e30faa1dbc37087e70e021b7c3f287810d96064405e80c108121204018808900b60f7c1f1837d000a0034227807302fa114c0a6832d09661dac2b985cf03423c5a17cc1910902022402d82f9016a09d47ae42f985f23bcc0c880c5081212041e784a90062016c03586df0fca1b2c3c084b90ae61b740a68073085600046568da10a9a50c236ec0bd06f2069a17cc49f0322031c06084090902022402d93af016a09c413a82f91e960e0c127823107be3a9411b877508b21b74a5e53af80b61b8437187e70faa1c043b793af07bd3bce0c884810112016c77980b504ea3c5a779c49f018a102424083cf095200c402d806b0dc21b8c3f387d50e021dbc9d783df29ca1414779942902960514215830f195a36841a28d0c9de73bcc2e58f5f0a163b82779cfe50a163bcaa14c191018e0304044802901da08d40be832d1e314ebe0c88031011200341c1817d065a0be2018d3af291e3be401853af80623f16a148fe0806300c47cc4fbd816a4ebc09b4fb1816a1b7c37187e50faa1b2c3b78fb107bd10967ca92af1e3d02ce059837d07063f140bac09508a102ce24785710a0a016c1f285cf1eb900c6059865d0ca20cf401880cb01a6033406a939726be0cb4a1a808f02ea0d54a1f9409084a4abc7928f231e2e01a49e28fbd060a3b7479993f385d6182460c442586aa0cf42a1865d0ca23ed47e093f328ea3d64034830505d63ef460c86091fa90d5624b84a11f6905d60598031019a0354a1a808f01a64e5c9af832d019601ac32c8651079e0d54a1f8f5102ea533c2f5937b089a3d6423485cf1f5e1094659543f80ce09f40644355816612741aa54359d624abc7504175879e19643288f510bd605d49578f251e663c5c304938e82eb3f047ea860902e94e5e78d92af1f014d7e95d92af1e32093c75052bb9d62093c7b84fa79ef2093c75d4f518cb219449af43558062035406680d3016202cc02d84971e923f047c08eb10706093c7b883550fce1db47a892bb07c13d4606a88e588163f4a1aac7010e4e1dec7a84175879e196432893971eb100c6059817504e20cb401892ef093a15b447283551f9e50d4392c4a90c6d0d5604a80b3093a11441c392ef1f4602247a99435035e00e402d840f00ea1b2c3f2872506a93bb6308822691cb23940598031093a15b40ba848f090250fc38c828b1f9e1ad431b4719812a1274228838706fa00ac010856d089a131c138808900b63d647d381af0072101403a86cb0fca1acc38c801126de03c407982e71da23bb40ad8142a87f02cc7ea9439a55e3cca7e7c09508a20e1c010844d04fa1b9c06480dd25792396018809501661274228838725de0df42b8850502ea09c4044819100b602d437187d50ede3ee402d8faf07bd00c60188fc488630a2ca3c4031816605d401884b708fa15b4196848b08fe10c421d8cc311ca3f3c2638fd49f9f0a2ca6a8291273d239647488e508fa0cf432e86511f9e3ef49d1943f1ec64f14175830518313f3e19e86a10cba1944a1a93c5060a156c652837b255e3f3aa1acfb5255e3c8a9cfc4c70c6d3ef632c8651050218ac7a085e6896f121c7e2403182ea09c40c8808900b602d437087e70e021c9c3bd939f006205d413880890322016c05a86df0fca1e0405993b90ae214147f08fbd1eba12dc1368fb3278a3baa7dec56d0ae60a2c3158fbd287251ca7dec27d05225354a3c84b908263ef225bc0b3277215b42b985710a0a05d413880890322016c05a86e30faa1c7437087e70e4e1b7c3f28781065a0cf42a186a11eba06bc116843704da50fca1a84b728ea4abc263837b198e325c1a5936ea8eb4fcc776544380b65382a1ac2812869) (ReplayFast.packedGroup 6 0xd5429685670dba1dac39b84508ed73e5424a8f908e6f0cb43558ce88dbb14b47ea84951f7d159e7b884951ed514b624c84a31f6912e62c7856c88a33eec7ba8fe725de0cb4a4b8fc6889b11644a0443d99d2337c2a68cd4816706440c98f9c8003083c77c8000801b09bc9b74001806200040068f9501d602cc23e862d289a10f4a4e40b3800200340598445884a3e72059c001001a3e540758f4f0062022402d8193016618b47d08fe1016a1b843f387270ef610f47c8806925de3e4c22280c904f63d9c0d79494888b024ca48898c887b3f847a786590ca20f3c2e785eb1306261c7268ce3019209ec7b382a104422d12059c001001a3e547a7808900b6124c24a84991f263e447d08fe10706173c05a86e30faa1dbc1f0840b1f3d003600080310cba1944059847d087a00342228fb925de4f1418294c31fc250541758c770c3e31ca222c47d0ada00c40b683cf091e4e8c7ea8095089a1b9c95484c304f63ebca328cac887b11f421e93691fce123c24594ad1f4510f623e8f5125de18b47e884891f8102ce7ae843d000211140c8808900b600c40068fa1016a1b8c3ea876f1fc202cc2b885050a8609b4a3a92af1f724f1476e44458062196432880c1018e125c25084a5093a3d241aa8f591f8217ac2e78e4d19c6393c3048345275a35341558230887b0644000803101121114228843d1ebe3d647b186ab01d633a44ca899901920cb4a31443d8322022402d8001088a11447d080b5006212e41e792ef087a14b41968ce528ee33a2296c0690a5a110e7e88f7501d6110a296c06900621aac4cc852d019209ec7b9452d81d6039c793443d8322022402d80b50dc21f9c3bd87270e0200c47ea876b26ce03ac19681af087a10fc46a822708a6026c11b80a71d7512e67d080310cb219442f58fa30972173c4c18ce31c9e0cb43558f611ee912e637087e70e4e00c4044876b065a06bc7768ce488a33d4414080690c5a4ebc7ac8f7104ea06bc9fc444583220004018808900b6030406384451f4202d436f87e50d961c4c22888dd092a3f447ea86ab19d20cb47b892bb1d8608d411880331e86006401481a9046e51fc0e8814d05a204340908ed088a3196432883cf0bd63d740c8808900b602d437187d50e3a031c060803108a2173c6718e4f065a0d4c3558f75279607ea228c1910112016c05a80311fce3f543b584930a5a0cb43038ce4888b0644000808900b6127c24c84a31f823d647da838304ea02d437187d50ede0be447283e085f3172c7e9400180023e62039c7e70ef5000617c8031000211f4240848508fe00349b3400183220be425480310112016c34f80010ae215b4282800d1f4202d437087e70e021c9c3bd80731fc23d7403492ef278a09b4a64858f275a039c221c09304f60322039c5710a0a00c400680890322016c05a86e30faa1dbc0398fb884e70254226407380b6102436e400d9ea20a0403492ef1e8209cc002c32d11a900060c882f90062022402d84a1094a12747d080b50dbe1b8437187e50fce1f543c0877b0ede00047a98f571ec60e0c7628ede800302240c8805b016a1b843f3877b0e4e1b7c3f286d7093a128406380c10062000420493b91f661144221843f0c1200142b340018112064402d80b50dc21f9c3bd87270dbe1f943658651094a196425085eb093a031401880011f6611447f4843e800302240c8805b016a1b8c3ea876f0dc21f9c38086df0fca1b2c0188445065a05f467180ed001a000407985cf07be01cca7a8ef4888b02240c8805b016a51443b542f98062022402d82f90e6e12e42228f9d1e9e3e440c9806925de3e4c7708fa11fc202d436f86e10fca1f9c365877b1ed20df40078fe907fe3bca770c2810c564ebc2e28f9f1ece104c137931e8973120c23f93bc888b1cdc17c803109723e847d18069088a3d7c7b186ab19d226641968f4b1e2e09ec2b1c0e70191111697780890322016c05a86e10fce1dec0188ee11e66158c1968ce9088a3f822b1c6e50f8e1e9437087e70ef6064401880890ac61daa799c3ff00d202240c8805b06fa003c779d4e107ed3b8697786e10fce1dec38086df0fca1b2c0c880310112016c7708fc9065a33a40be800100e605347998445888a3bca799ced91e653f260348f611ee53b660738ed89f473eec7df86ab19d226541968f6b1ec309ec9d744b9832200c4044805b1ea20a04315806925de17149d78fa31f923d7c7b08f4b082609c419680b519d232b436f83ef0fca33543c0854d09713f260c880310112016c13a80b50dc21f9c3bd931f08263f247bb843f08b20cb475c88d501ba032298fc05b016a1b7c3f286cb00ea000c9bb4fa38322022402d80051f463d842098f4b263e09c405a53af812608c4156c2ad01914c7e02d86df0fca1b2c3c08073097205342b98f1701ce06827d1c00f0322022402d827526ed1cde17c80310112016c06080c708fa1cdc7ce8f9103264bbc2518f931f423f8405a86df0dc21f943f386d70e4e1dec7b48005001e3e8ca4a8f669f47093c1188eab046e116404e4f69888a10fc7b38459049e3aaa779c6ab1f8d158e254869f1de61aac2b184af087e376ca0e824f08ed3bce7e38f75087e093c22c8eb68e6f0be402d80310e6e4c7a770c6df0fca1b2c7f44ed986f2067a46ec0c7018200c47dd8fbf0d5633a4196948d1ed5)) (q (ReplayFast.packedGroup 6 0x4e3c74540058d6a019400082810dba039c0058f5101924f1410c8e7b00024adc0028e868017000431084a500020f7c00582191d2d0f7e00082191d1d002e25193cd08fa1b7435a82f92742002c3f386e10eda02d410c853109464f34252847d0c5a000434f8e871d223a2c196838319d20f7c2c38cde87bf15341ef400b8a62128c252847d0182039c316869f0ef61b9c0ae800b1f2a3e441c1843f08a611647558043014a0a9c2c381a68017129439387010a620cb4005861119c91b9e39380011d023a1c0d7832d0c0e08b236ecef70d6a1b747a893c51e5a1b9c2988f248dcf1b9c1968f1e8dcf0a04032800111aa03240718e948dbb18b435a84a509463c7c7928f2d065a1a7c2c586510cb614c4292843c87bf12c41ef46bb800239f235ac00104323a0a312c0e3053e4f7217cc2f904e209bc7a742f985f23d9a310c2191cf5002e113800b035e05f47ab85311ebd187e000856784323a1a296c4a51ea1110e2218ef4896f133431b44a79dfa181c0bf44518a5615c2222c2eb26dd00069b880011e19110e3048ee2884b3de42e78f4a85f309d47a5427da7221b2a0bcc19503323bc40c08f0e806302d49a386de80030004069803102f23c6c318828d271105e677c803180020354069803102f209f417c93970ed63e2217cc20f04fa00c400080d3019a03540bc82f9019610947558fe1011e4dec7c98609131210c424a843288633d3c7f086590ca217ac7c885cf1c99109613e821d0062000406980cd01aa05e417c832d19ca10941e792ef08621cdc3048ea308a110c621292ef006209f4196817919ca181c7e54425806209f4196817919d2339432c86510bd6338c30d83559ec618947df427d8062000406980d502f209f4a6c93971ef63e347b2808f1f124b943558f4d06aa4f0c72743558002034c13e817929b2023c7b292e50cb219442f1427d8062000406980cd01aa05e417c86590ca23e9c9af84a7084a019ca2e827d1eea1b9c2b3849506aa3ddc2f085c72931109600080cd1d3a03549af81791f4e00c4065842508623e8c03484430d562664219c2a3019110c632c8651079e173c2f589831c9e1aac22144258062000406980cd01aa05e417c86590ca212542f588dd0b9e393c21286ab08163f92212c4bf1b390be632c86511f023e547ea92bb065a1cdc6728ce91fa2182430d8fc119c64bbc24e86dd0bd505e600080d302f218b47c241a982be067a0bcc00101aa033406980cb00623e047ca8eb125760a04196808f11a2032410784a30a5a19643288f5905f2179c6714001800218c40d481790062109421893690c4210cc1968ce519d2187ca1c8fe6886705e4218944d1fc24bbc2478fb8886310940bc847d168a1114033843105161ad42198f91090e3e4a219c47d0d6a00c4196943719ca235421980c9099632ea222c1790ede12dca4f8444896f12dc5a2800100621a8432e86510d764abc1bd86e3060a4f1479146bb9fb200c4000876f02f211f421286bb168a12dc1968a29043a1a84a04937b0476097c5714a29884a0cb40188ce902f2154466f855d19aa1224a09854311a2000435094f31d5a304437182eb06f6067418c946b14522e140a1810d01ea3b3a756c69f0cba1944182813f061a1c660cf8588896f2d1435d842502f21dbc246844502f21234243876f000200c41968ead0e3212da756c21d0d423f1c9bd825f1d6e1cc611d8ae28d7705e423e876f00023e0435d828b29aa1ad42438f7e8d7700047bd876f1f0210940bc80310d42197432886bb1efa4f042448f89255e4f141bd83050dc751c4a4346bb82f21dbc0008487091a3dfc38c8f88884b05e421293690c423f84247848b277a4abca37462182f21dbc7ea848f09163ee49778fc0884b05e400084251ece1aeca0e842f091218847ba46bb891a3eb479e8f74884b11f435d4179800218c40bc81a98c323f120bcc6e30ede1094044805b1da200040d4945d294a02d437087e70e4e1c04145873102f23e5424c862b086217147c894af1f3d05e61458067000200c4044832d11aa05f40058227047618dc24c86b50c560324a1b85c501be3ae421881791d591cc6145945d1ee2126431584310b8a3daca578f76835306a4371c0010c6106a63b784250002022402d81a91d7651ec05a86df0fca1b2c76f86e31f223d3c0d7944325623e3ca2c8f9e8dc7022402d80b50dc21f9c39387011da200c41968ce911aa05f40058227046e08ec11c8ee100b602d437187d50e3a1b7c3f2873128913b7e3b784250112016c0008ebb28f602d437187d50e3a1b7c3f287311da200c47ac8f9526de0b9ca38829a9d771dbc21281a90a5a00049d244258322109405941a983523aec000947b1da200c4044805b016a1b843f387010e4e3b7c7a7832d11aa05f40058227046e08ec11c8ee19d4a4fc479a4edf8dc61f5438e86df0fca1cc402d936f27920b9c2e5829b28e23e7a75dc00128f61dbc044805b1eb23e540d7819105f24dda0d4c3cf035253747b941a99da21dbc7ac8f711f2a09d40498287046a08c40c881a9046e3aea768c0011f093b1619682eb18213aee044805b016a1b8c3ea871d00624db4a4481f2968b000431b48e58d56173c727476f80021c923b5cf7b0e6e3e3214ec6cf0faa1cd414e46dd9fa23f047e7856c8acf3de47b38f710d5603ac4cc80c886ab) (q (ReplayFast.packedGroup 6 0x1249554005800a3e62113c2870c55071e11c8ae28017035c9df4005800a002c318417980be07d2005c0050d42002c0498287046208d400f81b704c6071c06d8178838f001400586a101260a1c1188235036e098c00f86bb01b205e606484990c6d002e0028f470322022400086a100163a3c7ab8f6f00be06bc1968f2508623dbc7bf80011d1e1a8434f825f1d5e08ec0678ae3044e2bbc39387e70dc202d42ac8fc7255e3f0423b848115ba3ecc255846115b610747d2400b800a1a840bc800b255e03a47b98f85049e023c1368063008605a40e3426d81d24abc0028f470112000474083df256e017c0d786e702be1f9c38d875304da4fd4371426d80ca023c196819101120004324865906ca0d5c17381430052005c076817d0e0a1f1c3958227046e08e40528e7f08da0c642de81ea849f0cb40028f4703220224350825f04da093c11d80cf15c620dc575853108763d7c05a81af0e5909b600092b70e6239da0e3c083042e096c26280a480173c5c350800506f605e424c8f470112017c136856d0ae2071c06f8f73065a06bc226845100160e5c13d843d0526089c39487d50e3a07cc1a5842515dd0e5e32e8651090e10ec1cb8f2288a3000474a444d800a3c6a21ecca5086e131c64b4397994a4f14182855a84f706bc196805f0322022413d400b8086018c047865d0cb2194432d86e3060a050409f93c525560e5c10b800a838f017c0c880890d42097c78c832d035e3c6c0e38ea10476033c57582270876507a1aac6e5016909b600286bb06aa3c64196826d00861a841bd86490cba196432886e3060a058495582170b823c8478a8f310b6a33821aac6a104be3c641968f1b038e09b62988f2c838f2b8c11d8ea082f3001435081c702f23d2c196826d06aa10c6212843c86ab3d347a58f590d421a7c12f84771d4a116411d8adc84db3c5c0bcc005038e05e41aa826d086210f607093dc88631a84212c21704b509b625285710a0a15b42b98f470d421a7c12f84771ee60cb41368f811d6208ec5758ae3086e2b72136ceb508fe0cb4070805f00c6064404480d108b202d41368add0dbe08ec11f87e51dca3ce43c0815d008e12cc1ff808286ab017c7a3819106aa109419681af087a3f4423f8430887b0d54021808f01c2018c350869f0ca2196c2988169042e020c12d80a508e610742928587087910c607080891f12035c13dc27b01691096021808f01c2018c7a3819101121a847b28f751ee2035c24480b50dbe05a410b87e50106096c3c083ff0eea02921aac6a10d3e097c23b8355065a093c2128f811fa208ec2988ae2849f1a8412f8ea91d6e14c41278ae2884b116456e8cbb047614c47c443558d42097c7b28ea71eea3dc429884591636093e10b93fe82f300140e38f4702f2036402f819101123c6419681af049e09ee37087e70e4e089c11b93dc849f3c9c23f80b501ae3c6a0bcc0050d3e11dc0bc86a104be3c641968f2d0a6232ec571809b1d41071e7a38191011200047408e911d063a1402f80d708fe0cb40d780b50dc21f9c3938227046e08ec11c8e771cfe023c02686bb01b602820bcc4a50971002e0e3802e800b00140008620800b187c0058005012609ec11a801f02f218bc0bdc0eb092a03220bcc0890322002c9d193cd000a024c13d8235003e08c411b824f1d8605ec0bc80eb05f3125c064417b8016086432886590bd600047408e9b1d164adc4728e9680170004310800502f6128c000800b0acd05ee049827b046a007c9d7400b8112002c3168005012609ec1188237049e3b0c10e93cd26e605e610c80011d1e00047408e911cfe39dc13a803d08b20344059d3e30139001632c8651000a002ca1d8191031e02cc7c98f4f1ece3f8477393c50c1217ac7c884310b9e05ec67e400b85f23c040ca817900163b6a17cc191031e02cc773800ba78a14b2002c001000a002ca1d842506aa159c32e8651060a0be4196844d1eae3bac7e5805f035e03cc1758c1d18321aac30d8fc703f612842b887210a0a1e9c3798138889b19743288305065a086422643558002159c328800b0cb217ac212943b0cba0014182832d06aa3d5c7758fcb27f60bac60b4355884a002ca1d865d0ca2001418283548887194432d845086ab0cb425383550ca219642f584431ec618242ad83791949110e1758ee91dea110c9c744a7865a0d5478b82eb1db90d5632886590bd6306460b860906a911360008e811cf24fcc74d4425801650ec32e8651000a0c1417c80011d063d9c7b78f4b1dc63de402f80f305d610941e7844d094215c428281390de21f1c38f82151e6e06ac0f9444d9eea3bfc3558c76884b3de432c86511ed617ac21285ff1911002e00584a71e11002e31682810cba194400283050d3e002c35a8069079e128c2268f410ada163c7cc832d112e23dc1a583791191113631682810cba1944182869f07be038c064808f08ee1b747c994c11f2a113475546dd865a225c46a88e9119a531421b82eb1ead1ad6296821907bf1974328830500023a0473c8e87256e3b12005c62d05021974328830500021a7c7418f671ede3d2c771806301c60bac00584a30192023c45e88a908ee10dc44f400b9dc6194432d852d1ed614bc7ba850b0a62317a002c0052876001435a8219000219643288e811d0e3a3c74d832d0c12339495b93c50bd6) (ReplayFast.packedGroup 6 0x1940a4414b80ca052a041c0630105028e04780a28143023c05040a7811e029a0a3c065028d051603281448b8719a42e145c18cd21702281c66b0a0513fe33584fe89f719ac27d45018cd614021fcc06907f10fee03483fa87eb01a41fa46df885e0f7a36ec685261d1b3e1c692d88d7f019c94946b580023a5a34ec0011d1d159e0008e8a8a5b0004744435780023a1214ac0011d0109660008e7882c7000473d414380023a6205ac28d286500ee92881630076096405a918d21520d5c8de810780ca1a7205ac0b522ea46d4913808904d60cb40d7822d0e4e1f9c399901901a642f411d8298816b489c222826b00ca022c05a90df2302404c840803500be06bc069823b04521ca439387d50fce1b3c38e87330b7a4dbc14a814d020e0d240a1802b0a5902d622280650ace02d434ec15f028502d6135808b065a06bc11687270fce1b8439487d50e3a1b3c35c805f032200ac076864901a602d49e4847d0b8a1a740c18035002201d41ed83ff07ee42da34ec5c508fa41cc019801100ea0f6c1ff83f7222d192680081831fe9159e84c818321ed11160328157270909660b18259231a484c8de806502be050c00b80f5088909660b1856704b246e2310c0f50c3f01940a1425982be3db40328143002e09622b3c03b02c6159c31091b522ea019430f815b21d518868da917500ca187c9c290ea8c3f09ac04581af065a08b439387e70dc21ca43ea871d0d9e1ae40c8805f01e240640698035016a4f24008807508fa17141be83d307fe0fdc8e3456782c6057c2b345bd81a64ff22b3c0650286005c07a84451e0e0962296c1af00be022c39487270faa1f9c35c86cf0e3a1b840088075279202d41e983ff0b8a11f41fb919c84b3036c04780a1033e096419b825a888b036c047832d014602840d0819f0a7e0cdc354866d0cd63b341fecf031715096606d808f014602840d08257254900ee0b1803b231a09648548357237a01940ae814286af03d40c1910684b30ff48de403b82c60d5c12c9187007646e20fac33904b500ee0c8808904d60194070815d0286005c07680f501060ff485091010076033c070821723ba48a40d582430a5a017c14a936d0e6a1f5435c87170e3a00440ea81f507b616d490f841d24391096343869c84b30964212844522e9156607a8555a116060c8754445835e111411d8239042e424a222c16104d6022c196822d0e521f5438b908b0306111402290ea888b422c0c190eb01ea048416882e3236200f40e84425888a06bc045826b042e45ec11c8425045111160d7808b04d60cb411680d9035e4f7411b84258e4e1f9c39987290faa1c7402180d900be09ac0328161010607d421280d72396473c20f85cb238d1096135829884b306bc045826b00ca03840ae814301ea0ff412c9081019e08ec11487270fce1ccc2aa425982ba06bc045826b065a08b439392cf0fce1ccc1b2821706ea0c6412c8425047608e48494425852a27ac55480cf021a41ca1fec0e1259e4f7419b842486af46048da806502ba050c011801701ea43dc1ab818321310d5e0708f55259e4b0c9ee80a3066e4a920b1c3fd02c647fc9199219232647040448357215e09a404481af047608a439387e70e66159a1abc0e104d2018c021821702d20d5c8f2808324aa035c11c924f27da107c2e5924a86af06bc1348217280a47920b1c163231a47ec9099145011206441968275035e0bac11687290e4e1f543f386ef0ea612ac1ab814d06ca50848de416384d611140b185592282428417585bd042e47722dec0cf00be06ac12192e703e51566135808b035e15648959079065a08b439387e70e6608ec2b3c0cf0531156617581af0116017c1358559210208ec9cd455985d606bc045805f04d60cb42b3416384d647e48c0909901160cb4067823b04561c9c3f38733030646d487b80e102c6155614a852d86ca067a222d207244e09ac222912b05d606bc045805f26de1c743ea8729045208e410b917a888b06bc045805f04d60cb411687290e4e1f543f3871d0e6614b406b8445035e017c02180d904d6018c8ad913302d2020c8b0841f03ea172c8aa452d84d60364a4d93dc8957064402f82eb28ad0ff6255925080f3017c03c83fd0d9617143f293d280f301c403c803907fe521492244ab8956481a25cc4b9282204e42ac86f3094e0d6225cc5570aaa51b41ac44ab895612e4175915c897309d402f85bd202646348c3912b01a6022c0d7819526de4e048ba871d029e1f5486f872926d608dc11444ab8a5a12e490382eb095644aa25cc52d097214b42de92068bff01a41fe45bd84ea017c0449227065a06bc2b3c22d0e521f5438e936e8a5b47fc9199193243241248578269011206bc069823b280512e68c0918d2102461c02f8275010e08ec9f544ab811209d417591452012450483c80d3065a06bc11d94010459129e3d38758889b09d402f819106ae4dbc38e87d50ea910c63ad877e87bf3be40024397898a11ca149c7e50dfd0a3e00886bf0e41071e01583ca800b4dc40008005038e084473d41c7800a00041cb800504220a3c19683df05260014a2e84310416000474286a11cfe096c0e3443d80ce0bfc0a1443180024afc31b428f851e00121efc20f00090e5e1088e868527001410886ba84f70fbc295426d880e4f5a127d41f045900160028f0c8463))))) (q (q (q (ReplayFast.packedGroup 6 0x93c0eb807886a312842ff41d783ae1b2c9c9800d05ce51a20ebd47f042647b203cc24f240e00ec03c919303ae0e8c1ea83510d950f566ce90808747093c03c803b240e075c840826f035e0f54114823f042645ea1a8c26f035e4e4ca0c800d06a208b20ebc0dd04de06bc99a917b0f2e51fc11b86cd014e028437386ef08a6012c02790df2332075c8d3437386e61aa20ebc0370b6a10440eb8115074501e61279207007601e406e80e7238239dc13781af065a0f54116455980a203d417183d982b60482129c379035101e6127920704de06bc01d80790322094c857803307b1094e0c88e7704de06bc129936b221600d41ecc0710d9650640b7822c80f300ec903824f07b209bc0d7807907aa08b419690af006601c43659393001a0b9c0c1910b088a47021eac26f0116017c39493e9282e506ca30807129064f9c23e803900660ffc1ea85c521661f4485b40798076481c12783d90ab209bc129807923810f6e992836680f3023c032826f035e022c02f936b221603c401a80710d964e4c3a986b327ce11f41be83db0192492c140807924ae148424892528ab309bc0d7808b00be0cb4116872927d24cd4a0b941b28c251fc038948327ce11f401c83ff07aa17148f387d123d10f6613781af07b2452c196822d0e52505ca3f8071227200cc2ac43d984de18949c082eb01e60f64324c21323c90f66137938105d606bc045805f006e51fc36586eb27261d4c359813727ce11f41be850507b217142ff924a8ab34cd483c4253846e094c3cb91e4849f481c01d824f0ab239f410c864920120db40d490188c931e0480c836d0fd219223c0c36d2032063c13f8781011e3a3434e827f08fa1ea4064905900261f2412a80a08f0309bc0d7808b00be4f6ca0d8780849f00ec1278e7d81c6039c80c424f8076093c2acc2192025093e903803b049e39f404b826f035e155480c91c1008a0cb4116872927621c5c25591330ab2056410a812123620b4401e823f03a139f604b826f035e08648248649065a08b439493b109560de48048157033d093e127920704de06bc045805f1cf241247fa832d0322023c116872927d24ec4a3084ab08fa402473dc065019139e610c803a8c4b06440c7914a849f481c01d824f203239dc140826f035e022c02f8e790c4a42bc8608555065a0114116872927d24ec4a3084ab091e41e485b8159083e020a73cc28104de06bc02f86251cf242ea73bc1912381093e01d828104de06bc045805f06f2069473b85831cf6412482f905d065a0644248824e9cf705a40cf4e77833e00ec140808b1cf639e431290491cee417a73dc16920b139e604590af218239de1968191090a093a726c0cd1b3b00cc0384ce3818e134a3bfc1ad04521dfc0ea4cdf89c21d1a66ac0f502952d1602a83c49453019405a49db851a4b2a4c4d3d107c5260e25083f491d349fc248927a91cb0ae419748dd892a0fd246ac2d30e761d7c1b348d1a70607ea466d2db002111be06f846f014522f63f286ca913f0e141e24837805a0f1a01dd2390076489a3d4c47d09021214829905f00d21ea23f6c3850bfd1fa60b2819e8fcf0b9ca0847e5835e4e4c3c0c1f3047b0b9c1ad403ba40e00ec069823d0f011f762a086a88fab505c03a47d389461f461c283f68f9b19b4333832a8f971af439c403ba39a00ec82d47c9a57206923e3c58303491f063d992b9034d1efe24a85fe8077508c01d47bb898a18da3d9c04d01b6095c05047b1801a4e0c37247a9851a03223c0c1af04ce1e023d3c0df08da02923d2c38507911e7e9e786d28f2f06b401b822927c201c23cac75106d11e361c583890cc91e163a187388f035004114477f8e2e1ca23bcc7330ae91dde07484d28077481c002803b05ce1ddc3bc92268ef70c340d34779a40e001401d925105ce06bc134800d0e364fa4116832d23451dde919918d242609c419681af045a1ca4a0d81f283f307e49e883e08973066425c40b3810e02ca3bac05f26ed1b0603086c08edf022ca2a476b89124f1a3b4c66725a105ee034817a8ecf021ca5e476580024ada3adc051258101d602d807480e3016c038407780b601da0f9c05f03e50276043809c8453022c114417d811205f21f0c06107c11106046844087cb01841f243e380c20f8a0fbc05f03ed07ee02f81fa83f3017c0fc413980ba04e209bc05d026d04d602e8134887f023421f422d811608b2115c08b045510963338424887b057c21e47598fba1f423aac7dd0f291d163ee87448df31f7437c470b8fd21c2a35cc7d50d711c5e3ea87168ea71f94a5546b38fca1aca3a8c7670ec91d063b387508e6f1d9c3a047118ece1c4237ec7670df91cce3d987b08e631ecc3cf472d8f661e5a395c7b30f191c9e3d987788e1f1ecc38747218f961eea38fc7cb0eed1af63f686bc8e3b1d6c3e047158eb61ea2382c75b0f091c063d387c88dff1e9c3df46f18f8e1e9235bc7e70d6d1bbe3f387688dcf1f9c38a46458fa6191235ec7cd0c89004635e80108d731ae400846b78d6e0042359c6b30021003602f800c8dcb03cc02e93948ab7156c4ed46e381264c12370c09325fd0b7602882dc8153023c05440a5811e02922dfc6690b7d0b9633682e488970254225444f812a113a103c067040d08d60498234845f024c1174233812608ca27ec66b09f90fde03483f68293) (ReplayFast.packedGroup 6 0x3b9625183fa808f011c04147eb8fd61f5a17ac06505e93b4622c845520e13aae7449298917322e429a42f580d2149a176c2ed0c7a0bd2751c40f22a53a8605d819e9d1b024c14280c89d17034c0384e8587021b3635b86cc9cf301747de49d380aa00ba4e6c59f13671a3433246d98db202724d0c4a107f51cc624d8730930b0acc3b0497186a64d624adc787253a1ab2459c57710af1ccc3f947f98a7a1aa2095c53d09f50496095801702490f36459895b079a26844c487110f6a1fe2410c3b125ed1fe642b89cd13a6109476e8970879b215c4e68089010e0f343d087111042062a1e6c3cd0ff202147428ed11d9d22ce4598e79079a0ed427d892b8cbe4bda398c38d07ed0f36398810513a602240468087079a26844c28eaf0f421c440c543cd92563a2c74683cd10ae273433386a91366196c27d895a9d1714f47454e8d879a24ac3538e8d0caa13ec7454e8d90ae4c3c4e643cd9d1a0f344ad83bb1cf10f3639881051d5626121e1c3c300360f32398c92b0e623a2e4d9895a9d07037c0524e81a61e194c2df48858f3a1e2c2764821822a043c4428321104126ce044808d1dd226143ce878b10ae273426c84ed07320e7c4d9890da5fa4bda398c731116715047464731930a274c27e84d509c23a2c4b8879d0e6219ec2ab87550fe614443588857139a24344108133062a22ca486c857139a274c18b8327121a22ca4e3c5490aed215e42b8e788a77155c29d494b89ae087c27648579d463a843ec879b1dca268474289c712963a0433488570d513a06044808d1d0626141dd8e8090af3a843ec874b10ad0cce1a283329d070224046865b0a023a0a772cea10fb21e6c7724ee9917a2612773c6190d593b964e98089011a3abc4c24ee387761402770c2af0c613b7e27084fe9dbb15342bb4edb876a140a768c4b7099a039c96685869d9f13342c74ecd856e3b161a582f08713197c2df92f700aa0e241e24ebb8a7a3ae627084fc91bf0eec2e0485791be215a486c34b12193ade2cd92f69d6b1a3c09f85289d630ed497b4eaf8a9214da745c089011a13547454ead810210b2755c089011a22f4754c4d91d4f4ccc3ce4ea58c860cd2751c1050112021c75087d90e16062a750d33913a53a76142835e9d371eb43d7821f0fb613bc31d86989d333a5416a4e978b3a166c0174e958c7a1a62748c6690d51237e044808b0672237a747c4c70c5d0ab615082ac9d1b271c4a54e8b8a722612744d32b06d13a1e2638586938f183c4e34e858112023429e8e83930a3a0645e895a9cff0aac1bd4e799cf226ca73ed40d0e11215e42b8611138d39e630689c69cef0aac31a48df91be22146cec2b9066908be14381b7045d2626044808703111d363a689838fb61a6245ec4d90a71002602f877327aa4de49ed800902f11fa604780db01911f9635384728fa3013c05147cd84e605d41c392bc8f931f340c787c88f9b1f348948197232d1f360ca8191033244ba3e3c0e90f8d1f260c98191229d1ec61c1840b04fb0f8413e807485f303a417c47a980ba142c3b592dd02711e5e37586d68ddf00e4069841100e9192691b840524690f5602180a287a7056c30f43918626052a1bfc19505d604d21bbc0f726c10dc61c28521130509fe9e786f284a74ae40d1400d801a4732116c03700e902ae0558483091a499a055d279090249aa01dc5d70bba1992006c03b015600320bdc5a30cc902be073819e81570de4073814d033d01e61c8838f0cc9003601d920700f2032c057800d1eda3dbc73c903b01aa03348dc9225214208b48c380ab04264772055d101006a023c0d580ab04fe05ec90f9229015b102c2e5807726fa05e2055c1ab243202ac129914081570bac255938303e5003603c80ad015e032c903803b07aa000406a80cd01563c1c8ba91a12102003486f822d80964dac237825506ee1f22006c08f006a003413f837102f61f948ce86cb00ee102c8d3400da3260034129912a801b0bac077800d270604d2055c07907aa033485e807907aa035405780cb240e00ec055822d06fe472c10991b1006e0f4a1bfc3710fd108b6055807907aa03540009207035e02bc065803b06fe4704196822d0e524ec438b84ab226603d40ad804b266a028409091b1046e0b4401b81d086ff06bc9b5823704aa08a439493b128360034173844506fe0de40b281a30f9a4ae21bfd24f0956456a055c07907aa481c01d80ab01aa02bc1bf90eb239600d41e9c27f06da473c1e9808f081605ec8e343d3917a01da1bfc0cb06fd0e8e3c683c486ff0dc40cf837104fe0c4c1ad40ab80f20f5406a9207035e02ac057805f06fe470487591cb065a03c401a822d0e52505ca0d86b906fa01dc9f383ff07a617143c091c686ff01e41ea920706fe00ea1bbc3770d510dfe0658253019602bc06a86ef01560e8c07880350f2e452c32481af015602b4057805f24aa1ea400d804f248a104403b86cb0dd64e4c359813727ce0dfc28285c50f7e492a3d4c0af01960284051823708da1dfc2da92448f2f06bc02f832d045a1ca4a0b93b128361ae403b84ab27ce0df41ff83d30b8a45543c0c49507ed0e8e88583a321a51bbe0d7924f065a08b439493b10956094c8ad43d587aa00ea312c4e109f50f5610c905a87470bac3d8407980f2489a127c1ab28fe4df40f941d7931207da03cd2070076)) (q (ReplayFast.packedGroup 6 0x17a4221908b21264224850c40b23a9424e1ff8405212642768358fa8a1270004354508b8bd23f54221909300d200041ff926f1f6e103c845925ea1273f5484980690b06472284cc26f27cd424e0349270a11f01a480c507d832a4dd2221cfd50bd201a4031907d20aa018c7d0844307fe3a4c830840120a2422e843908a8fd71fac471508b8b1e1aa4844c165003a004c1708120a10f008400984f9210b14fc1e2507d9faa41f47d04fe780ce3f9a840c243277d41f62c18063203541e60318e92888703140348065088541c6031906706ad41be33b906da7664c72835c021002619ac33483c8a0cf0314031802102ea1b7e36f869c9e873d0c0ff4fd988163f6282fc40b080a499282cd25f082249ca81dc7d90e764c7280cd26f082649ca7e7c46d014517a62f48fcf2019404e204911ea01b018c80141b3836606c435e4ffd8d7a1f5a7fac99b0c1a268a7eacfd500c63ed48314feb8b3216fa7f4c65f0ca614aa7f3c06304353f9600e801302451c9e39387e09fc309d49ba4fd99f6a4a1a7eacfd100d23f547e991c89fab102c7e891d51fa705947cf4fd18bd23f3e20591229f971cec16c45e980d244622f2c5e90ca617927e4c5411d713f1e8b9818321113f16321863d0a1d3b8e27085411dc53f0633886ac9f7f018c03490549cf3063c73c4fbd86820cba418c8310d353eee7fe8feb0306403213ec6c303fd000e007800304f93ee608884f491ab0adc46a4fa580d2018c83385cf20a93e8e7d18fa5261d3ed6062856c9f670cf41824faf80ce46da7d6c06900ca3e9e270852a9f4b0314343856e9f470c9405c8329034e474a7d0c06320c53e7e05c81a08fe71ac43bcc7790fe53e761a5932d1f330d9c7cac7510fe93e4e39d82d490e30724148821a900721c44014f9180d2019c2cc85e68fab04449a2400984d20022360c6c102f11e0e0d5827702f112ce25987d50f053e3e02180d901051df600d8021004e00b494b84fe8e03128c1fb4623870e112a220c4410c461c043be4f8d831e03cc09c4f8981b602820fdc26f03f53e16029842b078d3e06080851d02953dfe744869a9efb127c1ca844a9ef33de47bdc10d022a29b27bcca0d021e2f2a7bbc06500c606740b54803902a04544014871821e04344384f7580ca051401180c89ee74c540c44f6181363d827b8c6730d293dbe2708f6d8d1e19923dfc4290f7e10b27b5c68f0a513cde31d863d1e6d3da62cc92f69ecf1a3c2924f65859204641724f63805e4a5c27e8117033d0e9e1d383b9005d3d860c6931709e5071e00b81c69ebf0d2c1b44f5d809e02a27acc0cd006602ca7abc7910a213d5608793449ea7184442e4f4790ba18444ec4f418a7e3d1a322c6450e5613b2432c6171e8120e630c86ae906b07942df48318fb21cec0ff48099e462122400c3251e5a202441c8f19106a0c64418832310020afc4324f4f85aa3d0e39b87e30d313c8e307885a9073202478c8838912f078c12e4817856e043416a4809864a3cb440b8809112d09ee345827a90130c8c18c880910d222a615b8865821a206e16a87370fc64a6240bc31906463d0c12480b7004600540908f2306f20dbc1ba81a1102e206c7a988050ff319ac3fc481b80460054090808f02ee0cb440d906f0476441240bc36f06f2008c00a81210126024440b8865100e043486d81771151205e01180150242023c04980911eaa05dc7a7881b20da090c40b481b9036043443d4817902e43fc87882eb041643d27aad07f224e460c8c282eb048645f410591789e47008c19180150632048404780911e4e3d541918319004600540908f2704423c8a7aad07d047608fc8b7821322d53d4e047809120d608ec11f90dd042643627a8c35325453d3e0478093213a060c87e4f4d847e08e48534f4b8fb21ceca274f49a11e08ec8f04f47812a023c26384769e4f024c7938f47030643927a3c08f012642127a1c0bf012a0d8c0024f418c222532439c4d909dd205e7a090cd06de4342402c873100a045440b4873821e04344394f41a19e0cb48654f3d8d064c6279cc17713253cde2778f3585aa3cce39b878e9e63023c049825e9dff023c0498260849302fc124836300463bfc30f4f158a8614d2787c3391e293bfe0af8f0e84933bfc12480230c3e3cc419488c1067e2452798c0230c3e3bfc1938f2c9e330cdc78c4f2d811e024c4ec82af0c22217419b825e9e4f024c048916c8f63121c3d84f19811e024c78c4f25931a2136308884c9e4705dc4c64f219062184444448599392184442c4f19854e097a78ac1df04c13c3e0ad808f01223c3678d91709dff09240968eff1e1e22a415f8f0d067a3c1a786cf191e423c547864f21811e024c19690a30306440a78cc08f1e323c7e886818321613c6e8738183210d3c6604891949e2f4c343f84f0f8046041c7874f158046041a363c6c705e13c3e12481771e1b02448bb4f078cee0bc4780c6990d8f1b1c3f14eff80460f4a77bc5490a693bce3ac87f08493092477988ee84933bdc4348897056e008c30f812d0cee0c8c4648249264d3be63a2876106d13bde011831d0c3d3bd60c1908c8493232412488969de7008c194861e84930d2c47b41c58e76092416c41c3838607143324ef18f361eb42bb46b380be06ac3594e7981e639e2776c08d09121d4a775c51d071e17fa774c6790d5d) (q (ReplayFast.packedGroup 6 0x13d248dc009123542ce69990a18c1a34da845c60d1b2941c6040816aa0bf0aa431b4e059c0a1834704505997d218345f64f6fa67613ba7a6c009125e183449344b381aa12ca220c48b088125c633e89709e933d347a447a9832e1ea2789c0e721413c2633a908a89e300f42784f05a0be416277ec66b1edd14ee26d853a8edf09c43b7476b80c21daa77dcebb1f691f9e1a5932c8ecf037c0514765819a1d9a2f5c00125ad0a56044808d1e124bbc782808b1dfa517477d94e71e26196432885ea82c7007c0618235003a4d849d0806500c609640b180f300d2159c01080c502ea1a74243907100ce0a5413487650d6a15c4282818f000a4e24a0387e706c53c8e30b8f2288df012c23750b1843218ca857c089011636722f5c5cf0bd60f32362c6c5253542a6044808d09aa14e44bf4f679ece1112853c655261d428e07a801700560f247e483c6a1430de40d2509d8cc2179a849c0d300051b0606f80a68007000c36041fb835e07ea847c0510251422e26b85129e3f3c7c8ca4ef59dea45da844c53d09f9421633f86750cf639ca83ec0eb01ce163283cc57f25d141ae2bf9064a0332eb408a8d848aff15fc80c5043835609d40f943d581b20f52809c0d1090a02ca7fec5a1005d237633893650d591b861c288dc837b06f43704fd9838608d2745c0351d150f4e07a82f707a53f4e0da82069fa31b9c38d4f77809e0282776d2e3033d08f67fe86968013019411e80091dda102c8b34eed80ca018c80547f78db61c5c0ea46498a8214022f4c4d909d9060e99486ac801308f42f4823d030642847e8823d030600240a7858305ea192440c850b1fa5192600481051fa23ddc2c182f50ae608f40c1814f081603bc02c8fd3032e12342858eed0c921fdc48086f50e2a1a6c2b085650fc61d441b4836b06960d341a280d309713f4e11e840b250d192628586489fa300240c1814f047a3f447e985430a160bd432488189fa73f6411e4fd1847a3f447e98fd99fb2060a7e9c5430a160bd44b34fd1847a060c20584090d36218643087e09f6b019403488a39f6a149a430c7330af9192619489748307018c80d823d0bd219240318e9300ce40bc228823d00120ffc06280b90306134c7e8836f06ea412c7cf86a905d60c3c18d8541114604544304fd18172002411e8649030606927dfc7330ec5060e07780b900c6007400985730b06418c0cb848d0a163bb437a87150ac24d8480a81830a623fdc82d846701451926031823d001202e40a6901b1f7e41442009061033e04147cf85850a0619227dfc0632036053405c81a107fe018c80d8e9308a23f447df83750d513efe031814d203602e40cf4eed832e142c09b423da0d63efc0048069202648dc11e906b00123efc821806920324aa40a780d300d2019c02c92051fa649a413485bd06de1b2c3e39271032e3bb2821c06900ca455a7e7c0b900263f3a11ed06b1f7e0024034823d208519260ce8319100508f60348fb7202608f41b7837500d2018c2b380b9257206840a686491fa7034c034806700ca455c902924d06ff09a483e423da02601a4061806700ca19248ab9205029e03bc2de86cb0dd60dfc9268fd3233e08f4372501380d204141ff80c50172008400990132032416426983c5078e161427e865f042616fa821d25f081e49ba809c37900d202e480c84c703493f860ca8fe0a01b1a3c1824fd585ea25d27e9c01d26c13f4601080130a7a42127d2d2f70e4f197c28044178d2a1c9c20b47658a860314034806500c6008400e865b0ca209640ba93610a5e142c3b2896492ab12243ba44f184860272221c5610e2a1bd2190c21f09e101c63c7873705b1002600483ff0042007400980710a7e14f41e2844302520c74091407180e200241ff80c50172134c2358321088701a4031900322321014889432180120ffc03880c50172134c2a0846b0952110c2a182f500ca018c00e80131fa63f94094832120d62554285900b080a454a4aac96712aa25d474d857c80e30024221854300d2404c0388fd30bd24722038c01d0026163429e949280133f541ff84431f4a00240008071201a1014205909d0a86448c7e892b923a9403600484431f4a01c42a1800100d244647db907880e30ffc06280b909a6019c032806300b20074009900d0816417c891923f241e459c232846d01a609a40cb927d218e3bb4019821b0d960b8c038814d024140361ff80c50172134c034806700ca016400e8013223248dc8ab920520b2034c0cb826908ca11b493490b9011a12247768033277e1b2c121807123d6053496940099f4a110c80683ff018a02e4269806900ce0194031805920864154805902f091a065c83284030b964144232846d20b63fdc3b580cf0011403622180631d2611442a1900d20f33f4435450678cbe17027e8d0890b113e960318fa520063e947e8501380d2403480991189f4b110c8338fd51f4a150c17a806900ce0194844862d0bca41ac205920f22ce4a2c28585cf12dd41ae03491c89f4b01a4031862d20aa019c03485e50a860bd40328063201640bc7d2850b12dd17a62bf85e8a0cf0ffc034906720d641e482f8fb6a0cf419c3544fd58bd215fc84745e980d2018c97490648aff1024205928288870ffc2f48fd50886422c20484050afe424a843c01d00260ce4090457fa10e498c2bf9260a127) (ReplayFast.packedGroup 6 0x10a2a3ec6150c1a2d7a9f7c0d727dd4f0633b93c0a8f70ac42678632a8f31e443eb47858f0a0b52a3bc3550de2158245cc67b09b6155c45c86b08f971a0c3e592fea8eb0adc08882d495732ae43088bf4a74b4e9473554738c7614d2a38c7e726464bfaa37c5490a9a29daa36c39f0bd11bf637e87b4a8d70da44c2c98505a951a639d86f6a8cf15142bb54658a5214ac250856c9e6b044479a5463842a16faa2fc0bd0add4a869508698a8b30f5c93954578202051a993c7ad0fde4c9aa2ac4e70cc938263088e08a8a32ab43088bb0a64f19ec2a69326a607136c2a29302a6bf04449af544d8732170aa24c39b25e5510e1f7842aa87f07f42f3543ba876185c3078ad4a877312ca1cc61115914bee97d8698a5cb4b9430b860f16654b966e08611162d4b0e97292c2a01b04fc806541d8092086a4d9c6690b3226ca77bc4d91ded3786a0e8de0a86f079c2e14b4996923942a1ac2b70cee0bba222c445256520460048810a86319c433b8673191950b633b8675184950a653f843714b9472e8e58478a6774cec3078611164d4cee5b086171be54be699d85349be34be46f854238a9a1de47e054218d1a08042cc85e29f333e64357541f8aae3f02a0ec6110c1e2c72a0dc5e70bc6506625183f4a82b0ed47b454138ebe0daaa04d42d084d501e1c3844ea80b19c433b8c90a39f473c16c54039906184c6254e2f9c5e185459f53ff8fb21cec9ff861528032b5440b89fca7ff320c40b8a96a7fb349c30b8afe9bc3378430b8b4ea7f70eec97b53f98c2a2bfa710c5491c414fd61a5940aa7e704348b653f18c222b029f6c5571c4d4fae4888698a7cf014c1e353e3820a4c729f0c59d03b616fa8a7c6990392453a9eec59d03ba16fa9ebc5970ba14f563458664a7a72ef404d8ab8a79f183c62353cd80aa014428053cb8c324c329e4d2fb11c523561a588d4a773044427753278d5a4c9c2ba449389264ee25e0c60f17814f1e15484b6a78b01541e453c38c3619e435653c1856e1f3c9a54b498c222d229dec11122e14ee62638272a75f18545b053ad9cd6184c6f953a58c222d629d1c10f1429484e9bb9212a7431334319539b8fb204347e553979e6a13d29cac6ff0ee54e4e2a686ac8ba30f5c2f885d0a71f084c31b45d18d321f7c39085d0a6cf18349b35389856e1a0435e50ff8b2e186c87f53859a6e4e063088af4966f38743088b36a5af4e0496b86151c214e06597860d16654ddea2f8636a29718bca3386368e5b1ccc396872b0cf6135c2a6914aa6eb39d43088b62a6e72aac3088ba0a577166434692baa6df07348fcd1f925314db615b8e9f0d314da615880c8a6cf184457d5365812e06329afcf350fa9162e263858aa6bb1e3c37e8154a667491455ed333157a18545fa535982664d363c786fd02a110ce1588432a68f131431753338c1a184455c5329956218445e7532789524c7e30c862ea63312a498ac6190c694c361488632a60b073497fc2b705a5460e8c1844ea5f3183c3088b24a5d33fac2f282090c654b9e0e48feaa5cb18443078aae907320e431752dd899a18ba96cc71703a14b5e3068611165d4b4e14887249bcf127c0644b55a5962d5430a861316452d565aa86171bcd4b46694860f1ad537c65af86171be14b2e307860d0c222c7a961cabd0c2e2efa960c04d0145499e15b92669a37183c68d52bf8522096a7b8c5ed1ee14aee10085e6a40b0aa4902516d869645b295bd2251cd148ce9198d60a557183c3068de8a527184c5c9528b8c1e183469152798c1e2eda935c1151e6e4772933c1c905a5495e1ea8262a4ab460c22551078926441a929c4930895493e5de860f17e9492e99d84f2a48b04548b852338c26349a912c6131be145c679b9170a43f1a2c2f05173a2e6300a90ec60f0c1a2ef2909c49f0c551e563ca87f4a40b078c12d51fba66a170a8fcc2b71d3d47a61558636a3cf0e5497b4f679ece149a8f2c1ff05aa0adc60a51e1854e086c1918082a1ef0cdc87b51dda29e1a628e7d34d0d3546f62a091bca39705d425e847a9c43153471051c78ce2260a8e0c33f1d5546f61dd84faa373002449a48f9801223e28dac34b1d5524be004892ea36305dc0bf51a782ee36727dfcfbf06d54686273802ea33b0a441b54ec99d921a6275fc1111d7d46663068e4aa32f183472451938552098a8c6c67d06961aba8c3c6770d2d41e62639078847b165c339823c9d0f14fc743474f8e9e22f28c2c1ff269a238a8c1c395070e4bda8c0c49f0c5d45f615b87cb263945ee32f86530a4945e61d88f68a2e70d2c5bb51718d323dbe3ec873b043e3dba8b7ce9f0d3545b6361931ca2d70cf41b4515b8b321a142f051538432098a8a7cfcb0fb1452e276850f080215d28a2c5571f3944e62748664a0f30aa4319506ba0f241aa442c4d9110a22f272fd1391cbd45064c2836aa273152472851338c1a30aa897c36b26561a5a87ac4d721e944ae3068d32a25318346aa5127a6261eaa88bc10f1d7d442e25e9107893e18d2875c4d721d5441697c869aa20336740e0944ea1ff0f5c2e850fd8b2e186c30550f7854e098a87ac11521d543c62658636a1d719d49ae503ba0764a6286fc6710e99437615487baa1b717c472b50d98b962372869c1e30b8143461a2940ea19f002443750cb83c6170a860c1e30b7d42ee08a90b780e2)))) (q (q (ReplayFast.packedGroup 6 0x2592491c82b0a9a2062482c3251f6a25d41868323117e209409988250172019400e80130242068408690cc915727842a6897490fb229c2a688c2909f150427d481d8cde4faa193c11509e902b642788ab015a259c3478327134e266c4cf86731f5a25644be8313060e207475f887c909f02b44b3806900ce018c00489230856213c262821b128624144d1887d03ca0b8c77d94b893470724056896705ea150ca3889ac92870c6443e81c9064e47e44d3484f8552213c004892300d2018c21584c50c2e250a4cdc0ad12ce1a2c7c88ff4815b02b44cd887d060e555a4cdcff51336267c0568327134e01a403385990bca547430c88ab135a0adc4d182eb245d268e7cf8905231a531497a499b864e269c89f88ab1336557443e82b72ab608f44d1555d815a44fcaabc8ab02660c7440e499b815a44fc4558133103a266c18e887c933744fc4558327134e17c449185ed1336556c2828675056e1a643ec87d7043e555c2c886bcaab7136c4be513f864e269c282806700ca0c34004890512464a6c3ec87e3043e1d4489f85ed1336555c330865322d60c1289fc327134e0c4c40e929b0fc61d443ec821f0e760c34482830710fa002449180b9034e02b4282806700ca018c1b4901d067a473c16a81c9056a086c18282a90ca6213caab81cd133540760a7901ca2630ae435e4f9f815a0c8c186881d026622aa056c06900ca455c7cf831d10fa0c4c45582b706462414193814d2262269c33a806500c6402c9b68f07035600dc1a380ad22cd3e7e0328f9f226944c60328067227d1b363668074864f0c9c99f88aa864f0c9c7d1854305ea259c099832910390c9e06180652262207499f88ab135a0c9c482836106964532898d33f064a24140a680b9034e22ac0618065135a0d841a59130aab30aac318555792ce4bdc1cc83b525e625624a5c94b0fb15556034806700ca1a34a8e86610609504e03480670bc90a3e0d5828f208502ae2a180aa872f15041cb44f1819e13c225cc05d09714eae02e93aa9cf3022473c5141a28207fa0e2c247038a504aaa9c53d0b1d3cd63ea82b91e6955460228082aa9f4bdc9f083a6aa9b04540ff554b86721aa2aa4c0530789551e33a934aa86703a4a195545a6aa4c2698481feaa8704148444e899d121a5aaa0c2b92a7f04347a7531789b2043c277931726a90a061408562930b2614a7b48358b3220d2a9ec549265953d6047809508f13c16782905129ea4192a9dc1410a5653f42945539a50e49c42059062aa6f082c18254e9a9c253a217ec2fd0cc9487e1f98627243d54d615186290c6554ce32a8657020554c61df9436aa5f1a34100941a814b0364052552d8b360eb497b48e584422392a95c5c30b7e166c1e25529878250daa93d38b00095496308892eaa47004c01083c4942f0d1450b55218d1e04fc295551f9fd61664100951d03ce227aa8ec68d0bcd546e2729360a9f351742f186290469049e0298126a8ab53e46b74ec39d8608d405d80c7050e5152139c273000951562698632a10b1a3ca2a4e37a10a38da150c26104c60a8411a55198c1e2bca1abd42b06ad545e5ff85f1176938f61eb8e3caa2b08e41b355138c2e1844661551184722392a87c6170c22349a89cc68b22714846a728632a3b73d24908909f0486476aa86c34b068a2b0a24bc4970add542ea7294e2aa13015497b5507aa0643b2a82c0ef026d540e89a814f203502ae24480aaaa0305d400246c38d860b4aa7fc28d0c5553f625083f695c3153457054eba9d62d8aa7dc67d1d9953e6682833f192553de1a283689edb0b147b654f588064152a71c63729c618c2363c6710d8e4ce2a79cdb70c1e35f2a78c68d29c21992a6fd4c729bd30261a28c08a9df040433254ed81760d7aa75ce7504423412a74c68f22710b2616382c9005d538616594e08f4f013c3d354e5817602f431554e38932134aa70c2cd005d4c8624b84d2a5434c84002522f8ce24a828d6d22f24ba0cb48d641838ce2060aa6fcca706a630c2a6dc4af0af9093e06a824ea9b326b44ca854512f1535e34784e9059a1992a6ac4db0aae4d0aa68c6af29a21ab2a69c13f1d6a149c27383f6a9a346341a28c130a923042a67ccd3289e2f4a607c3450696303aa66c345065d51be19f8a32950751bc541855714f1532e54585451501532664c83531845531e1a583451835356e6a885491ab553163a287f0a98703e407d8664a9830ae415b8c12a97b3d2c4714e378ce638daa5dc60f14b552e6009802100c601a41e58428a96f12842154447a5921f3422392d4a96b1a2c2f154b387ce10aaa58c61f0a5552be6178a450266350aa56c009107952ae1c283f88a2319ec28854a9899a10aa980c557260120e633887ef1071529e34685e2a94b0d2c1b3530189b64c02264c3a10991528e3f8918ca9433e54357549f869652763ca918ca93702f42b844c9873e35f225dc4c909760322a4cc6131771525e2f98b90a87f1a2c3328ffd8b3e3ff21cbc3af072d3ece2d0943e8a231e4494e84db0aae1444358812d1f6552561d48500a92719ec09987e70f131e242885491843e4c9aa46c4c50f31471ea0591c70fe13d5e7ab87d68f97073415b87caa9171a34100859f07d2179aa44c60d275d1d6615b867d0eb1521e3088d609c232cbc3088e10a90b06f410d4e6996ae184473454818102) (q (ReplayFast.packedGroup 6 0x96a26fc0f5028d0f9e0888f9283971e1459283e7163219d44918aaf03962c0c2f985f1163e2c847b485991fd607249b68ac92a5e54b4a8f41cb8f0a2c941f38b1903962bcc94d87e30ea2467426f84b71639137e3c28b2507ce2c6494d87e10e66519c58d44b581a61e7c03a43eb821a47720e5c923155e1e1459284b507ce2c640e58b1f0b86072494d87d90e760faa0e5c70513e2072c1868ac883971e1459285ed12462abc42481cf039616a41f38b190266248c55782b70f0a2c9433a884710864a6c78387d70e860bcc13a81790e364f0426e84df0d6d21264918aaf0f0a47e459247058e0a0c8c579470587ce2c643c28b25096a02044678b1d25360c4c56487d7253a4fd459344b58f0a2c9425a8b210bda2c7c1da8b1707320f9c58c86c58d8a4bca25ac923155e12d43c28b250e0a2b241da8b1f0b6647e2382c4b5074a0edc42288490d1a0804a708b1b164e0f9c58c8785164a14443eb929a896b0e6458b83e716321e14592877b164d0faea278adc87cf1e1459283e70d162c842f68b1f0ca616fc0e4868f159219bc491936d155d0f9e1f38923155e1e145928b030be62c7c2f88b21164e19c47f581c91ed216649b691dd1592041408682012a3e3aec4f8951d09c23ad41f9856c87cf1e1459288451092259459085ed0ce62c7c9f0894307d60f9c25a8705163a25d41d384e912dd25d697b94370cbe00bc4b7c13d0a52150c9f54705899a12dc9bb9368896b250c1f58785164a259459086730bda2c7c4918aaf13e225bc58b811112ea049420e92b12006447c25a938f21e512d606a83ff006e01d492a86d5223a1c1423f84b492eb248c55789f112de2c5c0888785164a453c2e1496f92462abc3c28b2509c20ed42e184ff039204148ee49438f0a2c944b28b210bda2c7c9f08923108a21244a189f112de2c5c27083b52a5214ac97584fe9287020421483a709d2250a4b7c923155e04443c29171164925961f7896516a901fe267807f0855259e02a81ea92cb1e145928923155e16647f585e7039208048fc8ac88f0b1e142128b188f0b248c5578965162e0ca418a89f1159204443418785164d25964918aaf12ca2c7498786550cde1a245939089159204143c2c2b706520c944f88af302661e14766496592462abc593933f15920adc194832513e22bcc099834b01dd248e491831f1649248e1838ac912462c842f685f1163e2c0c95a8399076a2c5c94c87d9043e13d4087831d13e1256608784f492970204a214943827a14aa491c83516a923462cf83f10bcd233e266842c919b3bcc35848c38f5a25f245fd35d09e922ae33186570a5121de0e4882a90eb186473b482b855e3fac31b86310b86126431594e50516086c19180490842020a412c4e90a551ff619b8e7e8ef7252c99c477184d2424a374c67d1e2e4cb2372d2ab256d0be617c84950a4910c61c1848700c202340c786e928c210c49f4843f02ee5112008c38100820042284c05b297d0a0e04982830191123e0af81a087c7268c3af430f8a8615da0d9c1212a0d04d619e955481df19ec78b940a80b30c3c062856f015a01a403380650dca016433893390fae4a741f1854d28163e84938920d22ca44844d682750a12259c0778195029e04d40d988d087c70164372830f018a15bc4a1800900d2019c032806324e248348b290632242060c9a48967091e0f8c0778195029e1dc496d813680b31b9418780c50ade01644ba84ab92863e8a02cc0ad00d2019c03280590a9a19ec7d18fa124e248348b291210ffa00d4284814f01de263c2bb87ad0f561e6c94e81b32522514ca058383119a12aa372c30f0ef61b9419489e08dcb25e437280ac8ef725e405680b900ca018c4159507034e0c944f086e5a5361f8439989430aed0c3e40e801d00261b94448812112f2041403380650652278433a8f4f25360ad415b87e311861d44187830522d6245a372c9431f461b9443a89750ce204147a188ce8dcb250c062856f0dca03142b78fa30172019443b882522ca04cc45f877b23a521de062856f02ca474a372c8770cf60414034806700ca00740099271241a4594284896502424d840a691ab0dca1bcc9bc93492086477243bc877003a4d848d5817710cd229e4d3830491171f9c43ecf9529ed2076445881d10fa0314282856f1f462784056806900ce0194938920d22ca22cc4ac488b914e20747c8887d1f46222c033806312ea1a3c45f89e11f3a21c4a38487d914e20747c880ad018601a4033854311563f5434486850d0e0d8443e896f12f20d2c92692010b964972455c923103a02b428288aa9247229c1948689015a15344618505017201940d38923026644d27c8c0ad12263e8c3438fb4903b229c7c8881d0a8602b417a8fb59202153448b4f9f8a860bd27c8c0ad0cde3d5e34c87e30ea21f84399897d86d62416969857c8ba7035c1b541f183e2174a40ec81d0159229e0568fb5120a25f4453891112f1229e0628fb50ade25f40568905114e2446488929a9df71ccc2bb48a780d2019c906927112ce25bc34688a7269226b60338065241a0bac8b249a7867a4d224d1c74b1335267e08a931c93370ae4198497d9f6a250a4b3c5cf21b125969a482eb1eae4a6a482cfb5015a241444588751f46153444849598cde1ac435682eb0b9e22fc34689ca928702b4a6c854d0a92) (ReplayFast.packedGroup 6 0x3c6448a42258a1a0264136888f011e024c3fd82a907ca09744df8637044a273c2f78937098a184c4a7422591de0d9405f868d040214bc1af95370626156411288288bf700cc2fd89e10e3a1b52286c09904da1c8c04c826d0a1a223c4608915017e023c04988ef06b60cfc402825d03923ce4a074805867e223c42e880503924bfc4ec87390442503494a4807a81a23923fdc09904da3d1a286c09904da3cb21c1d1910b9645fa136c32904d90c4615c898484db0c4405b819f04d90c46188880084db00540118121070609b499f861e84db01aca81826c87070054011812121d909b605f808f012220b499f8325100e0d84407834b1e19089605b8093012204340cf90d721ca0cb487340d18b924ada042c05b012a023c0428093012247dc8bf909723fe44f48fe91d9035a033401980f308160e0c366409981324cfc06887fb07ca09b404c809313b2273c42e822511de088428686370626085c11885c2844b03443fd83e510ba084410582248ff7026499f872385523d1a136c0992576034204cc0d1013209b41098fea8a1b40e42e5902684db176406880990432030405f862b0a1a09b482944319f8e43a204cc5d90131089604780931fde08947f682391fe1089611d823f204102660688095011e0214049809110021c8c44b87fb1182276448a824911de22d419f900f206e3fcc8249041200e088c1108225019e121c1c1818f01e610c404c938c912f034406080bf112e238631586308a1b02fc060862b004a081c286902a84db09b428689c8916b024c0489039262a4042286c5cb0a19225e2cc86850bce082c7f5477384363fac10347238ee61c8a402c08f0126476a3b9c2171d011c8e4ec8f5307cb023c049889681a30f9406845d9817e17621f2c3e520ad1766400835a8a5f195c84e43e586520c7c1928211002a02dc04183ff0046067c09083e5100a4c3c32a84ff22b6108485843e5802a008c0908f2721c643a42e590990bf21c7439140d181a24cfc82b40d181a20f9482a451b817e0304315450d817e030431580bf004a081c04a902d0126143481985c713910f961f285cb136a172c30689c887cb02fc0128207205d09b612480bf004a081c06080930c5609b41f2850d0b9622d44ea835311c11436813860920650f9681b8609209909b605f8025040e02548249009205a259417588b481a302fc13680d10d1a0d8a068c51b07ca04b4136833d20aa02fc3b9865f0a5e0d8c99f85c5012a023c0428093012227944c989d912ee1434285905d1ff2405c81f84870706182421b818f20d2253c2ec8f41206226ac13780d10fe51dce2f3826d017e08041b1451b8a3603042b685710ee61a2c7d38f411ee9146e06080271286146c2b6877313263d247a08f7509f63ae47c292af20353dd64b089bf004e00541e5894f074241427a4c53f0a7a413c4ec4943818215c21f2d00b04da02fca17426d8dba0f92068c06101a209b23b9c0c1084a15c21f2c5c520aa030405f80b7012a024c4f283e50d1a23bc100901f0626547448a8661068a0c14824903720523dd42438383213214148e943e593ca171482a88c1203e24541a583e5111e0adc3b981c90d851dce1f28093011e408c4a1876d855209721f2c09520920e0c2438093206e023c7f988c105a20c741248829200e04cc1f2876d0ee61b9c9bc90992052082c10790231e9200f40d681d0a03f0c344004fef9fde407c1219034a09f25844df8095004e00544a783cb074210dc8275315865a411a82bc9d90c1a26fa815d0570b9240aa8adc0c1017e1b743155053812640e404a905320ae18244ec915b13914bae016802b059d1c9e2a083bb0e4e237a969c26101ba028a0eec59d03ba237a95fc33903be096a95bc345294253da948c2bd02120b52938c67b02660d2c1b387550ec149b61a283e329ed4826a2d8764836306ac0d882d283ef06ac0fb52038cee4ecc97f5201851a50ca356d3150d59474e9e883e481b310a421580d9212711b43e844b3832a541222cc45909653a2633b8e8885f3424c323864d05f2032289fca4b021a2ea23d2c6690cd61e9286cc6131bbd43361a586e8a127191c326806500d214aa140c2810c5d2a4e314863081b3037c06c842a95072a0ca658a92a0ff1a341825043867e4a541b3821d257d0e4e1c98174906f006441b4ff581a651fa7eac1051d713ed6a74802e850312941404fa1843602041954f9585760b527c8c05b01a6099c1aa4f1789c25482779c5491f811e2633d87890d610296353825e8087010c0524ecd809a3a0a73fd501070e00121ecc4e11d7213ec02983d8964f138475a4b1f9d7614f458ec05309f50cbe1a982bf065d2c5e0498287286507e62e5827503f12b263458fb311a200ba557cd6919460d4c61649e1819a01d24d3c2870469268e24a83fa931f152494e931328e61ab24bec5410a051d563a2875505e225e6321851292eb3e547af496f8b0e03a42c4496592ca480c2e3920892cb172c2e4926c928726fc42e81cd111d1fde01e82430fee13c2491c029024104de0798136919f127431148498a7a1622001c5cb0005211e20d86e087b303d41ec41018202052a382c0170e09210e15f83308f0b022c044907e8e0b00ac1e345a9805a00ac167878c81fb03f40a2449b808a4baa179c49b071a17fa02fc05d00be0bca153c337054e))) (q (ReplayFast.packedGroup 6 0x2fec1eb94ff064a2e848b9924ca0931334820c62f094a452a81fc8871112184c5df853f098e40e6140858e99bb33749375037822a061a81ac1771ca940ce30693f8a063045469d49a7934e0972817c46f18510a061408636a0570c4c1838124888b161c2228588a05314ac07a94b09e9304cc7a4502785720b5a30fc177067e4d5473e884287a71834588438789c23ae427d8053078e00ac1c58387070a14ac0ad94250c3e0f4c0028efca0474c941775021857e1f3a80fc5ad0f9d405e02e805b02a540463a894f69e973d2c99c500f9da2168c98380190241402625685512791401e1d885c29ff34d4476dc7ef0e961e6c9ab449d893a3b6a7f9c07907e9048e00c802902453fc65d68ba9974e0e845d44bcd979a043c08a8a0e979b29bc0868bcc814f036c0534fef82ea11d27f6c33f06a634627e3c0fb23413efe97b859b23953dd6309860f1cd53d8606d8f538096028a7a4c10d02a251a498e4f4780f20fe279ccc0f18493cb62bb91270a653c9e2a48ef10a693c96309860d1bad3c8e0f091929e430cfc74443a7aa9e4f8474b83a7286d3c6e97f9323231919261de86489e1f04348a04f0d87de393e10085e49333392c3068e52932b1a6c0a888078df61f822cfc59f07e21782337c6750ce619dc338863d0cde26547128c771c9e26647868be71ca63c3c7f58f6903920154100897703b623445a5802f29c2050416995370e720cf44038ce89e1f19c48cc4f0d8cee19c41838c769deb097413186a729ce11da773c47b08ee3b6e1c381749da300ac00d81209d4f043c0868bc69bcf0254033828b1bcd27964f290ad212a08e48524cff89864af266ec409081e41520dac0670369327e27091bc988b04549a984f4985319b4aa54c17875e25f2604c3b5125613fa592c6531d612b666e486131c4d2b163098cbc9563184c6754aaf8c1a33ba363c353057e04cc3634a21a6720d2c50bc7e3245e1d4430c930d06cd27ce3098c4487cf0adc1f3954692ef078c7f54897912e25dc1a5835314450a3e175828e93cb279490a823f23c52796121823b23bd27562338e830036494a0dac1b513a507de0fb803713a907e614585df040e17fc17385051f19075e00d8082801f0bac2e5840b0a1607e400781d693c3177c25185fe93b303fca7749d5a6fa01d24e9c78d13a50f861f093950bed0e4e24e839288132754828840924c12756200840520c127264e48a9a939f184c5e149c99c2a33ec98b8e4a938b184c4f849bf85524afa4ddcaaf19fe0cfc64649b5990e359419f8cfa935726346158353194126361a583451829261e557834b068a305a4c2c981158a2b641a98b009303543456b833f15dd146628c851f037d25de44b946f148d225e44b8a2092eb537ca2a4965a532321a4afcc2906a6327a4a6cd39022a2e8a4a0c6131649220e4418a74926f24dc086810f156124de4f9811513cd116e768911088ab115488d845b20e91156230845520e524ce4af81151111247e37693e90edd0f2e02a83ca922b012c09448ef80a604a2472c55904c1236e13880309183013c3d248b58b0a1dda44bca171431220e08a93a290b73b9c318485989b23a9c2994855868a0d2c609484b81ca5542420c34b181120b662e8cd3067e34ea286ccdd18d60cfc6a343839f7e15da04cc4d7292213b2048c40d24dd0216048882d010a02641c187b10a1a17c442c8feb03920794790884124d6212a420c61124d6257a286c8410c2224ca1f2c4e127a9026604880990a1a0f941c1450d81220264286484d90ae4b123b4c4d91ec1024604887690c1a185442d4769810a02442f987690c1a24ca3b4c09120be1314309860d12990246048808f01262134441885512161da4154825d0392236c0bb90d11389215678c8768909b20143b4c8550c2226ea1c8c39102d502460488805070602143b489810be6247c262905f1e491da604880850132247c2f88835130d024600a8023012204a444b8768812302440428769116a26044c68099123e17c44c385992182213245acf41010a02dc2f9891f291a069244bc085012a1ec41cb89810be6247a048c091131920b615483e481233c9c30380909053136408784ee901f4a649889294900b023c0498f0e8133131404c45559dea43b2048c095011e02442aa91748ff7008c00a81208f6315041dd94f48ed32504307898c8e470ed431245d98a7a3b6a2acc015004a0892286c2a90707219479181ca86b7107c31b426d92ea1f9a112c2a903d5026604a808f076211d2042c085013227644d589e50182264c2b68549012a024411288ef02ee181c8d24225812602448c5817711dd021604280c1004e1da2068c20b04b9026604280c1004e1da47a08098817f0aa43184099929e183c4ec4085844a0c1c1128085063e23ba042c2251002021418f8914810b09b405f8025040e0894124809901220d941ad850d063e230419f86810706156404280d113c91566112831d013201ac05b808f03ca0b8c4df85ef126e52a40d38f1a8a1b0894136831f139d09b6112831f0b8a089404c808f012623bc18388c104da1794286880110ba176448a833f13b2088484f8033019a025404992190f62485a286c08f0126077c107825c84db0894183808f01263c3c46088ef1002217448a861913b22794110832f270e4632112c09904da3d1c04c826d044a) (q (ReplayFast.packedGroup 6 0x423407c80cd006611fc22e853290b30d748e145db84ca09ac1af91c28a6723dc47988f1198e02cc13284ba88ff1a943508487091647248eb803b25610c169b8854306860ce419b86a70d4a1a8411b8ea10b063bb41af80cb01c2036c073888311e228cc674810d112205c41828ebb223e400c78f90772212334c019826b10b210d6231847f01650c1635086a50d4e0cdc19c83431dda036c073888319d2150c519810d112205c40658ea106be160c28281251da22c7c09092ed01da03e421a818d0a661cfc39b86fb0fc605540a88033060a4a642128d04860b15a42828c1d02721a3c77e830525b63e9c2ed86d107ee0ffc03a4533866e0d7c98e82d9183a0724347830528ba097221ac10d112205c447888f50e1a1c2415986f926260b547ca931d05b205540a88643027200dc29986ed085e1adc9648435198d22460c3870d0e120acc98992f89107160c44881251106447c83b95451c0631142318399257a376a448cebb020a0ae4aa284251caa187e3378f4e8687141419c83370d4e1a94350900d0a8615a49b88ba517ce225450a8b8f1126224498b817717a645dc58f8ebb1d42160c7768121020a4bb42b1835f2352032c076861f26aa44b48c791950e1209ac1a19313282211fc29b517f89c24acc0954aa5954a341498b8e549d330da43af87610e761f6c74c517597ce4c5c50a5173a6a621ca806c6a70d4a1a844b78eed0b11284e509810f021a2f42509ca73022a284a441c10d110506fe0df900ca2b70a4412e47978f2e02728a2c33f10854076877901d226d2a46546860d152144a6536860d14e1449e3068df29b8b49146e250dfa1be266a88dd0312672253288bd309206d444630c80bea20b045451c50eba2523562874c3992195439e66992451a09439639f90d78df61ccc0aa84130af9289e08a810d144d43460ae8115199d42b6615860d185d427e650860d194942766b2860d1ad942662a1826ca12f1864a135095933e3332849c23504b942063068cc2a0eb18340ae50738d0e0f642954fad903a3eb2799c2670efd0b5e79982d6936b0d149a449ab935626d2834c5d70c6139f60c38e7d13370d144cd505d971233349228cf88c9f195c327865d0cc63f6282ac0ff0295414e33086570cba198c0e194f8a09f136c2ab850ea09b0d4ca0550498cea136c2a2869528f2143a722d1971ca131ae33b867118d5371e3068da6895f371c6ed84af1c89371e2a684af1b8d40e608b811b005d17a629e85e89f8319ec9c943e58cd60f927c8c08b1f213e2e069948297c7192c5f1459f8d16167a24dc541292905660ac849a91a31a2c468428380ce0a0a71bc6931c6d1e160438784963f138458f40b581d2058c05a8085271650ac7c54ec381be424a0dbc1b71d85121624293ee9edb19ec9804f478cda3db271bc6711c6d33761c2838f0a01335622195048dc31b3c37084769807036c0514c0180a24cda09bc18f026d2fee0b3884a97eb033c8404bed897e189c1f692e88813102466e925e97c7194c33086591e8d2f661c2939897432a5c4fec61513f92e2e08e8eb890b744142bb415d90b62e840ae8c0118062e2c5bbd4f726564ce23f9c54d0fe5222619f888882bb10945ec930f10b62e840ae8bed0d12300c5bb8bcf8a9a09b24cac1331329216e0ae8bed055e0c946008c030ce2216c2a48be2977f10b43f6842a9763046c1db84fe94230ec4756485b8aee1eac94e885a93434ce40c187e10c321ccc31984a90af5222615f8f3c910f051418b814a8203040466a84fc910b0e9427d48398762432a38cc3ef0d161384292415d82ba20e22f4cb271d761384222c445025505760ae8329142105fe4b7871882bb2e2c0ae8ba102fe0c94600415d980605745d8888517f619e42f48c01084a2f641eb92b70c3218c41489271267e2dda442c6dd107330042f4c9a10bd2221a3bdd51f1ed117a6601877b02fe2e844d08b8b068a17a45e78be302ee22e45ec8ebb09c22c7c2c3858909f64bb495945e997c605745d8839b02fe2e846018b8b068a114c0bb85e926e2221410f845d1072413426887d123351dee0ae8bb10a7a14fc5e78bbf17c60e6c2f4872b0fc24ce4601417f82fe14f429f8bcf177e184c5fa918325860aac7e0417f82fe26843bd88879d0e2efa3bdc4532586184c971866917e90de608790ea82bb300c1bc84cd1342161c5f1853d179e163425b862f26ee039c60086710b1a221c444911714220324251842308560e640ae85270ef50de626689a1084a4c3c25b8bd90d121634601829116ee0de45f1914517413f06601903911c61f6410f8fc1177e14fc2638473073241227e0cfc1209317a45f14fc19f82130431b5039910e222425b86370c622ec426884c10be203243148bfa82ff05fc5c5817717c53f061cc839b07422ec45fa84cd1ed2452a2c5c53f0b1526864d08be28ef71dec5ec49a1911240e42608887209e0ab42638bbf099a2ec48248bcf0736268460085430bd21e1c94e8c03291e3f02827d039098e4b0a824d039098241242b8504d97c62e2c9b881772105412675d903917c6160c1bb8b8b02ee45da81cc62f2072129429f88871112412431b5039910e222481c5049855a4b0a820c3bb1ed1268621289a0a07f0e647b449a18dba2f648248bb1134240fc5fa8e812082130482682130c61413698786890dba) (ReplayFast.packedGroup 6 0x340739371002209348c4919504e209543c29083029a141419b87c702ca057c0b491ab21c244b429387c9202a12cc02e92ef019a4ec403991a28023039c18980e726e200348c7833706ba00448ca407389124f6a008c505029a45dc0b2815f02d2438489690151d164dfc259400d81ce1a9c008858902be034400680e70d4e00444b7816d01ee05342b985050672149c3e492ef00e60a7c293849505ea05342b9850501920054011808502524a1c891916724fa14c42448cd481a3003407386a7002216240a685730a0a0cdc078852725de4e2c039d23d247203e48a3400d81ce1a9c00882f50b1225bc0b680f7029a15cc282833701a203c42938073092a4bbc93d915d1d1a064c09b92270de61bd49bc871506ba0b9c1af8289051a481c00688e924fe07ec30d856481e304fc1ae407385ea05342828527092a3a340ad807322ca064c24480f10de23e440b040738a0a053417a8527092a3a340ad8267067208dc0c781370dda1bd496d93e90e2a03c403981671f2205a48314167887605dc115407380e6122c9449201002a008c4ab887b025204548904073826e1bb403992db031e099c73c8f91019e418c86283d51d86114c9318381087d056e916914301f3064c0fc40d181ce1a9c0088589029a15cc2828337046e03449bd825104ae03e40c8815f02b60a0c0b3922d03f2450a141d1f1227607e62988489088604da0b3c14d0a0a06b43b78729282e4ec47fa813702c305a4805415ba44e47b48ae81ad123e04da07cd25b24a2486c0c98531091215843d186f127623e4409b904b259e4532068c0e70d4e00442c4814d0ae61414068925b0326057c8a68527026e4bbc37a92510e2a03c629884890ac1034607386a7002216244b780d101e103ce0ec81e1005d0346067826b0322039c35380110b1225bc0a685730a0a057c0b48527092a034407c80f325de457482d8fe1240d03e68b2906306fe4832068c29105060342079c0890a621224a3b8e7900b6402a078c26b029a1414862816502be05a483b907b1fee04dc06992db1cf21b4424484910b7a42f48648de72135004607c85830ad2022407b80e7029a0ce4008805b01e24234876937b04a2095c12a89151d8647348dd91b3237e03b48e281ad006e3a147fa40f180d60cdc08280f1006a05ac032813f0a4209241ae80892392470c0c8908d00b64dec128825704aa3b0c06f80c904ca47348dd91b3237e47141c08487035a034c9c6401181ce160c07c801101e6406c0b0913481e704142c180e702da1554082812d02d60cdc9bd82571d860c4c108835d051d00460a6850502b604dc96d801101e6059c7fb825104ae40f40d6902481e741dc1288257220606b4879401182b603cc02e80890022059c0fc40119fee4dec12b8ec320b64094008905083f302240b6855526f6095c761911d21e6004488940f981f2039a0adc1f902b6059c80541f9a1aa058480140f98b06141407c416fa5e223ba07cc09702da053407c8137226a056c2aa40f9812e05b40a680f902ce155207bc0e706721a9c1ec81730bd2160c75d81671d86053428280f7211a03e409b913481f34b6c3688e4d203503de1bb917681cf0ce419b86a70d4a1a8411b80e7163e3aec09090871da200a401180f501f203dc0b7912d065a07e48bb432d80ba05cc58f84e10b0e163c8d485691d423d8c3f4835f0ac6032c0709083232a463c80a826b032a00cc21a91a30c46114c66f80b3202612048d7919f00760fda0b7c337046e0ce40738ebb210e05bc3538b1f024203d40fc858700460a020fcd2af22fd05be75d8b1f024203e407a802302e6138435386a50d4216242c792a904623b0c0b7851f2562530c2cc8bd908a612ec1329135239a406c846805d031e11fc7ac416f9d762c7c09080f509c241cc7d3868f0655039e0b78339024a40342b481f900ca1484196911921da01849b890e100ca0cdc35386a50d4208dc75085831dda4b3c3f4835f223e032c07390031e3e41dc240910900660644135843501660d0c88e432da6e20ce40928337065a3a843f483fd06be3c7a196c339060a09fc0bb937122ed09fe7538a6b022a28220fcd3710672049419b86a703f253b41af8e9d033e0a342c7855526f643b4182917702ee3a9c54391bb23ae18248e641f9a01a4dc42b48339024a05bc28283370d4e1a943508237065a163c77680cb01c2036c0738f1f07fa438486a910903f209ac87c82eb04fe3e321fec305068a0ff4086910487fb2e64502931717290c161828a27140507e635286a121c24354884911f200641dc0c8805d04d600cc21a911d0686404c0598765224a120436d9119276214641c681f88687114c230862322250cb69b88339024a4abc2aa808f26f6094412b8ec301be0d0c0648533051643b48bb91c3239a46ec8eb832d0c120ff2299d0ed22ee0a3e04480f1226a470c8e691b3238a46dc02e8381007e0a3a1a1c125100643b2182c10d021e2e020b7c3370d4e05bc0bf417389c204aa0b7c5330d4e0c142c793710686141419c833722ee02240bb817302de354c545810d21da07fc092873f09c204ac58f83d90df64aa47618121226a05548e6908d01f2033423f8f0f0bb65044173833f10b114ce35383050b1e4dc41a18339046e28cc674810d22ee43b40b8812509c204ac58f92a904623b0c09091cd2036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x301a09bc01101ce1a843538337032223244628505046e0b9c09b8ca30ce6477434c8f4f0fb21f840b3870b0df61ccc06a8a231d72045c08d8e97213d03560aa8151030e06342be80d5006e3e342318796826f1a8435286a7066e064419c88c51192138475c84fb00a604dc2cc909e8323039c0088007800e0dac764875f0c7a3e4a003c29104a2001c16c873f0e661c942be40079d3209ac2d982670d3218f416a873f0e1e1ccc0c3818d131215dc2be81910906118c5fa80070fed099e3ec87e10e161cec399818d1f2a15f423187f684a33a641358291046e1a6c8e787d90fc207243858733030e06342bb857d0322025c01e80cf0952120c23180b311963bd431a424d908232e20fcccbf0c1e33da073c011001a0ce419b86a70d4a1a8412680e7170e2dec5c281f91702138475c84fb04a20da4755876316ca1ccc1878b2684a321a4433833d037e2d941a58b8e83f33a6c14740e7801a0ce400880e717ba07e45e482510f0e21ca128c6a706720034008824d01ce07e41288bdd179205dc98988bd085e099c3ec870b0316025c22e84791775099e99c8bf084a32f745e484d902ee0e6427987870f1e4c4c38888bd0a6a062c217845d0a86025c5dd847704a2099c9b090e084cf13a409e92b284a323bc27480f5256507e6006833901ce2f740bb887f066e2e6c056824d0d4e1a9435084e11d72045c27d811b03f209443ec8267026e4a645b8426790fe02b474b8ffd17d23dc45f542518e961e6c421833116e2190c78a8eb483f321fc056833d067e06fc5b840e786720cdc0fc824d001a0ce419b801101cd06fe08d84e10d1e3c5c09b83850cc206fc81c40e7a6aa1c34388870f0f161ed43b1887301ce15dc2a48ba481cf53dc1b4836b067e039c2a1825081cf039c5938b7884a30a443928578849b0ce419b8011049a280c5048a0502ee061c387876329ee2852126c339049a0cdc1448b7a849b003419c8337002209345cd8bdd26aa1c3c3b194f717e1093619c8337002201cc0fccb9916ee2f9a039c17726aa1c3438487110fb61be4989940d0f6a1a6434d901702aa15dc2be863b0c7a104c06a854b0a8e14e41988335011a115c46d401185060ce40088073049a09fa039c33903f20a0c0398337172a2ddc5e9424d867200340fc8283002209440398337021e2814126917484a32f240878a0a80230c4c00840e797a60d1413380e680230a0c006833903f201cc0088b7116d62dbc26c81771e4e2de20fcc1050d4e3ae40fc40f7866a03dc128853683f301cc0fc800d066e04546988d2f06860d7c0bb82511de214da1afc63b066e05dc15c8d370e9a181c19a4343866e07e408a80731a5e05dc0068d3106861f643498339066e446a1a1c79b0a6a09462a48d3a83f3041400886a71d72045412881f918aa183462c41f9820a07e43538eb9022a043412883131ef6184c86e8a5a84a309440fc810d022a1a9c0828eb906bd094608a86a7020a3ae40398011066e31440bb834304a220b21bbc34503f50d7e41c831329763c0a0fcc11503f10d0638981d4849b15244da41f98d4e041475c807316ee380c039837716ee044c35381051d720ce411b817703f209340bb8343068217cc1af944f0e7e1cec38787330ebe0624a6d836b019e1b621afc17706860d0415c837f0d3218ec1af875f11850d7e3a5879b066a0d7c29c437f85721f643f087e30e161d2c399875103120cd4a6d836b035a1fda0fcc2b90d3645bc3ec87e303921c2c3a5875103120cd41b5809703f10dde35381051d7201cc0068377022a05dc6fe4377822a01cc00686a7020a3ae486f8e0c86bf181c3bf434387c60da2196ca630c1e2a72182ca490c1e295a039c1050d4e3ae4039429f821a28aa144c339001a2e1c5c2833905120e0c14889a1171d0a3e4e38b8e851315245c7407386720c1400883130199004635383370672004414481051d7246d40394289820a2dec08a8eb91931095e4bb8d3280230cdc8e08339002204545cc817709b20afc33b86990fb21d2c81082570669004619b91c106721a9c00842838d4e3f52008c10500223ae469b4011820a19dc34c87d90e961834307801102ee34bc68f8ee31a950046a1e8eb9002109c6254905e84cf2f242a48bc684af18140ae425583c60aa42e1863127ba18dc76189a684a30454628817724d909366c68bb501f23682115c1771c0204545f241fb86d24cac47141f9843a456a0c9d35517c905b667c860d1a01040e0a0810282cf0ad415b82b91dfa301a09bd4d71dfa048409b94e082c334443068d1482b734342f98d4a827f53f47f44137870a3c5a07cc177022a445a07bc6071a6d03c6034842b11f1039e0bb8ff881a3027c1d98cfe801b003418980e680bb2e3408a8cd0801b039c0068339066e109402e40cd96ca04546064073971e0454669405d86ba1a9c2c785870a864dc402e80cd180e2dec6538ca9056e19dc0399348819b033460e8c1b0ce2060c9e58ec8819b09b45c78d05056e3aac33b8f4f020a034202ec05d019a0cfc7559195111640d2066c05d019a31dc5bc8177232a22440b280d1822a3aec41640cd936a0d1463a81772329017602e8c3318622d9c3389349057201ce7a78105022a3aeca64405d82ca3aec008835312e2253488640119aa62e9469d903122e50036073831326e2003419b835d22ee) (ReplayFast.packedGroup 6 0xc2618488990a0a0314056856f0a9a3e8c48989ad238d0c2618587e10e661f6410f88f90172118c184819f10163d5447e84711dba02b2238c53d1d9d118e28288f900b2118626680f180c603c2185c50511f2018c1858059099a03c2185c30b2672244a22ecdab0c222c32221c2850c9d10fe65e861715c910ee76480d302a910e61dd85411f4910d633594c309ee3002217d45d04b510067f88bcb07362ef2048c40301210ff6932927308024a0a193c1771a190b5e193811505ad0fde0bb88b887c71a3c2958fe90cb6198c1c043d98cea31aa1d9c53d0a050e0e94b8500870342147da437fa4b6142c926435f86be4554244915886bf1234243915e868740e427f426f81f6423a114c4710fa106be0d7826f04510cd66bc8dbf073e379217ec0d30f3e1bba144d3ed1cb50a0e33587dc84574a6494f918c827f04fc96341bfa9c20bf20b8c2150c6d059e29f84c701bb18dc23b80dd01ed03e632b86610bc503de23b8f7708e5039e0738de90c2e2d5a073c61512810356a3e8e68819f185430981ca80e7127c311403d89ca0482008d1bd0cbe237a006c00d000e1094073801119e21a9c01e8167020a01ca01ec0f91c8500460088007084a394430682551c91004601e80e7002213ac2128177019e087c3d689c721cd033e00880e7022a21ca01ec0e7002204540038425206e1c34159878b10e655346734011800e1094073803d1c0233440bb830f0021017633c85490d610046003842514e60a2466883130022316a01ec289000e109407386a7007a0174067817718ea3ae419f810504f9033e75c81051cfa03dc649405d807a0a24003842501ce1a9c189805d15123f54aa2405d821a0c3c115403d884a001c673828901ce1414353823700ba28c40df8643056e0aec15e810d066a0b6401e80d50ec500f6086833505b223ac476836906d609ac14187ad0f5e1c2c37c8187031a05440b880cf007a3e34a0884b90dda3cb421c86b681ab1bec387873301a90cd639f87330507271c68241bf821a23ac16a946b0e7e1cec37d870f0e661d7c0c3818d06d605c4067826b037e32dca6d857702aa151c03680b2837f1c8c66f8cf90c26331202ec6a71d720414212800705120034073805d050613840b081bf09f50cc68118368861f0434aa2428984aa001c21283370327358c3068d6a81cf109419c80070d4e2f945c6817701ce0a24385879b03264cbc0828eb917a10a2602e800706722ff4073815d0fde4f0c60241c18d4e3b9a073c339001a001c5f281c117dd0176003800d0672109402e8bef17ca039c0e0c5491809039e19c8007084a01745c68be502ee0cdc5d186c9171a2e8c1a28c0480bb0034003842506720cdc02e8ca71aa205dc073894d1a7213640e0932f0f3a0acc3c5902709e607247f585b71ac507066ad8d6e81cf0cdc003842500ba35ac306860f1ac64104694405d800e109402e81c101ce0a0e60d916d1a09039e21280070382339c0068cf101ce01743508d0505061cfc39989c68507138416a82b5136605b20e0c05d000e10940e0822b862239520e0c05d2a89059eaa28e4281ef4c740e0914481cf01740068007084a059c0738cf119ce334407b87ad138e2a920b3c05d000e10940738ce719a203dc3af836921ce0c4ca6340f789b21cec10f82d909e60e642db8f6919f1039e0ff873f0e761c3c3af818702ee53dc72a405d800e109419c811505060174115926d1c3d01ce75c8e0a80230cfc3a49144800f03dc03980e7000e00440b3828910610586270816085130cdc2f885f3061e0cc40bb8288866325dc6a5430f866e09546af4289866e25dc1548d650c6e18c42a484a90c3215d44c787aa82cf03dc039800701ce0044006833702ce17c42f98d5712ee35520c8d3b303fd059e8c28d5c82c313ec78b8167164d03de00880e7000e03dc0ff8739281a4c4c0068f430c7619bc0bb8d9d0a72181c0c840f783fe1cfc3998905228101ce0738007002201cc0b080f6837f138478b8eb508364eec317416183fe1cec3af873f0e1e53dc9aa8da10d4e1c8c66f8f251c9503de0738011000e01cc0ff873f0e1e4d548b881ff0e761d7ca7b8e0280e70a240738011066e03dc8b881612166039c008800703fe1ce4a06800d066e0ae419c86a70d4a1a843128eb919be3eb41a1830f066a352c485807302ee2904198833d037d0d0e15c881a866b184c3068d26861f30ac3098c2081ef0cdc14480e7000e004435380f709c21c8c8de828f9a0e183c68a40f7a2e207fc39c940d26260ae4697817701ed0a260738007001a0cdc3538289051e343c6a4872301f234c2147c0e7000e0ae4008828f02ee187a147c28f01ce004400382b90c3d0a3e0738011000e07fc39c940d13361cfc387931305120034353818b012e36a4391828f08ba22f4706428f81ce004400381ff0e7250344cd86a70e46371435383b11f7d0a2607380070022003419b82891aaa38fc0bb81ff0e7250344cd8e5a8513003419b86130512343c86e8d208513039c008800703fe1ce4a06860d001a06440bb8e408323266c7304007801a001c0c88267955e33aa128c4f1276a4f7a0c8c19109c2003400391bd026f04dc65e4191801a0044073800722e2332a09bc60f19dd001e0738011000e04dc0738011066e45c464c4167870a53f209bc0e700220cdc0c881372076)) (q (ReplayFast.packedGroup 6 0x4b428a407d862601f419e8e9906d21d843ed929b021a2a0203ed48b06260804042872f00d601f4245907f025a1b1c394929b0fc21bec0a9860d15451cbe18986c70e52080433a929b1d921f64148873b04360724a278ce908c233ca363ca9b1c621b1c33a810d229d1ca63068e3a8e4b0ae40e48e9e8e2b34642f98d648e2740cc3564495892a3fca37ac1cf039a09ac25a46f382220c8634c91dd1e9e1f642da8643064116ce08685b323b91bc679d95008233046401746ed97f2385454d806519f51b2632f85e28d8f4a6c3f086fb0cea522c10080851d920a4410d806b00fa054c24586b7825a41fa358c345245d1ab6a438afa8caf043487282d48c13153448846019c1e49145f9456586a654f42a481771db50b861708db6864f06bc2ed42e18c222c4a0d7c3270cae1adc17081ae8ac3152415b953d0fd615943f742e1a6721f643f0874b0e660b841a98971245e210c2a1861902ee18241918a4f0d8e363c22286ad0d911116270853d088a3aea215c19d0db106be35b8657064e4ce43ec86ed06a648bc0d7842b26721f5c1a987d90e9650f40bb922f0c321f84399929d0d623662215c74b065e18046d541afa6721f643a5832f287a05dc15f87d70e8619dc1a982ef12e248bc2488f07032e15cc3048d810c2a10ac30681af0ac21c5439746ed864e195c35b93390fb2087c39d8cab133e2df418d8a25105232b2193c24d0cae0c9c35b46c982ee3662193d3390fb21d2c364884316ee0c9a36cc4c70da314fc2c746c9a36a325235bc64f1b5d1ac61a9953d0d5b18542be8b09095239da32bc63d186d193e3068db88c7b183461d40ef826603ba311c1330aae1ba230fc115269d18260bb8d9a849b093460f824d1fda3252126c24d067e210461f4607838608ca2f4c4d52a85176e0a28dac8b7b3dcc29c45a78b4e32c22d5c4e10a31169e6d68d9314a62eb433a95408af302f40cf457583324efa2b2c73b0b660b4a2b1d2eb1fe510d65d6901922e100260048434870700241c143e380120f8a1c0c00907010d0e00483428a97002460040f3801203ca29ac009207106fe00481be850300241404433801210ca299c0091f8d147e0048ffc8a330024a1f44f78012274a279c00929e113260048e968977002456444b980122c5a259c00928650e9e00483a68593002416444ab801212ea245c00929c10ab600482ac890f00243f444818012276a152c009054911fe00492cc81930024064402f801200ba23bc009252d01c603887d488c704540878a0684c3027c1304461a8ce1ebc33a898288bb185c58640f181e235da13ec10d04f910ae33a84d7057e10ac2d385b10c8910ae33a84d70d2a1f6410f90210b564bca1bfc6111b6d0d86185845c81ef03dc050801b25a90c2e30a83d285c332c43068cb480d312a40344135826a35dc3068d7a828b18346db41358c2603c63078daa818b30fc9b78b14818702a47ae804b0a0102e66c584c91b5902b65d381151ae101a6998857c80cf0ea442740598406529a007c9d90289002600783250012019c02c4009801246e2033c319001d0026007800906460c3418c8811113a22a4437406582223d0a010c02105c9018e2a1928e8043198c844401fa61e1954844401d86d2120c06b826b0332004e9df86170061003e009800900d2018c00e800f12762744214842b06fe504c31692a905c1003e0098009001e0dfc8dc892900ce01a42f28619001203c4115922f026a2272007c013003e002405c806900ce019403181a7004246e449485e51f5e475489a901b239218640c1922f091a003a010c0ad00260314034806700c6008421584a9098a030c2f2844b0c5a0b8600f80b9034e004c004806900c63ebc80d91c9239a46fc24387708187272c4309338803b002436e892906fe0072009c00900264c3c34380c312760dfc25540c38186004c987868906c21a1c00f800901e201a40338065003a0dfc408889d123a0d2c099913d2292172c8a840138026002449a837f061506ce15b935e803b4c3c18f881c802719cc9a58013003e002439d821f003a0b84408892725ee170c18592b50cbe0724867812b05b2044448d401d80260e64339801f00d2018c00e8811103e10ac1bf83b5095202b440a92f325f63e7c40c401d8ce6007c05c8069003a11841bf81b288c30024493891b0776246412a861729590c2e00f80b900d206ce03381a7236e47242e591d4803b0e64078800909d61a6400e837f2a46131c743854308c624ea00ec01f0172019403181a72a0613d2009c30b0026118400e4163867e545494a401d85c2007400481630c26246200ec01f017201940318fe5033e541a009c01f01720194031801d0026067c0d942e180d2018c21441638cda058c4be854105c21aa2230c5ed0b263dc43ec87b7073216e430986150c1a0724004806900c61184215892e88c3118441e8fcf0672464a230c461098a2112185c01f00d2018c408842b098a0c2a00fc313003d118e3eb87e3253a1d441b582910d59007e23180c300c6007c7a6847703c60aa43b9447788c65494a564463863a016603480630856133402c446185523f9a02cc06900ca228c02c437f80d2018ca54430b8c26204a184c53d0b0d03c6078891685eb0dfc8a640f18612240421289130ce20c2c05680f109520bd42a192fa86130c24185c46111f1) (q (ReplayFast.packedGroup 6 0x194376cceb1cb62ddc6aa40658de619cc213831300ca0c1c37640658be201943e38b7711b2004a3e3c7c7060e28323e3cb77199a4ef451640658ce60c345208ca11a6601941838b9c8de7109c0388cf5084e01c41868d5f16ee399a2d9c6171bc9109e03885ed084e1f5403885ed0626109c3798a9f0f461fac71b85b28de7200c54f44278bda01c43e38313151e1e8c3798e070f922a3c33886990fc21bec4058613021a377c0aa84c5072e0ebc03582f3084d1bce2f680710ce21bcc3e447c786261e8c2f985ed00e21f1c40883cd0026201c3048a7c90230f340098a6f248a0c1c50747c7862617b4186807114861f1c33885b29017337c86c47eb99be1faa403ccdf0c26298a401ce19277a1f523f5c6131bdd1fa626283af1d591f76a72947a8fab0c1c5ff47c9860e2faa3e3c307173d1e8e03885ed0be636d403885f30bda32cc2f985ed00e20c346898345245e185430c80bf161d154604287a280274ce43f086fb202e1f8c3a887330ce215dc2be8ec906d2154c2a880d7069a004a3d1c2ad0c6d1e7e7a982628f3b0abc04286371dc212640ad479789464c6a3c5cdaf0be2399a144c2891c7d178631383f30bc11e1e04282a51526032237ac0850dea55623c2c0bd0ad91dbe33586650d3e13f238ac0f9005d1ade335847709e51abe25f84cf0191047e7ba811e8a430e6497945199eea37aa08fcdc51785046608f81188a23150427184770a6a0ef4281415b89a2032207ccb1d09f9032e83e83ec80fb02140654071861a01f4038830706421b1c5bb85108197131c03fce8705021b62038c071062601f416882010d1a032c38a86710ede146407c85e50a42056c75f807f0dd5146606586b700e20c4c03e876f0e2a4ce43eb929d0ce20804468868d010a186431386af03060cf42a1950102b63afc375866b09c22c7c0b9848b0a32428c29446eb9a1217cc69946b780fa1c5410080710d6e1baa3b9c6710a924bea3b7ca410be628d235bc07d0d6e4ce43eb929d0c323bcc0ad40cb8196080403886eb8bca0fcc04284330c61032e065854b810a189c3148433010a03241f6c4d10c6d056658f83c702e5032e038807d0d1a080406580f90bca05641f685218a86148445343ed80e20804a5a865f0d1a14a417d808500e208042f283f3062610cc31984a926721f8437d86710dd64ce43f187510fc21ccc1b483450afa32bc2f98a8c82b301c410080cb0bca0fcc189807d05a208b49de86d50ada01fe10085e507e652d4325865f26c6234434680850a520504219851f00fe3b7c2a5815904350fae31982310435032e038820111a2021430c86270c520fb4917818326720cf41a7834d0fb2540439d83eb20fe03243bf80cb0a86189c46885c50ede05d43b9477f8cbe1474a8e47739eb63f0c0d8808d12a90fae03886190306150c1f543eda776080403888d10c4e01f4189822d0de24ef436a83ed09c219ac3b7c68d00761492397c54b0a010fb603883eb85ee22aa03fc055283901f60388201010a0fbc78683ed0c5201fc0644071861a01c41f5830700fa0c86a4b8b9c80fb0c341f58071060e1b1c03e83210c3248bc1a2851196fa17cc5c443eb861a01c41f5872f0e2a080434693390fae1dbc30c80f90a22056a3b7d3390fae4a74397941f02b51bd631480c887d701c4186807d04020c4c37a876f0c320c861f583208edf48bc1a2833d26721f8437d86710dd628b42f98a248e9b52ec53846f5845a1d340868e99067a19d494d88070dd50fae260862e86430804346936301f2178c2f2864b1fe501c6038830d00fa4f1c1838abc80e30c84186807d278e08041f683130ee601c433892451a662bd451c81cd07d501c669d8a471a8e35945809031039a01c2190c30d00fa08041f68313099a0c8419e86f5142e4ce2190c76f0ce208041f6830d00fa0c4c99c87e10df61dcc3c2877f0dd60c8453d4785861a01f4189820107da1dbc3b993390fc21bec33890f50eff1bac894476f84020fb4186807d06261bd61ff87730dea1dba3b9c4cd0ae20c2237ad29b0fc21bec33a8771064229d40868ec91d32055437a91dc86430454190477195360de470a476f95024ef46fd43ed8c4e0fb42f246c7976a17cc5fc407d80fa1b1c18390588d8f01f4363830702ba18345eb46c78d8e01f43b7830720e91dbe1838bf88e5f34fc2f98d0a8d6f35542f98d0e80fb01f435b871d9a7e18346a146b78d6e01f487586c784021b1a35bd09d00fb0c4c03e871d0d6e19c439785f30b662932397cb7719b11ade99c87e10df619c410086c70d6e17cc6e346b784022a34086953f1d32054415a833d0d6d1b1e99c87d70f224a7433891c71f82153419e86c68e3b01f4397871d0e9b38c42f98d968e5f396c2f98da88e3b0c4c03e929b0fc219d411685b31b5e043486b46d59b1a17cc70a422d953617cc52c407d862601f499c87e30ea245ac1ff822d0da91bae086953f02a20ad435b46d5a6721f8c3a887e10df61f6439d86710b8a0b9c1b4834f0daa16cc3068a7e8dab17dc53d87bd021a4a44375813902a108b699c87e10df61f5c3c8929d0ce20ffc2e2872f045a2a4438e86190da91c7633887910402393c07c83cf20fe04b428986432a7d1b569178345155d08b62fb8a8d0e3a043436a91dd02aa10ec116472f84023f042a686c78c32393c07c83cf20fe) (ReplayFast.packedGroup 6 0x16321dfc2b117da0322050c04304aa0282076c535211102860508043006e1a7431780ed071314f4252858681db18bc8a5853d01da02149f08477061a54b4313838881db005c1e080ed077d1a76021803701421304183952d061a54a404293e108ee0e2484484c1098e494c042853510961a74a7f863106761b7c3fc469daa02195e19d87f887c70eac6f6861716b50e2633480850b321bc4279413b9b62184458740edaa5a19a404292f70cbe1964329872e8143010c12a80a1271e0e22050c043006e0284304830d060e0e2426881e707c618c407684c129fe04ec0f380a925ee19843299537062640ac07e819f0aa903b6260830d0cd2021434780ed0282132492a92f7254210ee17b83a287c7130404284328713010c01b80a10c120c1c1c443ab8c1e18440e543898b8604ee1cc813a81431a347b4859904021dec1d580a1283504ee1f192c3022a4b92076c68f098e0e22050cfeb014218dc99a868f0b32178422e87cd02cd02862cc80ed0d1e1784042815a806f028401b8043010a0e9c00b93e108ee0ed432b813b256a10ec27f4657814200dc0218085074e00aca0a83b5002e4f8423b8eb10ca6519432b43e387c61f6499c933a8143010c12a83070141195e2e182170f7d028601b80430142178e96185b3a48a4b922cfc3e32695159e9618de126763d2c97d951315c113b6917934b09971cec10f84f5299d0f8e10f84f525c90d0e972926b25850a3e1da8342840b1a643ec821f09ea477493c815c84074d6c27640ed8d1a18a410285e281430ec48bc8821200e13142cd90cb00b354c402c847523023fba02cc0a1266a484201bc05904060c4c2b38307006e03b4a8b828f127236d46d4893d0ce60072147c5f109962a7c72e87af0fb63a5432b403780860c4c02c82030ace068c9f0808507c60a3c2cf85b32a5a54a423b802f0b4e1a74528892512422eac01b8d908d3b4ce43f087330fb21c2c2bb80130a9a29322d9c5b314a2360c9de8baa8b67049499c87d90e16004c525846321d90e261c481db0a564bdc1c2845c8b3f4ce43ec870b1b4a004c52a43e380860c4c02c82030ace068c9f080850be2167ca96952908ee00bc2d383f923920f8c205901a8b4f1a3ca9d459f834604945e690ec8acf0abc287d50b1dc1132e2f88e5d29b637ba257c5770afa271c25744bd9b0e49145d7445da5ee2d142df443b81ea048402883be834b53940d2442da582097a1f5c68f09c21dba152c2a506f50db619e836d291e48ba1a1d52d010a4bdc32f859d06850efe04285c305ff16fc1e084c884070164021831304060e04a98830d03460c1c81583bf07c6541c07e82ff085a086c0f1863709960faa216c2b105520fae050855487c7085c04182110432170ca7283ea877f0efc2f88a6f141e43d453e43bf940e293487a8a4a871724dc3088f0a87030eec49591bc84070164021808527c254c41018141005e1324181c3ab25ed0966a9683bb08724bdc2ce8534840719a404281db25ee0eac1df93e1036a0f8a0edc59b027d06d695887010c5d03c626584bd019103b66b485f11a31016602180850d1a3da47f5859900aa0164076952d2836080c10684510d6d03b6021877b00b203c402140cf817a069202cc04300b23da47f580550b321a3433480850bc203b418980cf2a5a138422584f31cfe53b4a7180830dbd03b634685990bc201647b48feb00aa02141d5848b062603b473f845129da011a076c0550b3219a404281db070101667b48feb00aa166434685c505ce021402c80f1036a54b4a0d8203041a1adc017856b280e4edc73f869d01da1ad41fa83030ace1ea412c41b58ef603c67b48599075654ba02ccf691fd601542cc868d0cd202142f08059019e54b427084f31cfe0a943c3863701ca0d5a067c68d078a0e242cf83f12776149202ccfeb00b2085c2284059810a3da47f580550756122c33485990d1a17844d994d7070206d402c877f0c5241fc064836d21e101c69cf843a80cb4ce43f187510fb21d2c1a28f4b2a224e9a021c31301e20194021830d00e21a4c06786cd07161e2c03e842d060e0aa431885a70c3217c422e438b8a7a138458f8ebb02e601f438283c702fe04841c585691e8e3cec73f445d8d6233d2216c42d0be211746bb442d8b662d4a078c5f30bda010c032830d00e201f4189850f019f02142388579086612da021c0cf00ca03c426693c7062601f402183071ef2049483b842d27a64ef4597809b1b7910b6530809b13f1010e7ae80430859033e03280f1278e01f406740f18f461f1c2f8806500fa03c23e3c0710f46383c922830717e51b366af85f11a21182674784c72426059a287c6131af111ee2f990da8877183c6f2442785e6502423d43dd96a61844731434fa60e535a032c4270c120c346aa80650f8d00de94d87e30ea20da41a7834d0fc21bec3eb87910fb21cec339810d2a7e4a440aa843b23ba3e5432180370d9a14241ee855d0a1d1f1e3e38a8d1cb604341888cea8de710cc10d4065884e182437985f11b4601943f487c99bba183c72c46098de619cc2f88427061a18246b289c31382007634c87e30ea21f8439985770afa007476440139312004a304c6090de619cc7ab460980ca1bcc2f88427061a34443e486091a7d1f2666f8d230c1e35823e3c30717d11cf62a68f550e7a15da032c427061a)))) (q (q (ReplayFast.packedGroup 6 0x46ca032c06504aa01c40d7406580e212b41f2838100c90f961b08071801201c42f985f117e609542f883e4845b2c84692822d198101c6259825500e2002412a82370be20f342f980371362320423d8677056e54fc06285a8897b131c1dd939f23f64af2259c06507ba00242f8952927c2021423b83e3237a01921eec5f10be600241ee4435827a076a032c4b300ca002421a8d870bda09546c244358966019400484bd0bda095421a45ab822a4e5a038c5f10be6002473182a900e116a654a83230d990196259800904aa0192259c5a928a216a492284b28b5317c400483e50be20024922872f0c22385a257c5f1001200dc257456598761844563454b8cee1a643f187510fb21d2c2a5856523822ba22b2c61102c633f22a5cd670c222bf2257cc890c222b4a1f2c15d0c222aea032c5f10be61802004c06512ee00240d7c037035d01961f2800900ca4104256c4ad1606183c58844ad8c22185c6bd41599d763b440ac43e580120d821b6cf012869031694c87e30ea21f84399867706d20d1c1a48ec90afa12c425693be801300240628085055218c431b815b8c4e18a40ad42d7985226fca738004818b00244bb80c4856b19ac2d5422b9f1e086a062c009018a17cc01b89ab017e186491780371aca3aac643420d8a6a3ae2062c009018a0024aac862923d2189c155833703b208d412f80df0f0d0316aac862723d20a9c87b80df09a6027ca2e91e080130194062820d04563da401b8feb0012152c1b640099ed254b47f580850b321a2c75d85e100120d7473f422b841a03147f580651ed200dc115836d0c521e72115cf692a5a3fac04285990d163aec77085e1001218a41b18e7e841b03147f581e5018a3fac0e480650b324fec1bd80c5006e0ad4032859927f6083411582d68643082c2f242d7806e031415a80650b324fec106867105ae18646f081cb29a2215c25742d79ed20db47f5422b806e0d742cc93fb1fd60724a96868b0bc208aa15ac2b505ae031215ac0c500ca16649fd8feb006e08340f286711fd607242cc93fb055e18dc25485670b324fec7f581c92a5a1a2c77085e10c520d8c115d50107ca0ad411542d79fd6072403281e50b324fec1bd420d989a185c56b40c5818a00dc2f9877f13563aac35640c586321ebc1578abd0cee17cc8fc86990fb21d2c3188619018a18441208e6b065e33da062cb5915ce0d4c9174065818a25dc0628feb03ca0192101cc531dba313a032c20d018a3fac10181c9006e4ca48fc8c23181a2b2c0328c5c8407031441a820284574ce474f92c28407031410680371fd607247b4839906420f641b6861905ae08ac10191f909ae2f6a115c22b23f24dca22ec61102b90db6318820906d90c8619d835d1fd607247b483990b3219a434585e11cfe16a422e92a5064112ce6c4861116090db631788470bc908360628977018a00dc7f5836d055e18dc2548ee10c3207940e4820d09664e7c97244b3885a47e45e28bc928462f4a106c0c51fd6072401b820d085a47e45e48bd3170215945e3442d9596184462c436d818a25dc0628feb03923da41cc803703ca0abc1b6939f05ae0dee8fc92c286db03147b48feb03ca07241cc803706410d5e1b1837a86430b5c19091f902b90c8630891f915822adc55a856515510b5e19082d6841b166434585e11fd63da402a8669273e0f1446885a9041a0d5c73f42d798320b5c0ae43218c222b0c55382d785720b5a0cbc42d04b5031601b80c507b212cc3c581971b5e30dc1908d110f8e1a620cbc78b0966031401b819706da315436a87a90dd50db6062878b06da38c43b89245063a1b1a1b6c0c509661e2c0cb87e9006e0f6415486990fb21f8410f87eb0e5a51241b68d55273e348a3f5d1b51a7d1fa601b8c6305524a6c3ec87e1043e1cb4a248c79273e311a0cbc32106460c640cb47a985520db23c5c0370be606ba259c78b09661ea49d291b50d5912ce18c878b018a00dc1ec877f157a1a643ec873b133e38421f3cd651cd62d6467d822d8442203a0cbc0371c621b54363822d07ce321a062c4b3032e031400387d583be0aa44df82631f1e517410d47c78fc61d4411586f58c32509ca5244b3863a065a1b6d48f04550c86aac91e90c4e0db43fe80e90de9065e0cb86d5248a1b1a0cbc4b30f8e46d406284b3032e1f1c699832126721f6439d899e8f8f00dc31ecb73248a31520cbc007032d12ce0628007006e17cc0cb863d236a4ce43ec873b0dd6267c1904197810a55648f482ab0c520db4259837a818b065c06247af8be61ea601b877e832f0c6401b81af0be6065c3d48afb23822b9a3d4c037035e17cc3088d610f47470467b4197806e06bc2f9877e818b065c36393a5006e17cc062478b8be60c2a3c1c6271dc1065e3c5819706161e0a3c5c1970be61e0e55e80370efe0adc3388f791e9d065e0a685c5006e1e0c191830b175a065c61b4783829a171401b85f306461dfc55e8197a6721f5c3a1929d0fb21cec28282b723f20b54356918d0fce53ec97a81972a0a4e0c3c1477f95a21844641477ba4ae086a397cb050be22cc20e5d50f0396183c57f46df89d2169a35ac12b0b86138c27283be8d630ed40408eb70f7d0efe9f081e7005d028697784228087166c2ce8118806f010c01b80a1096e0ac426692dd010a4ddc1df8313061a452c252869d833e) (ReplayFast.packedGroup 6 0x1454289863f0ba21aac6b6447b800e12f4790951315d5010e021872688e738cc54e8d67111233f2210c41f095e107c210842fa6ce183400384279e4218445734421883e1c4c0038f2115d6185467b441f8d260cac13083dc87d318346af42d783be0aa419c82630a7a1fe41ae800505ae4f921f3c8a914c90e3e1fc838f09f5076e2cc81da87cb19ec82743d9898e4af2181c59b06050c0618090548757138c24d43a78d420a82030c0611f610e1e3438386872b1a0c3aa40038816000a17cc39502e90b6e07482f885934b9c8fc42c78c1e2e4a13ac00727fe1a6a130c12304bb1a4c195420f821a28720fec10502a9048e18e812283eb006c04f8053239507460038c911ada3c8468141798cc60b6c163412386320e9c0bc88050756083c0ef833903ea07f4172812303a107f612e826082f30e9c1d581790d160fbc7d981d1867226fc0fe9535046905e60e883a7060e077c11b82d10b8a001c1ae89bf28ba05e20e8c3a7060e083c4bb81c7028e26fca2e83d882f3483c92e91f324ca06ac13a804103a23f440bc4261867219b4829826105910ec61cf839d14b50eae1d383390fa9083e1d3833903be0eac1d841f583be517410781f487b30d740039167241e497417589ab0c1a51021d8c2a9054a3e3c13143ab80ca0eaa050c3af0a82130c050847287570e9c0ef8339137e0aa4a2e877a874f20d418e83a680ff131c7a0807e874f0c641cb8b551d1e3d049cf862708650e5e003837b83464752163c49b058e046432482c886873564714888919dd0a3e09989791e790a261f7868b09c240a476f425d87d214ba103c53d0bc1047608e8eba834b051c26f84e5211101664c4801c80271a6476487d905221c2c9b2826280132a6c50e834b1481001e01b8009002601641478007055226fc08f84c5072e18cc885822683430ed42e1400780260aa431b800900264f1c14784cf097e001c19183370341001e00484c500260aa414780590cd600dc349808504aa069410381e103b211dc12e86a10d4e001c14484fd260e1a44a61425d8026002414782a9098a06942678197897e089c0cb42079f421afc145825d040e00643b3428f80260aa41478636851311dc1448121005e0e941c14289851213f2147c0130012021405f86290d5d0a264428534840b388414441fd8552077c13189bf0cda0a94a2e9053083e179417294dd205d0366154897703c6432c90280d90d7e47a4210821a81b33e8435f825a80b3004c0048059017a133c2a8405980b2004c86e800880b3004c0048059097e47a415480d90f2e18ca02cc01304aa016208fc2a9067207f44df405980260024147805921ba03660098693006e036419c832a81b3004c08f82a9006e065c06c81fd8d7e077c3bd411f80260aa406c866d067226fc0ef90530f3e0b9206cc693006e0caa02cc01300120a3c02c834301b20024009803707b20c7415486930c621864315828b023e3e8206cc00900260d0c02c828f002600dc1ec831d017e186406c811f839207f4917811e83fb00dc4d586130b6218341028dc1022a057206cc013017e002404082a9043607f42ef80d9134d0d0e02c8009010213145df8009098a0214a9a80c8854b10bc10d40598026002414782a9000e0a9402c8197044e069605f801280b3004c0048081063a001c15293c705520214262863329663ab430c81a5044e0e6412d81c901e604f48388105006e50c434c84ed0fb2016426542a581020aa4042894b07de1314a4080d9038e3c8c131820b09750a3e9e38337064616a40d0c08503425562116c9871375072e339822c80b300dc4d585ed130d004e00483e50026133431b92dd2296128c02c94e5094a0abc34e4059899a4c6a009c3e50012004c02c82a526750686a7f81a0802700241f28059054a00dca188343076a4ad42e181c9074e0a3c01b86990fb21c2c00483ff039637841bd83ab0026287a1d3c343001201641da85c303924ad41f287dd054a00dca1880851dc20abc1918637095212fca7f81a10d4e1c8c2b3434380120f9402c8b55054b131466f8541075e109c1cb405980b24cec02c82a5006e0f94a1881cb236a1a643f18751006e0eaca7b8c1880b30a941f28009006e01641a183a70bda12cc64643a787ce321a1a1c00907ca016426282a5006e11ea02cc4c5010a0e9c80383b100560162152c31900125234152882b03920d0a152c009291a2d520d0c1a10549178634583ef09c240a475c45b39a560cfc66345a98f061e1a259c5a9213911ee259871287cb0f9441a847a8a97087c97992e489672884257447b896611ec00480370a9616a694c8b550fae131494e85a9052218cc30c918d29120f9a2d4d2990fc61d44a52836707ce18544c2454b806e12ba259c47b0e2512be2578ad10c1a2b52257c6110c2a320a23dc31907cb00241f29179258600241f29179282a16ca1f2cb55001201941f1d33325ad01c6565861518a9019626283af01420e5a004c00900ca0f8c03884ad001201941f1860900ca01c400483e3027619cc18c83e50c2220fc41d8b0b003a2bc21f2c931125a369c00e8d1480e30024032807107c700dc1eec339137e077c15486bf04c6086c18e8f8e845b19d433b8c64835f185c3078b5a80fb37b41168c4880e3002403885f107c501c603e84af07ba17c4032800903ca0c7418c81a30a96)) (q (ReplayFast.packedGroup 6 0xd403b80d30539047e0828677000e010e34b87d90e76010a050c60d279d01f608280438c1a4c745ce40218c1a2832009c00700260084617855b1efd00861cb80210086004c1104043898e3d040b3939f1d1e4ddc158849f01910086009800704aa44cc3068c87131a3dfa009c021002646d40e8401d969e536c5914013803a004c003867700421a543ec821f148a2bfc0218d37021e13d41cc8615256a3582021c01300422bfc00e871303ca170c1dd950e803b004c003867700421a543ec873b02ba4c7413a8f028027008400e804304ba01f40ef800d0cee46d470e8aa3021e004a03ec25d03be010c00e800d05523cc433b80a102f201f417240a18cee00840218255000e1a543f187511ebe4eb2021c01d001a0aa40108a45000e19dc34a87d90e76205c0ae81df04c6025c38581891a9e05dc65240218cee097401081e50b860e6409182550142001c02186110c1e047c304837a823f4b942cf810f13e1010e0f280430c22183c7908adc8143097401081e50b860e6412a86770142001c34a87d90c22087c57a895913d9028612a81e5008601063089518804310bc010812300820f72010c60d01424a643ec873b004213ac0038f79263a3c845c440a18042001c33b860d0d2a1f6410f8a411052352a020c2a90f76047a010c021000e01043068f21199901f60828012808344ac010c25d000e0084020860d084d0106389802182460f74091801d19be047a00ec021003a010462c8a1f06f2319a020c25d0246072c00e8021000e1a543ec821f008201f46fc8a7f021e13d41cc92b480fb097402081e5000e048c0e5801d0d2a1f5c3a1802100fa5134362407d94e2028469b4041803a0104717801d00822e84003825d0246072c34a80210fb2010403e92d68083008400e825d0246001c0e58695008208f400381cb0d2a1f8437d87d903be0ce415489bf0d7e086c907806b0292459c17482eb24ba09842218a7f03fa0b92130c4d702661f3c54e8593152d08f600381cb0d2a1f5c3a18a711bf202864448cce80831f6410f8d37148a3d546a1401d80420074050825d024608f4020800703961a543ec821f256a0e64a5592730aca098430892f31599098662783d718ad08f6003825d0246072c34a87d90142008410f81f30c1a28747aa8c6283e7183462a41ef89ae19dc0f740a181424a643ec821f04ba01040f992b50732184497984f5021e27d20f9c04101424a643ec821f0c1a18444fc8f551675074e1eb8f08814309740918021003a001c02080a1256a52ac9398611160a2ca41eb8b308143008496b804184ba048c1ee801d800e028412e81230082007425781ab83ca401a00ec0a1003a183c621401d800e028412e8123003a01040e586950fb2087c13084ae80830b4411b81df055226fc35f91f3241e48fc0d5826903e61c6c373860d03a50076020800704ba048c0e586950fc61d4405080210c1e0dac6208291114a22841ff939f003a314a050c25d014208f412a81e5200e18443078b18847b010405080070c1a3c8466c40a18082008412e812301424a643ec821f000e0a5c13084d725321f6433b82d7057e408411e859515290b5e3068a2c852f1d342628a2114e9098629092b483e318444f341ef8b2e08f41eb85d505d23c22050c007026605248b34041800e0104612802118462864a1686950fb201f610f8f548083098402040598c1e3472020d42d000e1a543ec821f00421a4c1958041256a0e6412a814922ce107c09992f3147101060038021285a1a543ec821f07d201041cc860d1a7e4bcc69940418d26001c932832b285a1a543ef872103e21c4c168823703be0aa44df91f3247e1afc0208297241e1cd40f792d8804301f4050802105ae01646488b771831016616b802100fa0ffc13081cb000e1a543ec870b0cd618343078c47075e016409583430cb64a9202cc8af00b231e21a1c4c302561f941c9830885af42b4010c07d00420286349832b03ca0682010c02105ae4d9c16b802100fa0ffc13081cb0c1a0284308885110a600745a640a1804201f416b80a125950b5e03e83ff04c2072c21083431ac22a5c4dc89b705ae007472c434380421c4c13081cb00fa008421083ff000e1a543f187510fc21bec1b58369068e27f40038133132a054c01a861509690b5e0d280070266459a010c693000e098403e834306560ce40ef8f65028e00841f3860d148204cc239402183be0ce40e586950fc61d443ec874b05ae18340109043145900867b28147026600840d1913680430084082899485af0ffc0e586950fb21c2c16b860d12d6016471341f18b2e18740f8434384ba0ce40ef8f65028e0d0ca57847385ae068c89a434384c210840e580070d2a1f5c3c8874305ae4704517834326063392210c0071a863c8466d441f8c222bda1f3c60d1a7d09d60ae940104ea47e481d81c9020a1c9c30b83e680fb097420f842103ca010c03e943a8443183ca1c40a98c2e2b5203ec47308420794021841f04c2072c0038695015201f43078d0680fb07940218261000e16fc9f08be30c1e01f464b823315e6347411083d7244502a63f187510c1e079402180072a5202a49f082331e422b741b5829113c911ce003837b08420794021841f08e612b2021c8df0f62010a239c2610396001c34a87d70f221d0c239847b1a862914a5783d7051e) (q (ReplayFast.packedGroup 6 0x1f84399867506d215dc897857d04d6120c2a7800a807f00741108255007d017e0bb89c706b1010634d87d90e16473c278818c807f028400ec013063a00fc020815d056e001c33b805f269e0414031920303921c9c4998167003900fe020815d00c61694003807d007e544c020815d056e001c33b805f269e041490181c9003a018c08a81df16650076084801c80fb017c02093fc807f19dc34b87d90e764bfc3f187510e96058c01f401d8082017c031815d0cee001c34b82b7269e04143ec873b25fe072403e87e10e6600741228ec8803b4914599872701020074256407d95fe491469b87272a1d018e33b8063000e1a5c3f1875100be010403e8369067e33da03ec0070c2a3c8457540638e26017e0848063046e010433b8013000e057415b805f0b4a074403e934f21a200fe33b86970fc61d443ec874b24060adc9a7803f067e4a54799836680fb004c020806302ba017c0e882b70cee001c0bc405f8082018c03e805f02ba0adc33b800700fa1a5c3f18751269e04541b4833f199d017e33b80070d2e1f640ae82b7269e04149018c1700be422426a87cf0b5a1e8a02fc15d056e19dc00386970fae1d0c02f87d90e1608dc3498327238207f4677407d82ba0adc33b80071ac201f40bcc61f1a6d01f603e82b70cee001c34b934f0fb2041439d908925fe135480f407d994a150415b8677000e356434b934f0fae041494e8eb91a8641346b6406384aa0104031807d0082018c00386770d2e1f8c3a88f5f1be501f630987a280c70954020923280871c9c1dd81dd03d20e0a020c041000e010c30889811d11010e12a8007008218344d58e888083004c18e804100c6001c03e8043193e19dc34a87d90e76072a07bc53f0db2131c743819b01ee111a03ec255008706c4003806300821504270807d09f9010602180410cee001c34b87e30ea21f5c94e933b0dea4632020c0410087095433b8043000e1a5c3f187510c1e18347af8dea8247024c04788e504bd010e009831d0086001c091404382f2018c75d810502e6004c08e800700860eb422781ef801a1fe41ae800482f305e494c87e30ea207bc7af933a83df09540bc8007046e183c94c87e30ea21f8439986770c1a37546ee8949128e0da4897857706920d1c2be85470015036600680d882f3010412a928a80c704240314081876a419c27f40638102086c03180c59e8209540b34063818a02040318013043608f40bc82590cee001c34b87d9043e18449948ab303de40fc97942598cee001c34b87d70e861f6438582b700be18449228b0503fa2cb211ec2550101086e040823d018a020433b80070d2e1f6490181c90c22183c2e182550732152c58c41ef8cee001c34b87d70f221f7c390861126522aec0f78aac818b004c062808104360eec36c83d912fa07449b5423d84aa4b0a062c0c50102018c003821b047a47045c1423d87763da433b86970fc21ccc3ec823d17d62f742cb84db20422e1a11ec5770a8a47045c2421b818a018c30791c116fd03160408677000e1a5c3ec873b24064c740e48105018a077e844865f0b7d031603180072406072404081a10cee1a5c3ec873b263a041439387d70e860adc02f86110c1e077c6e4893f018a35ca0efc67700c6183c0039203039202047f581a10d2e1f6439d931d020a1c9c3eb81df1bbe374c2cb84db2711077e30786110cee1a5c3eb8743056e017c3f087330fb21c2c2bb89890a8a03146ba4081810219dc03180070d2e1f8c3a8860d0d260da419f905c810302040318677000e1a5c3ec873b0c1a077c11e931d0bd24f020efc60d0cee001c34b87d7253a17f4302918d101e33ea040c0630102077c306861106c2214c5a688510189077e11b808100c618340ef8e2712d625b40628d9283bf183433b80070d2e1f5c94e81df043608f68e08b88843719dc34b87d70e861f6438582b700be183410d91c119d5086e11b81fd931203120efcda327ea36ba040c063000e004c0a683ff010201945aa8237055219dc832923f01a6520c36993a905320d1c134836d243907463d881dd0a2246f203bc7b104b1018e08480630cee001c34b87d90e76095403b81cb8c22072a0b3c1671d1e4e7c24f843283972aac4cf8af480ef001c03b80630cee1a5c3ec873b0396197c27184e50b7e07241df92ff10d9072e39d860f211246f4082931d1725018e08480630363001c33b86970fb21cec3068b9d133e34ca031c077000e19dc34b87d90f36010c082908909aa183469f8b9d1a964a2c9e0860300c63a1a021c677008501f633b86970fb21cec03e407780ee042618e801280ef01dc00381cb03a219dc34a87d70f221f7c39087d9043e04245cb8b91172a4bcc0f783991ed22e7a084c5a50cee1a543eb87df0e421f6439d931d25fe072401f86111fd6267c0848d091a5a23fc69a859707ae06c49c441d1839607443078b930c220eec8658aaa83a3169400386770d2a1f7c39087d90e761f5c98e92ff020a07243938feb263a00fc308860f1a0e23ec68e8d250b2e0f5c9c481090363175426e86b303620d020e5c0070cee1a5438987d7253a18348758d3f055235947e0854d023f18649a092fa80ef004c0038077023e048c0bcc4c51421048e33b86950fb20b1c39d899f1a35047ea0a86b080ef004c0038713023e08dc1ff814d01020aa48919065247e) (ReplayFast.packedGroup 6 0x4c3a1efd2ef07bd0a3e341828e8807166421a43838cf61fca1bcc1af16a90db63e4836d0c1e216c2a48dd486db0db4723435781760d5a1b1cbb905733bcc98c8772849f18647a840e581ca538a0d7cfeb003901060258382803b100c0d0882b000e0d8c71b86950fc21ccc0d7801d083e01041278de31bde35fc1eb90491bb5093e307845f0afa3982020ce370d2a1f84399841f0fc61d443ef871f049e37cc6f18def1a5625444a98d7f0c221054020857706d244bc0cc8484849f183c7388db9251a398200ec1af06c6100c0d0882b07b20b9c08480070b8638dc34a87df0e421c7c3ec874b0e760e641bc8df3198e2f0c6e88def1a5635fca2781ff0572165c20a83d7021a00742ea824f082d0fa612a833a86f352ac1cc8e370d2a1f7c38f860f1c7639c46dc841507ae12a422b8309119e49a20d7c255000e0d8c71b840303421a543eb87910fbe1c8425681af07d20de20d7c1af0c1e185c59f94d5168d0fa63088b1921fe2c821bccded1bae53546e6436386c6095499d436384aa04241ec8007080606840b083e906c637842a4837887d30d8c6f0860f0c2e15245a341618a7a05841f4441f9ba238aca6d8d9680b301646a1440f89b644c2201c2550805101e0ed85be880704242f1408187820eb404043fd8cd216fc32c86a887cf138475c80f907cd0fa675d8b1f09c20f9e76885a70241089e24c822687bb045479b8f6f0d290f66415800a85330574625881714c909369048e4c845b0a6412683d704590ee6563899f15590e0e1308f53017608d21bccb1b0c22375a1b6c54910b50d9e3c6817a81b303645a743638d361f8477d8de08673009401385a2857f12ac15f84870da10c7e1ea8c0302d505ee0dc817a863b041421c4307860e31a433f8c8a860f1a043418e3481d703ac269404f809e0a82078c0f10c650afe25592c882130c1c08442939c7a36ea12ed4b7177d079605b808282db14f40b683088173097405c41b58862102c7dd41ab906e1e342d14193805e14cc07a852882db526c1744167852605f2084c16d021207942df8659106a059c1ee416d863e0c640058df106320c7c08481e5001625d42df859b106a170c1ae831d035606d4170925d249a0afc20582312095042618c831f001625d40c9810906c608744df94ea8213064c18c831f001625d40b68339137e087400583690ebe1d2c197810882db0c6418f800b02d9064e18c831f03250d8e6828c930e924a5214ec29d10aa257a1a4d2ab24490ce618c800b063e03520b3c1e5200e19b419c90cb21824f741dc865f0ca60a840b382608327002c0c943478c26299a1a1c4a50ae104260848c8e86833b944d1862e867f0cfc822840b24850cfe2088403208d0ba60cf858e85cb3e0401d42d785ae0d4c1a58c9685af302c1a28c208407080c5ae42c78c1a39ba15fd24d24b2101c92e42b18c1a394214eccf31aba0cfc63f42998a1a3ce41a98c0f19350826104863081230ff40489261080e497a130d2d304b5097612e82611c250a5e663809b15dd09d6432880884c30e6c1cf8de884bb0e741cf8dc284b3002c06a423d833e11c2071c0e304c5088e3c08f048443184c52f416382c62a8210dd4471c95080e3088e6e83fb183454c41fba8621a5a0f4c0790a55077e310852883bb41ac44f817883a7115422d910e83a3458c751900a82f305e40e8840d081e41920e8d06108224a0a0e5cdcf1bea155c6ec41b196822d8a0bcd26524c2104c828405380a60f220b3c0a301763f620b1c61113fd044e01a803320ed042e105941a8213183464240f79eaa043c9ac40c7818e0d8a06cc60d169902ce37e815481530ed435a40818992122c77e407d8db2277c26384471d0d01de4e6851f09e5018e33986751a81010633a93d6803b088c7de40138552080411582628017042400e800b02ba0104009806300ee491462c4041803a002c6418041185e184c6258c91000e238c3f18751098e3a1c2a1836b27962372020c013063a018c229801d001631f4617815d248a31642a0924518b222dc45d80070d363dfc3f087e30e661d442be857706d6120c06b819904d651849fb8041020a3ae4633846118e5018e005801d189602a412a800b003a500a005c0130016007403180f70441018e12a860d003a30ac0038c87135607ea02fc7b10e4e237c01fc11702361322005c013063a002c00e803f16e24914629403f801600fc00e861115964914553403f810208dc0058063003a001c349869b0fc21f8c399875100fa00fc42f88630aee03642be8f7f06d6120c5b484b104d615d201fc007003a00fc00580630102491403e869b0fc61d443f087330fb21c2c11b84530d26228445280d906d215dc61a857d06d609ac0cc848309620d54a30875727ee010408980b30312017c62840818016018c01f801d0026001c085808118a62dc487a8c608217184400e800b15962a9c87a8acc81031a6c3f187510fc21ccc3eb87910fb2087c229814d00fa020442f886316d62db49a292f30aee042c1cc857d1efe0dac241854f1ed209ac06b8b752756074c01840818102491462740818d361f8439987d9043e020487492f28103080c62e407d96ce4914611406380160074306863c801700fc1c0803f003a001c34d87d90e7618343088c2b18f22dcc0058c631f9204148f2400b916222bc34d87e30ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d44a180a6816b031421282551be20674318863709a209bc2408619018a095436093e10466150c003937111ba02d2137c0c504aa09d20cec0c504aa15a413a843281730d0c9ec8634816b431c8d68296814f526c9ec847e802b00540538583271d029e0818e870936029c33492b9017202d4a938630820701cc31740a7802a0b7c1ba83e8802b3a0408480a70c5e040c05380148207029c7f581030a360a02081c0a70c5d02be2cd85c0814f02bc26381af1fd613740568583098213342638493033a395473a8df5086e165c13780a71926036c70f8445020509bea6981039346040c934419d833a16141378d6b1ca209cc1898c8e84e709b48b68557020a113c75c8e3884df067405692d10c36183c33c92b7198902be13780af055e09be139831906de0dd405c863504de3a4432c80050b82501c23491070f9902e633484c70982161405c427387da067a137c5810029019e033871483e304245b641eb8ba615f2010c15d0042057412a81f0805b00b400d81ea849b0a4430c8f98848b05dca1e422b868a11c2112ce09165a095470242099fa60a2c10442038b064c820eed4630c6d074ea148a7681f7049409080fb09f5066e084812082e317dc25f85f882af00ec319414f9dae3b54354412988c644fa089c14f0499036e26c811522f90326386870f05661d8c12282d8817309cc35440ad840609541638e6481573de406c8a12814f1a0433c8c9280e7042400ac073015a029c2c68e87002a056c06d812902e20c242b99377019618dc05c81130192128c00380ab250e49cc092826f02ae3d9c25884b28227008c042908f224502e624f8f7d08964bdc016801b044901ce05680a70b1a3a1c00a815b01b604a40b883090ae605bc02a8073078a0e14055d0772242447c801911d0156044c22c40ad82523a1c00a815b02e20c24056805503b902b6743801502b605c40bc40a79d0e0c2409480ad0c1e029a00ad38f0029029e0ae81151b11005609483091d0e005474085c32a563fac3e9819a802b163431b907d055e0054194819e802b3a1c2c686370552029c0948309078602e42518449002a10ca0cdc04920d653ca05cc0910b862ecc6d68d7d162602e411541299d0e04a42c6839909e6066c278815b06124f1c25b832905464c6c25180c9129e223c4b0899310ba04543b441299d5a13ca00ac0150046253c4478961025204540e944f38b1a3b6425b44f1842612da276c54d0ef23f020e8c10902b902f61ff80bd29560fe44d1802b028e074226ecbc102b9134e08490748997006449144bf806e0362122c24506d512f6a10800a85df19f417794c52659042e2cc8685021512ee39d821f0975109e10f873b084d12ce2598b07211609546c944bb85aa190c9dc44b38c223652258c50b22cd079600a81e4894b1a5c47184a4895736ec68b8345196d12963398db480071234001449ba4a64aa48f340db81b64b0224acdb31b76186c6db421b8d4e454a027c055009d081610d82051c61122e38087810c5d088e1118178890f15344598fc087f7158c1fa426987de1a2c814400381a609a4001421b840a086a0ebc179092a3c1205dc0bb19c502f61fd83f9017a075a242c44707f111ee166930a803b401c00e44798022007223ac727003911ce9d982d881cf056c0734471806e4a8a03dd37100f51186768877c80f70b3403d403f9d6200fc604445f8c36057222dc04d1f1110be08a8ea9085d017e02f81ae88af2f8ca5592f688ab2fe408a8e148383131c0e0444f822a386a223ced119b90eae76883aa87930e7c5db429389ae19fc32241c38d9e1b8423c411b83860982081c2931ce501ee274810280af01ec02b4027802a009c1e494f480af027c08d83bd00ad00f63a3803d182d110e0dc802e885f05dc77b4393873216e206cc00b000e042406c4379898614fc1d7830902560ecc2c7839326d611d206cc60d01b20de4217854102ba3244a028d030d2e480c83687d9020a16b475c90211c76136c729442f8d361f64217815d06f21cec221931d06463c0a217d3af01b31834084842f02ba0de406c88e30fae4a743ec874b0556110c90181c9054e08741978cef05723392221c337248a31641418c19236231ca217c0d906f2131c73b83538c3223742a18e8681b3042421785a5088618543068abd095e03645a383530ac1110e30a860d15d510be1bc84c7263e0de447187d90e762374306854302ba162c30a819d28010de6084800720ea184c0ad81c90c1a480c625415b835e10bc21a8deb06f200dc0ad81af085e10d469188e3086232fa21ac1af1eea19c43078379086a00dc21781af0d2e10c467b4435885e056c0d78d60886340443f1404180820a82217c42f0c26449a217c61306f200dc0ad88e30fc61d443068d2729ee330a213c11505b216dc925437982b6002a14ccbe9151a205c63c415b800e0a640ad81af0a310db6254887482b7056c0d7829906d90d8e254857c8533001c1b182990c260c8c53388a9061a313214cc8e30fb21cec306861306460424186829886c704240ad89cf0212238c3eb8613253a0abc1b18bba8457073404d909082b70c3411583791e3247a40ad955884570abc1bc82a721ee4f1c19186bf0455108627e80f909f61c14090441f97964c7462a43498b4a0d2220bc02b0dbd0be624f82f880cf138c0334415964a) (ReplayFast.packedGroup 6 0x1f419b81a30d4e05b484484e309ca05fc17480b701e505fe19b81a30d4e160c0bf416d80fa1ecc19b8579034605b426686a10d4e30a4028812101f6078c0e0870482db1a9c3508c2900fa014407d83370af21ecc0d193c70d4e1a846148ed102ea4b240f193e680fb01f413986a1066e3a843538c2901f6006411a876c80fb09cc19b8ea1034605b4266801500fa0aa441b909282db0cdc0d18337001a05b2139c33713bd04d600a813484df1eb42be426789c240a2039c4b725ba133436e821904ba01ca0b7c109065503160b780c51459093601b869682df09544f58611145d03ee07d8502808f011c21286dd13f64cfc1928a0113da27a44fa867f069605bc26389c4808f011c29e85a504960b448538420808f0b44192824b267e0aa405f8637084a16941e182030762199c44b835d2492011c24c852d067e268c2ee83fa84970aa49cf42038406295a114c60d028d082600881ae8407184430689ef03d309540a341e782664352094c0ff0251074e074820280871ec402141cb89ce07a20dac499071103be0778643292506c600a81468277067409d81468343542c318413ba67e095409d8f690b8607240d081b51625068600384a50fb21ceca278cb50c222b6a09dc255095a04ec2dd81c907324cfc12a93fb034206c40da8007297a184465a41b5a67e0dfa09dd33f04aa0b447f5882b067612b41dd81a102760a4431b846b07f906c656d8c45160906866dd92451b1904ee0d0813b196e4914655413b827619e41a284311f32060424a41a19a2e4914684419d828e09542b24181806e238a0a3ccb1028e06046d7819d1a220d1413e8a53062e30dc1b08daf033a344480887f5222246320cec32503030b446d78dad064e19c401b8697297a46143f087e303920414399815b2032404408685411a22294c75c842b09663b746d1416f8c5e093431b414782122eb209bc24b0c62089c31b410b83c63a0201fd05904aa117455b401d84ce00fc0848b872982042c00e8cf10302067200ec10b026e00740f181d2826f00fc0da8c12807f051c01f822502122e1c09b8ceb0342109c3ec413782de042c8bc813682df00dc67686730d2e1f6439d803f044a04245c3816f0392045416c416f82122e1c01f8225021605bc803842719d505be65e81af156100fe01f816f04cd068601b88e319e505be085933f19e200dc0848b87282a068467681c90ce611ca01fc109170e042c46b816f19d600fc14f416f820a042c60b8ac48217079c0858cf1044a32bc0b78ced0be204240d8416f8216072c11282671ed20e6485d816e83cf0ca413381cb021608945158109170e044485b83992196074e572861119dd072e0b7810b044a04540e481cb19e2042c11282670b860e649cb933f2981072e08582250212001c0d8c3dd170d010e2a080428217042c6788267195e04245c381b1182619dc0da8ced0be21a543ec873b24ce4f8c23a41b582120b245c341b184ce06c4820826712ee10fa0d8c10b19e200dc1338caf19da06c466b845728b106c6133810b19e211e446b952d082e0efa085c267084a042c0cec3291455060620a8425044a4d7c66b416f82122e1a085ccd7082a32bc99f952d1826042c67683d702122e1c0b78739102d05be66b8c130e861e4414783250539042e0858fea828f4cfc67840db88a610d2065c971145903163068a2e816b042401040a7876a14f42ec805101f5011e31684d1099a0f5404180470032269a00ac0a7002a02d436e8849016a4cfc05a81e70b7e06040ce80c503a606d406d940702de09bc1e2837d028e032c21286930362029c00a85a50212072c10482290bea1ef49c8827308164004802876b1ff509ce1e7830507c230e4099835e8453172c87142098966102c8008fff0b9609ca0dac0b503ce16fc36e81b503a74cfc10441b5833a02d40c081b101b61094062940704de06d436e8147019612cc205822903a629f42e5902c8453067405a8181018a08a4137d2f1084a221a0dac0cb018a02d406d86dd036a0f5c1968229820a06c400a9506836b067408280c501b606c400a95070609051e06581e702de03140c09407016a109406d81b1033a029c00a866902861b7414b801f028e40740da828b04de08a4940428b87ae0cb2114c50b22c1051e9788425028e1a2421d41b5a03a29fc3078a5c82530bdc0a340cb816a10940ce80cb0dba0d0493940cb816a1b7405a8181084a036c0d8819d014e031400a8341052e007c14592f102121624065822902524d840da429781b6029c00a810903950a2e05a8425033a0d0488c42739c66388c21b8dca84df293c52b84371491079e97e80b48303243405ac181002a036c05a81091426049487640b5818a06bc0f1810901b6029c00a80b5039721240924181814e005442440b5800e036c00a80a70b1214f405a912281b7036c0b780a7033a006c2cc848b22f600542c480170a7a06c406281810b8655241c8418183ce036a0b7d5090b7d036e06d92f7018a029c00a85890a7a067406580a3036204240b7816b0302155206dc0a7002a1624062853d033a54ac0d885910ca6166c2cc85bb261e122c782917b02120c8c189800b187a362c6cf8bb3060e036a0d8c19d014e031400a8669042e16fc2e186590cc2194c02488490745026e0d8809b0395067605384cd020502d6084838a814f)) (q (ReplayFast.packedGroup 6 0x183c47d402993121c24a06802911d901ee088916c80f30444112407788ce3a0a033c089011a022c483897f003a08943a7833280ab0224045940d00aa240c4cb833311a50156a069313011202340458eaf0a723a9447a4025864a0092027d371052900be0878020804b0094017860d13ad00be00a89bc805342bc0174025864a278c0128325009e209c18d888d132202240468eaf0f421d04014404f82120c944c8888d061e23b2017c109111900a685788ec804b0c944d4402382122e5a00dc3d10881005e00a8173002e3a1c24e801303dd00360068283000a3a441c34005800a004c212816f0036337c00980230e32001410387850fa24eec1f7832121ed008e0118cdf001a0aac3ee91e9032e3b82011c4250026006c1da8cdf0049006e002801b0026008a00dc62505523b7c00d800500260a248f4846f026e029200dc2a919be3b7c00980050036008e212816e803700341318f531ec20d5a002c323000a0ca48658cdf002f004c0124005876a337c011815b000a0c94372400599be005c01183b509c22ec4002800d0cd6046c0ad86870dc9005e66f802302b60e941da801309c219ac00b8ebb01da047408b8249059e09ec027801a802f0e941da800d002e2e2c091820c802f008c1d284f9002e04f401480cf20e100a609e800d1dfe13845d88cdf063e0802012c00b0dc9008e009800500460e941da84e11762337c3358025037200bc29a813d104a01ec2948bd9050205aa012c025027a045c9b89532804b004c0028023074a03ca011c3a5076a13840128023049209ec014804f1002002a014c4e10cd600a2027c68720ad00a60bd8109059d001666f80130d3e1894a03800506ba0c8c0098cdf0d3e1894a03800506ba031c32884e10cba19643b7826929fe5562009c4e10d1e019c12a8013062601040148055009e196413e876e809f004c335806704aa0c4c02080290d1e13840dc836704f6050427b800d0212048a014c6251dbe1a7c0288efd00521384145827a80830104189801304aa019c34784e10cd60c34027817b06ce05cc08483ab05520682027c10902c2068c10b86ba8097085c0a1404180260784020800d05061384033866b0082273412a83c70626004c025819b042602a2025c4e100ce19ac02089cd04aa0f1c76f40418026010432c868f0416179a020c69f09c20fc41f984fb0626010404281e50285010608480410ada1384009869f279a1964033868f0ede07640c9404189c2004c34f93cd0626097c75d40138626004a00dc025011e0ce41d386648027004c00d84e1008213ec07c827c8083004c00d8cdf0d1e0034270866b0d3e0102014c109201d006e66f825500ce1a3c00684e10cd63ae40ab8edf07d61a7c1db80291dfe0ad40db4017801a3b7c1db8eff005d004e00b800d0025005e00b84e10036192400681588037003403380171d76095499e868f09c219ac02785010d3e01dc77e81b70096006c05d8fd904c101de09f8146809f09540068837009e0562025c25500ce1a3c00684e10cd63bf40d5804b00f206da025c0671dfa0954347800d09c219ac20480e3003606da00bc04b00ee019c00b8efd001a09540518080827f056c0a240a38146019c00b8efd00ee168409f40818026168a03bc067002e028c347866b0395005e051800d01c6005c270869f09f5005e0068eff04aa019c34784e10a563dac1c28543094253f41e3801707be54042f5825b050a0afc2b6401789c219ac00b80768083020402040a384aa4cf414580a30a8207d2145c141033509f6084825f802e04820dbc5a302f6020600c811a80cf198403390d3267a0c4c04041598552038c152408181020b1416682cb02420b7413e80a382b61b92040cedf00cf020414582cb059a019c047802f070a0ea427080a30d1e1e14292408185160b2c1668067011e00bc1d283851e2e0ea432e8081058a0562033c28b059a0b140338ebb06260482033c2cb001a0a840f182cb001a0a8416282cd00ce048c07982a9074a06dc12f4067801a13842a080670f620a842ac8f3085170b2c006804e84fb0034270809f0c920144150404b809600347914201855a098a071cf8f01c6020a0abc3a51dbd03c6169803e81cf367c1018bb3061e32da054c141059a1384347882509f61a7c77e80a920d2105a054c4e109f61a7c0a0866b04f60d3a03dc41d104900a603d801781e2005c1898109024a0ebc01180a9084a00a49e3896701cd03c600b81410d1e209420e8313021204941da830d0cd6068c35d868f028213a413d847a802f0804109830d0402005c0a082cd0d1e54da00bc1410d1e209420b80170f4a0424011802b09d200a40c984a1059a03c476186f102ad03c6347802b0046005c014819302822094250841704020b3407880150ad903c600b87a509d200ac011802912ce1c14378800d04be00ec14280f084030c4c2748141059a00ac00b802300521a3c08481250cd613e4412819307ce128418686f10076080411890b08403042409283e702821a3c412802b0046005c0148193094208043794267806e1a6a022c503008a03ea094d457025219920efc2671da20494a7e84e103bd099e133812484e70fe4a55877c846b041c07f913882f341aca55817883830f2c3df40bd829a04cc1eb80bd22ae137c88c417f8c1a38ca0b6c1151c3102de22383f480fb) (q (ReplayFast.packedGroup 6 0x172063c0df002a1094063945f092e11fa06fc0df04263a0206fc6370dba4c3c32992f71d02085c1948631002a539419281a702161e9c34985a5211a475406f83ff0bf6406a06fc42506524cfc31886dd02920054a728325034e3a0431b8217261e194c97b92b102121954a7191bd024a541c1018a832a71031e060856e8187099c0fd40b182fe38b412a8b3d0c2238ca055d3850162089469d80ab0a9234ba055c0c3055234e40558d351a7619e40588225023e060a061d0a11a6634dc08593808163005485940ab9a6e4e04306825680c316fc00a821501ca0772006c00d00c102a600685088063003401840a3801a0d5204dc00d0ea5025600686b8812700343ba408f801a4efa046c10920ea04d404681cd0c9e0f4c18690790c1a186465a822b1a290236084808d0fb2099a046c73b20ea1834a278cb48117135c2a688cc81132ea41ce83c881031844639407782125262026d2451bfd00ee34b87d90e76013416c831d0075013634b87d90e76513c9228cc88077001c34b87d90e76513c672860f197500ae015803b0652395201dc04d00762d2a026c6111ca500ee0848be700564914701899903c6017a015c02b1caa04245458be7021a22a463b8037106233a2015c4251c4a2a2c0848be7267e3d2463b400f822212ea000c00f000218b42448237005648e401d90bd239a12e4913823908b647b201dc237048608ec8f6822f244d00ae246848925de022a000c491001e00ec2a1848911d208dc4ea80012462432411f823b23ea084c92040018a861244246848911d23f7c23e9275046e06f4000804d00561b24303404d846e000477582f30a46181a015c68b0d1a05d4015814a807712448b4848922ba003c03582370c5a01348a3400f801e120c8b1848d090608dc93780770a3a148c2418fcd091249dc24892850002474401d82f90cc901de246848324de122493b838d1f9a1244942800101621b3c179808913c20ffc2e285dd0bae4964905807702be474203bcfcd000203f409491a905ce11340fb922b045e47ba007c4830922003c942800f06ca124403b809b23ad01de007849122d1003e0358489046e0204007808f228e4574026c08d228608ec11c907b2276013403b408f801e0204000848908fa023c91c8095244e024c1438e7b01d2473204acfc306ca08ec11c90bd23da037c8e6815f0f81023e11b89d5011e0254855409b81d206a204ad23f2552001c91a84110c2a17ea047c48d0912022c11b824713aa4aa422490c7216a001c20886ef0da61bfc2fc85c5098a1cc2046c22f2909022e11b9269246e022c85c8243047647ac1179220811708dc4ea400f81021224246848308fa458c007926f06ca0004775927705e6148c91d91d11f9a08dc0af803b0cca1b8c91589df0476430a01dc2f701fe041a007c00124de3f342ee85d7007647440af800e81130bec18082e48077175c7e6851d00760bdc11a91d0810f17140b84081890618b4244927708fa02542194067942600dc05540558c861e22027c03f298203c2021c163154209540fe4029954200540fe4025842e1144171812509f216ec265801500a2048433587fb1da2530c01283b50b760eec0f1821708ee030c2b580290d6e05bc7708799093250643bb91d5211a001c04d953901cd00a62b580c30cd61214348830d037e068c8ea908d2386001c04d9539095500961da83bb0cd61a2c20b816f06e6143a008c6710aa64faa006c04f001a00441b2800b0052277401281808053003400380290f861f6c34d4029801a00441b2800b00860f34044808d005218e431f8641049a1f6439d874b0f3601547f581c90a720b4c084887880ab004404589c3299a2362014c00d00220d940058043079a0234045860b0c3200a4006801106ca12f2021c00d0ce600941264011801a00940088007009e010c8c388b0809f003401280d90c1a06044ee4043801a00940c089c30023003400380110f3209540218ee1010e022c0278ecd045e4292027c0111dc21e6424c93e104aa0234045830302ea08cc9144043801a02340438007035e170c23287a7217d00a60128181138500963ec870b13110046084886b011602240089101118d00460e4801112121834487401181020424435800d248a004447f400d801a0094027880d021221ac01480430e1a0acc40b933f1135010e0068025009e2034084886b010e0434044818a801b00340218055021220ba02ac043001a00a402a83290ffd0156021800d00520224043810d030a1c341598817267e20ca027c3290051010e0148329008618444114043821200a40218989267e1c3c43187631ebe224a021c089010e04340648184801b022404680870086265c006896309b216f2006c02900aa010c4d78997009e022404680870a7a00344bd84db0b79010e02a8029004a0224046808f120e25fc033822500861c343848745262614ec29b8539215225a42a1863b0c861a1c0098529115a04b4762404380aa023c04480870316041403382250086267430689a48087010c4a2860f1349019e01284eb00cd023e0448087011e1f143888188811f00a404780a3011202344c588bd0a7614dc4ae89730a86004c22240a3811a028a047c029011a022c3d08741011e0094044808b121e0ccc47340a38116023a02ac02513120154384408fa1fa1b741e64081921e) (ReplayFast.packedGroup 6 0x4240a6803b011a01b403a8067007a056c0e480a700b62f7c9cd826680cf01d4036803500ce01d401a8109002a2f7a03ac07500da00ac08480d904ce1f8c3a8807729ee2e1203bc06d01b200ec30a82670fb21cec0468109029a00d49de810d05b207240ad803d278e2caa01ec37901a200f2036c03900da020403b80c71a9501de01c810901022e64086807715f200ec046803500da05340e682d90e7e1334212872b020634f47aa949b047a02aa040c06d005602149f98081267e031c63740858076023401a802b02124cfc2668b6f2132040a040c02b00da4fcc99f80770c2a2b3a03bc03b011a4f1c01a406d8056042401c8d5117ca04341888ce6807700ec01c806d1aa201dc0868ce7062200aa036c077021a19bc040808523ba3a64764869911525504a9f81c904d61f643eb87e105760af406d870b0f221bec80b815502a21fdc036806f032a06140be87030e0e4e749d88095094e028c09c83d106b215747e24085806a00e400a8d4a810319bc03b810d01b217cc13381910fb21f84385873b0c2a3f2c37d92910392073c06d815502a201bc0c68187013a063c0b386d680ef00ec084803917322f943378ec90522018c5ef8077273e00d2033c015277a37fa031c015006900ee01d803500c6019c0408ebb07fe1b7413980848103019c01a80630a7a00ec1ff8109029a1b740408485010b4cfc01593f318be31c41eb92730bde005463740818d0e4cf40ef40678076043401c86dd1a9a109499f8d3d017a309a031c03b0072018c18a8081184e06cc0334081884a0424031803b021a053401c812521da15e418a808118be4fcc0154081801e1bdc086815500da054480b83ff1eaa3cd49af812f02621e3c15d8711206e05f4381809506fa0f441fa911880c705340848125007604342128df7062a05240f38c5080774cfc084842517aa053401a8b6f026600ec0d280150dba2f7c5f085ef22cd00ee0a68bc704fe4d347aa4035821200ec0408035007e00ac0318b6f179e10945ea403580764cfc01580850076021c6368a1b006a109462f4035821a00d2043c0850056020401d93f304da10945414085865200ea040c03b007201d41948a3c80eb00e40318c27007604245cc8f4900cf109469e4063a67e00ee01c80671aa200e40848b99248a02ac0058d4f000e183c308860d1a3e2be46a58013208211e403181c90075019e033807519ca184412a8ae280eb019c672860d19c1019e084806717ca001c1bb802a80cf019c0e4944f0e761d7ca7b802a80cf014c03a8feb000e019c061407580b6099c033c4310055016e01c802701b231ba01cc30d0071014e0298e4480934a9c8444039809200e402d80d918de001c015920311c601d40e487d9054e1d2c10e806680eb2d0c015920311c61f64120874b00cf0cbc670405b80920c94724832505610126024832500a709545a440498072095400380e701022b3a01cc109064a2f9406c8bdf04aa117455a40359e923b743d6873b03fe3042016cf75224e37aa013c2e7001500360848bf88007009c0aa4001801a000c000806704220d6c7ad8fdb0c96191c3338fb70bce038a013c00f0ded003679480030002199c335866d01c205a410b92df01063e3c0248a1300ce1a9413186a30cd2199c0a78ec11d8e3b2c83b85b504862d5a001c0071fb5000600180e5099a4ab400040039d26000403386690cd6000c0068f831f520f0c460838506e2114c7598053278a3bbc76980ed1e89003606b808c80073edc006808c80033a4c000808d00063edc006c40b1fb5000e000808d1d26037c001800101ca1a8c334866b078611b41c2884708a6009c9e28f451d66094413282db1e51000e0338f82800300b400080e5098a0ffc749805b00ce19a4335866d1fae3e0c7cb8fb701a609ac0cc848d01361b2c2148fdb038e3e2c0018075001a05347ad80350a163ca4093843d1d7900b67ed802d01c9000607280011fb600b60338631051a021435740019f2e039420d8fa91fb6019c7c18e93007203940008fd70332191c3268529098a13341ff86690cd619b4069826b0dde0bf405486d3046e122437f8087005a0bcc79f85b50409000603380e50c62106c26684cf1d2603c40008f871f563f8c7cd80d304d61bbc36993a905360d94795815f034d03c617d82491451000607284cf099a00042478f1c800303947498067025a0ffc0cc80f100723e0c069826b096a000405440f188363ea2076c24302250396033863681c7172c05640df9f52035e2088fda80cf19a4333866b0cda035c06f8f2f024a019c76940df9db2035e15783130552199c3348258811b035c36e808c81af035c0a380df0c1a36c206fc0df064a023206fc0e501da038c04680c7017e051c30c860d1876037c68a40ed9b72035c11440e5a67e0232071c08d018e0d8206fc34b0f2a3ba206bc0c7011b037c06b81b1011a036206bc0e301ae0394173810901da184409d8aac81db04ec0ae40e581be051c003800b0632067433b8697095a1f6439d80e50c220574073c8772405039655683b925fe4c7458281c9020a410423a40e383d2035e06f80d90212099c3ec87e10e660c2c3068da71b7205742138d8900263b74259403184d6035c01840df8bb6095417040cda12a0332021c323008500b601681c08143001c0ad81c924060284641405d909a)))) (q (q (ReplayFast.packedGroup 6 0x45af403180023402016c00115d9009e0008abe8037000473a401980020c640ae8d0100525514086804280230e04006c0011be1002e2f7808c800f0354000c02700220e5c005815b000e150400084c701ba001c005815b02120eac74781b502e9002e005803d006e04240008011000e012c32b400b807a004401b802706f50006000815b03c60724084802c800300f401b91d5000e00f401b800b00ca02340208027042e41947ee8541002204242bc80b70afe01f4000400b800e150400c803d00ca010400580970386006c189800c8037001c032906b01190036003800d007a00dc032808301c24752005c03d006e009c86380070a820064005803d0022014c0434019801a00f401b80191d86431c263823708a6001c032808d007a00dc0068019073212a413387df0e3e006c01384190eca1b6c38b803300521f8439987d90e96004408481a3236615f40ea81ad0129009e189803c8033001c01e854102120c4c07d400d800e00f40328041011a1504084801900ae0ef404f80f9008a0e9c32a8663009d002e1c08007800e09540054007801a001c00d8011004e29b4026803707b9009e00393bd0022006c0138c5500da099a008c30d007900360058255062600ea005c00d000e002c17383d9039247e2006c011001a2cdc13380310c220c340558431199d00c6133830d01561f8c3a894f715bd0046216800da48a001a005c10907c5001e03a800702122af2003c2370212006c03a8881001a001c0ae8031173a002c3078011249d00c60068031245e1864aac4031801a01d4084801b000e238c3f086fb00620cf43fe8323061a1d6c0108f7916e6082c87d82eb02a100c6006807500620c3401d4031800e056c06d82370212006c4408b9d00160046018808d0022131c0408b888023006c0848b9d11c61f8c3a887e10e662204338803f03d600448048f7f1d920d3404740318552001c471810907fe01dc018803e80eb0954084803d04ce1f8c3a8830d00e90036084815d27e2006c12a800c810f006c13387e10e66021c00982050aee1bb2043c01b010e00a2036c01b1c2a01b40554095807e469c00e40879392271c376407582ba184403a8aa8810b088c0464077800e0d4c9d0406d88623332016c0070036493c01694bd03f1006e309806d00364202036c4d3003603640ad872504cd00c63f187510fc21ccc2bb857d06d20dac24181990061006e26980d904ce1f6439d87d70052006ca27806d0b5a01da036c01b010a0364036801304ce1f8c04390110c1a0c346a1408781b201b40098728810b036413387d90e76134c00d81ff043e0214046802928da0434043831314e9021e06c82670fb2134c00d80290e7607fc086821f010a0234a3687e30b4a404405583232251006e03680d904ce021c0098029010a0234229860d19b6006c681408781b2099c3ec821f010a0234014946d0c1a333a042c4c520be01b2040c2670fc61d449d393cb045501b6036830d01b101de33a840e80eb2aaca7b8ac080db036413387e30c1a18542d2871316c24044575401b8fae1e4494e87d90f36507c2ab801b04f24d4200dc4db07ca4d0c00d928e80c70b9c16b85b280b70e6c046405980b2016c03183231ac5019e1ed8f3c80c701640148cf902ee49b4736405f838a03240c6405b953233e4187802880b304245fb405393be163a011c71d018e016438e80531a8a00f413387d90e7604245cb80231476017c0e4831d05b1014e0848b971a8a4914055402380a6351c99c87d90e7602ac087821f09de190c16a802280a700f40848037172e04348e781c904121c72000c00104a5013e00081d6809b009c50e4049800204f42918442807b00ec005882b039200ec00a80070d361f6439d8109009e002c3f0873306c61e6201dc00b063200ec191803d01b201243ec873b1ef245c420f403d864600ec01e80d9009900f6029802901b20c8c01e803b26721f643eb873b0e961e4402d903b25fe041475d80631eda155c0654063967600ac66c405b8e76036410791e480a70c6406c803b064600a402487d90e760a6406c80490fc21ccc4e3804c80934ce44b2403d81b200f401d83190646013499c80490fb21cec14c404d990e22a454d404980524ce43eb929d0ee60db4779403d866e00ec06c8319000e00f464382b70cee480c9a781c9020a1154024815a807b001c19b803b01b20c6401e92a700520134471906f0fb21cec3a58245020a4224066404d800200ec01e80290a7e4b8c9b880d9000e30540bb8f10807b0364050403b8632036455c831901b22fe400388e30fae4a7401d803f055e2fe415c802880770c6400380d917f22dcc155924f2896093c5c44035856e0d2c361402b84820cba014c02b00a60ca4015803b006a00a401e80c7150900f630a803b021200840158035005227dc9e3804680730e7c046402b807a016c033803904ce00ac2188063009a099c3ec8427199100e601b8067007a00e41ee80aa80b700d400a805a807b042401a803d01b2099c01b87d900da056c0e494990e761edc7e582d3020a19041c983b280db01b401e80d90072099c30a87e30ea200d43498ae3193a005c743919d017101b601e80d904ce183401c802b0862353a033c03d01b200dc0848039173200ac1bb8b84807b00d400a805b04ce1f8c01c8d4b19c24044015403b806a) (q (ReplayFast.packedGroup 6 0xc24970408182ca02ac07080808157013403283a5013a05947c284cd00a50136002805725be00f40b280e90101003e01b800f0b4a12ba007c04f006e04243068613017e417c30c84a9143e0574625824b18fa13b42be8c670f5a0014007804c80f3164c01180790112135c3e79326815327d486e8a5c814f155c014409f802e0014080406380c6027c62640a5894201d600b80050bfe1fb427184fa804b009403a4063804a018a051c0250459002601280088143009414e409f804a0b5a00fc025019d003600f800c813b1054006409b804a26aa04bd0a700190256987800c81271a1c00640918d0a0032047c0251aad02360128d60804700940114089804a02aa043c0251a4d02160128b92810300940cf407d804a290203cc025147d01de0128a4680e700945ce4071804a2e92037c025148501b60128c2c80c30094555405f804a2bea02ec02513d90166006842504b9015e36e800c80ab02cc2be4053804a068a028c00d0652010c092802f223d013e194800c808f005c00294ab071d010e0218037008e013c012822501562f3c76e87ab253a3f0430c800d018e02fc038404f809e0032023c00d008e013e0848bd3006e317402183291e9229d2023c00d0652010c2828047009301cc0064047801a00dc02180c70092013c5368615008d013e012803701564fcc026cc59001a031c0f94049804a042433d80ab16d600841a58133009a3d7c2ae855f0ec21d7437c8745072a4a740a982f105da009c8c6805f058209dc0494043821200342128025001a02ac5e28dfb006e313c9f9832914d100ee212800c806f4cfc006403381121002018c73d01ee2de2016c079007d0096192800c8037016413740038222000a00cd247249a01b48254017802e1504019800c802f00349878655002e0034987868520be3b0c15480bf044e029200bc00d000a13ec42781090652118400b930f0d0a00c41ea821a802f003410b930f0d0a00c2008c0c7001b006c00c80110019005633d895b2689004e26b867b0d79003600c825500520034021802c801b015c00b8015008600ec2178036800f0adc33e8330800b00142128018800b003476f83c12a5a00347718ebb000a10940038eb9002600942dd804f0d16487c2b68005001a3aeca968eb9004a1a7c27080070a5214941248048809f003475c80051dc63aeca9683c1000e109400980250b760184245804f02d6149c0e98f130c6d013e002800d1d7654b41e08eb9000e10947718013004a04f4027914b017603ac470404faa5a03041df40259fd616fc245859d080645ec0dd856c802705bc77087990932000445a91d4801b1094270800d0026013c01284fa809f003431283ad022e327c009825504ea0efa009c013000a101a009c007049203d417f8625001b001400384f9001a004c2e080af0ca616742cc82490a6a04640ef4013801a03d427c800700a24bdc12484c8801b00140ed84f925ed00162128065000a0032003d33f000e327c009800c800f4cf40098006802f042400b404d80aa1ba2000c0010dba013a000c053009a000402789770019014e1dd8018809f017402983b500ca013a029c05d00a60eec12a800c80bb01bc03b807d064a020402e8085010e2f3c0848325098a02343098f49065228da046c3252525021e0438109065200fc51f82b705ce205c39c8743053a3cf2043c4c502120ca401f8221056e0d2c3118028810b0ca402e808100fa131403b8109068e3d244e7405d810201f4262842500ee01bc058805d0c26374202ec425064a008c02e8109065200fc9f98a7880bb10941928023069612a402e802881030c94212807700de0202041c54d069603ba040c0c709520424194808101062e745fc803f17ae0d2c1c140839e92008c9f98e30810329ec54d8a41179e2a3203ec425018e01dc173806f095204241948231064a01f4040808314f62a6c004802114822a3415b854d05de51c47ce81ed10e1020e0418b9d17f200fc5eb834b27ea009c09983950fe1020e34082b71e92008c718834b06621724a4f40818162399c72b8bf3152a357c2a682b70266433203ec00b016201f454f8f4917fd01f603e8d57007e4fcc547407d8a9a15ec3d687ab0e764a743f38a43102e01d203bd33f064a01bc03b807d084a031c2548081190e318c2a6857b0f564a749e18c82810301bc03b832900fa109495884a9001613140d186131886313427685c7239101f60638c79001613144f9407780de4cfc63d8c8d084a02c42a684a9064a30b42bd87ab0f6a4a743a88fc1212e0daa03ac109173d01be266806f065201bc85381090a7a0054263842080df0054029c05300160002036c4050119017e037808c80b3104c046404b881a0232022c4110119009e1eb808c802f005c308860d004e095400040438c22005a020c4230122023201ec179011900ce0638b5480631efc04240198032005a00dc01704aa00663068000802f00a400d8019008a00c41a2803300860fdc01e80170026012c0204033803201140198043001a04240ae805f020a10e4003404b8032011400d804b04d9010e01880430032011400d94f70ebe1cecaa681d08003000402c405780024dd2029c0010159013e00086e4809b00041a4404b8002397a022c0011ad5010e0008e1a80830004647403d800238e201dc001166900de0008b508067) (ReplayFast.packedGroup 5 0x527a003c001009e0084003803f001a010c0298125001643bc00c80450096015200cc4f5117e087c00d400b8002010c027802e800f0004027800d002201fc1e18007012a00040928011012249948898f7900162f32006c0110002013c01b80210076005c01f800d17a600c45ed400d801a00fc01b801903e22f5c1a58615156601a482f4019801a013c010803f006e020c5b984870c2a186405f8aa6802f00ec024400d801a0184008861500e50036006803f04e202fc038861909da00d2006c001002201cc1388051002e00349e3800b00ae009200bc001011200e41d084c30109003600085a5009e008404493c7049604941e1810f2229001e0008032800b010c000c037009e001c000857300a5000616191c3000201940154001800a02540488001007a086431b4001812a024402380170caa13ec1618005000249740519272800f001c050800d2aa6025432a812b00024752006c007014214f403380070142013400640078586001400f80630032015c05880070a7a01042c1804d0052140c84492a92a36494492d85312329006602b8075000a018c00f82c30162268c003800d00be0062003c023003a3184715800710fa3ba203ac005003e554c0088e270c2a417c59c4063800a007c04e806500c601d4aa98ad880eb005c033c081012e13ea00fc01f00c70b0c00b80950caa13ec02fc00124b900665fd8018803f017c00f804180ae14f42c380a5001a0104040804c803f017c161809f00ae001400f856b00ea0bd202fc2c3238500ae04e80630c26026a013c619017e004401b84af000f001c084845e800f009c00385cf0056164c15b867900ce1aac175805f0f9e1e4c28b803480cf009c03387ef0076008c053932c80cf00ac0138679056e164c3e7805f80be001404640278056164c15b867906963be4a7d812d04da0da42a1875f0f9e135428380ab012614a2003c00700560adc0438027011200d401c85930525009e01580870016164c15b8679000a008c01385d50f72019c3e740878056186c30c93470c26021a046c02300cf136c014405f8112135c01a402b8c3600ac008808c806b00ec011402b80220d2c3a4805f006a013c033802b0189019e02f803506960adc30c802b015a509c03340ad8076336202fc619015a004405f805e815b186405780ad01260d2c15b86791df24bd4a7d85cd025a09b42a183690ebe1f3c26a8528815f0adc30c80110696013c05f89f91df23cf2056c011017e2cea055c61901564fcc01140078696001a055c0110046013c08480bf004229ec4fa81cd0c620a4446a40818102005c04b84fc81030e94002805702ca02042ff92b106a2))) (q (ReplayFast.packedGroup 4 0x6c00c803b0042013c0378a95002a003c05a40198036004e08480070026006401d80b109ae13bc3c78737263a00dc6464021809e2a3a00fc00d00ae133402c8102801f003c00682b7069619f430a86130152153404c808b0b5e51c200ed16d001d002e084800a80370424004400d82120044027800c800300040164019800205b200ac00114dd004e0008e18801b0004009800d0786001c09280430072000402181152225004e000800d0086004c000804f024a3de400683c32225004e000800900b6015c19a400d80ae01fc0008009009e2f34092805321d9002e00080890012001c02b804f006e01bc03681b30069002600280090016001c0068039056e16aa005c009001a001c00580050002005401d85930d020adc027801900ee01e400993c70e724c1402e4019802a135c2c986810032135c15b804f0f96191450083a121ba299a00cc0270eb2528a00ac03b009e2a0401180271e36073430980a880170004004800d009e001c002811128ea1cfc39580171f72049402985b121dd0026000800d002200dc02780070076002400581b30029002e718800b0045002654d807d0012009ca4e40158112002c70a400d802200dc003800d190e009c00080370022321c62a804f143a044401d8c63014e0052006c0370c1a003c648400b804e) (q (ReplayFast.packedGroup 2 0x15c54f4005800a0424001400580160424003803b00120014027800e8007005400380030009002601b801900220424004805719010066002801d001601ec00c401d80ae006c008804f152900660848006802b01ac02b801f0036006400a803b0162001439e8109000300440478e57000e000400e40158022) (ReplayFast.packedGroup 0 0x2b801b0212003400b80030026000401040038036001402781090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36261 : (runProg 6 (evenMask 217) (s36261,get4 s36261 0) p36261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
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
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h44 h46 h54 h64 h78 h79 h84 h92 h93 h108 h109 h116 h117 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s36261 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,Z6742,(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R Z4783 u127 127),(R (R Z7601 u44 44) u108 108),(R u84 Z952 84)⟩,⟨Z1819,(R Z5413 u117 117),Z1819,Z1819⟩,⟨(R u54 Z2723 54),(R Z5766 u109 109),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u84 Z187 84),Z4289,Z6926,(R u84 Z187 84)⟩,⟨(R u71 Z1165 71),(R Z4875 u127 127),(R Z7840 u116 116),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z5494,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z5980,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4434,Z7112,(R u65 Z428 65)⟩,⟨Z1379,(R Z5246 u127 127),Z1379,Z1379⟩,⟨Z2187,(R (R Z5582 u93 93) u117 117),Z2187,Z2187⟩,⟨Z3443,Z6260,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4628 u109 109),Z7326,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1666 1),(R Z5330 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,(R Z5664 u109 109),Z2484,Z2484⟩,⟨Z3689,Z6516,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4031,Z6795,(R u65 Z27 65)⟩,⟨Z1032,(R Z4812 u127 127),(R (R Z7669 u44 44) u108 108),Z1032⟩,⟨Z1857,Z5432,Z1857,Z1857⟩,⟨Z2840,(R Z5790 u109 109),Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),Z4329,Z6976,(R Z294 u78 78)⟩,⟨(R u120 Z1212 120),(R Z4899 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2021 71),(R Z5515 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),(R Z6044 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4485,(R (R Z7167 u44 44) u108 108),(R Z487 u78 78)⟩,⟨(R u92 Z1436 92),Z5263,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2233,Z5601,Z2233,Z2233⟩,⟨Z3505,(R Z6320 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4655,Z7383,(R (R Z806 u78 78) u79 79)⟩,⟨Z1729,(R Z5348 u117 117),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R (R Z5686 u109 109) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,Z6600,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4208,Z6830,(R u1 Z45 1)⟩,⟨(R u54 Z1083 54),Z4832,(R (R Z7729 u44 44) u108 108),(R u54 Z1083 54)⟩,⟨Z1894,Z5454,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R (R Z5819 u109 109) u117 117),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4364,Z7026,(R u71 Z326 71)⟩,⟨(R u57 Z1250 57),(R Z5207 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u120 Z2064 120),(R Z5537 u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3326,Z6114,Z3326,Z3326⟩⟩,⟨⟨Z535,(R Z4524 u109 109),Z7232,Z535⟩,⟨Z1555,Z5283,Z1555,Z1555⟩,⟨(R u126 Z2391 126),Z5620,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3570,Z6380,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),(R Z4689 u127 127),(R Z7455 u16 16),(R u65 Z853 65)⟩,⟨Z1758,Z5371,Z1758,Z1758⟩,⟨(R Z2611 u118 118),(R Z5713 u117 117),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3800,Z6656,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4254,(R (R Z6874 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1127 u118 118),Z4853,(R (R Z7808 u44 44) u108 108),(R Z1127 u118 118)⟩,⟨Z1937,Z5474,Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4404 u93 93),(R (R Z7064 u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R u92 Z1326 92),(R Z5226 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 Z2112 121),(R (R Z5560 u93 93) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3384,Z6184,Z3384,Z3384⟩⟩,⟨⟨(R u92 Z580 92),Z4584,(R Z7281 u116 116),(R u92 Z580 92)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5309 u117 117) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2423,(R Z5639 u117 117),Z2423,Z2423⟩,⟨Z3616,(R Z6444 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u84 Z902 84),(R Z4730 u127 127),Z7513,(R u84 Z902 84)⟩,⟨Z1788,(R Z5392 u109 109),Z1788,Z1788⟩,⟨(R Z2660 u116 116),(R Z5734 u117 117),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3863,(R (R Z6700 u44 44) u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3996 u93 93),Z6758,(R u1 Z13 1)⟩,⟨(R u84 Z997 84),(R Z4791 u109 109),Z7622,(R u84 Z997 84)⟩,⟨Z1825,(R Z5419 u93 93),Z1825,Z1825⟩,⟨Z2735,(R Z5770 u117 117),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4300 u117 117),(R Z6939 u16 16),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z4881 u109 109),(R (R Z7850 u44 44) u108 108),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z5499 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z6000,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z446 14),Z4447,(R (R Z7124 u44 44) u108 108),(R u14 Z446 14)⟩,⟨(R u92 Z1423 92),(R Z5250 u109 109),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2204,Z5588,Z2204,Z2204⟩,⟨Z3451,Z6272,Z3451,Z3451⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R Z4634 u109 109) u117 117),(R (R Z7339 u44 44) u108 108),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5334 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z5668 u117 117),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3708,Z6524,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4044,Z6809,(R u65 Z31 65)⟩,⟨Z1046,(R (R Z4818 u93 93) u109 109),(R Z7676 u116 116),Z1046⟩,⟨(R (R Z1868 u108 108) u116 116),Z5436,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2858 120),(R Z5798 u117 117),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4340 u109 109),Z6986,(R Z298 u78 78)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5194 u93 93),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2030,(R (R Z5520 u93 93) u127 127),Z2030,Z2030⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6060,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z491 u78 78),Z4494,Z7179,(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5268,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2238 u108 108),Z5606,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3521,(R (R (R Z6334 u16 16) u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z811,Z4667,(R (R Z7388 u44 44) u108 108),Z811⟩,⟨Z1743,Z5353,Z1743,Z1743⟩,⟨Z2564,(R Z5692 u127 127),Z2564,Z2564⟩,⟨Z3757,(R (R Z6614 u44 44) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,Z6850,(R u65 Z65 65)⟩,⟨(R u54 Z1095 54),Z4838,(R Z7774 u116 116),(R u54 Z1095 54)⟩,⟨(R Z1919 u109 109),Z5459,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2950 121),(R Z5826 u109 109),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4372 u93 93),(R (R Z7033 u44 44) u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1271 121),Z5211,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R (R Z5543 u93 93) u109 109),Z2071,Z2071⟩,⟨Z3341,Z6128,Z3341,Z3341⟩⟩,⟨⟨(R Z544 u79 79),Z4531,Z7258,(R Z544 u79 79)⟩,⟨Z1559,(R Z5290 u109 109),Z1559,Z1559⟩,⟨Z2404,(R Z5625 u109 109),Z2404,Z2404⟩,⟨Z3589,Z6400,Z3589,Z3589⟩⟩,⟨⟨Z864,(R Z4696 u117 117),(R (R (R Z7470 u16 16) u44 44) u108 108),Z864⟩,⟨Z1762,Z5375,Z1762,Z1762⟩,⟨Z2620,Z5718,Z2620,Z2620⟩,⟨Z3824,(R Z6668 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4260 u93 93),Z6882,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z4859,(R (R Z7819 u44 44) u108 108),(R u7 Z1135 7)⟩,⟨Z1957,Z5479,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5858 u117 117),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4408 u93 93) u117 117),(R Z7075 u16 16),(R u71 Z369 71)⟩,⟨Z1355,(R Z5230 u93 93),Z1355,Z1355⟩,⟨(R u121 Z2125 121),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3390,Z6208,Z3390,Z3390⟩⟩,⟨⟨(R u92 Z589 92),Z4595,(R (R Z7289 u44 44) u108 108),(R u92 Z589 92)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5315,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2432,(R Z5646 u127 127),Z2432,Z2432⟩,⟨Z3633,Z6464,Z3633,Z3633⟩⟩,⟨⟨Z909,Z4769,Z7546,Z909⟩,⟨Z1794,Z5397,Z1794,Z1794⟩,⟨(R Z2664 u116 116),Z5741,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3875,(R Z6712 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4002,Z6772,(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4795 u117 117),Z7634,(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1834,(R (R Z5423 u93 93) u109 109),Z1834,Z1834⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5775 u117 117),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4310 u127 127),Z6951,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z4885 u117 117),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u127 127),Z6012,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z456,(R Z4456 u117 117),Z7147,Z456⟩,⟨(R u92 Z1427 92),(R Z5254 u117 117),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2212 u44 44),Z5592,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3458,(R Z6288 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R Z4643 u109 109),Z7363,(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5340,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z5673,Z2507,Z2507⟩,⟨Z3716,Z6576,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4192,Z6815,Z35⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4824 u93 93),(R (R Z7684 u44 44) u108 108),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1873,Z5441,Z1873,Z1873⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z5806 u127 127),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4347,(R (R Z7005 u44 44) u108 108),(R u7 Z306 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5198,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2048,(R Z5526 u93 93),Z2048,Z2048⟩,⟨(R (R Z3234 u61 61) u64 64),Z6084,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z500,(R Z4499 u117 117),(R Z7193 u16 16),Z500⟩,⟨(R (R Z1470 u30 30) u61 61),Z5272,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2310,Z5610,Z2310,Z2310⟩,⟨Z3545,(R (R Z6344 u16 16) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z825 1),Z4673,(R Z7405 u16 16),(R u1 Z825 1)⟩,⟨Z1750,(R Z5359 u117 117),Z1750,Z1750⟩,⟨(R u54 Z2572 54),(R Z5698 u117 117),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3762,Z6628,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4229,(R (R Z6859 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1110,Z4842,(R (R Z7783 u44 44) u108 108),Z1110⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5465 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4390 u93 93) u109 109),Z7044,(R u7 Z338 7)⟩,⟨Z1288,Z5216,Z1288,Z1288⟩,⟨(R u120 Z2076 120),(R Z5549 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3355,Z6152,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4549 u127 127),(R Z7263 u116 116),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1565,Z5296,Z1565,Z1565⟩,⟨Z2409,(R Z5630 u109 109),Z2409,Z2409⟩,⟨Z3596,Z6420,Z3596,Z3596⟩⟩,⟨⟨(R Z885 u20 20),(R Z4706 u127 127),(R (R (R Z7479 u16 16) u44 44) u108 108),(R Z885 u20 20)⟩,⟨Z1767,Z5380,Z1767,Z1767⟩,⟨Z2634,(R Z5724 u127 127),Z2634,Z2634⟩,⟨Z3837,Z6680,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4274,Z6893,(R Z162 u20 20)⟩,⟨(R u7 Z1143 7),(R Z4864 u117 117),(R (R Z7827 u44 44) u108 108),(R u7 Z1143 7)⟩,⟨Z1968,(R Z5483 u109 109),Z1968,Z1968⟩,⟨(R u57 Z3019 57),(R (R Z5865 u117 117) u127 127),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4417 u93 93) u127 127),Z7083,(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),Z5235,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5570 u93 93),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3427,Z6224,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z603 14),Z4603,(R Z7298 u16 16),(R u14 Z603 14)⟩,⟨Z1640,Z5320,Z1640,Z1640⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5653,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3647,Z6476,Z3647,Z3647⟩⟩,⟨⟨Z935,Z4773,(R (R Z7561 u44 44) u108 108),Z935⟩,⟨Z1805,(R Z5402 u127 127),Z1805,Z1805⟩,⟨Z2674,(R Z5748 u117 117),Z2674,Z2674⟩,⟨Z3883,Z6720,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4014,(R Z6787 u16 16),(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4800,Z7654,(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1844 u44 44),(R (R Z5427 u93 93) u117 117),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2825,(R Z5782 u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u14 Z265 14),Z4318,Z6965,(R u14 Z265 14)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4892,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2013 71),(R Z5511 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6024 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z476,Z4470,(R (R Z7154 u44 44) u108 108),Z476⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5259,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2226,(R Z5597 u127 127),Z2226,Z2226⟩,⟨Z3498,(R Z6304 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4648 u109 109) u127 127),Z7371,(R u7 Z725 7)⟩,⟨Z1712,(R Z5344 u109 109),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z5680 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,(R (R Z6588 u44 44) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u93 93),Z6822,(R u1 Z39 1)⟩,⟨Z1077,Z4828,(R (R Z7719 u44 44) u108 108),Z1077⟩,⟨Z1882,Z5449,Z1882,Z1882⟩,⟨(R u57 Z2939 57),(R Z5812 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4354 u117 117),(R (R Z7018 u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),Z5202,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2055 u56 56),(R (R Z5531 u93 93) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3321,(R Z6096 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z519,(R Z4509 u127 127),Z7209,Z519⟩,⟨(R u126 Z1544 126),Z5278,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5615,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3563,Z6360,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R Z4679 u117 117),(R Z7428 u16 16),(R u65 Z845 65)⟩,⟨Z1754,(R Z5365 u109 109),Z1754,Z1754⟩,⟨(R Z2584 u58 58),(R (R Z5704 u117 117) u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3786,(R (R Z6640 u44 44) u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z88,Z4236,Z6869,Z88⟩,⟨Z1123,(R Z4848 u127 127),(R (R Z7787 u44 44) u108 108),Z1123⟩,⟨Z1928,(R Z5469 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z5839 u117 117),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4399 u93 93),Z7054,(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5222 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z5553 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z6168,Z3373,Z3373⟩⟩,⟨⟨Z574,Z4562,Z7275,Z574⟩,⟨Z1579,(R Z5302 u127 127),Z1579,Z1579⟩,⟨Z2415,(R Z5634 u117 117),Z2415,Z2415⟩,⟨Z3611,Z6432,Z3611,Z3611⟩⟩,⟨⟨(R u84 Z891 84),(R Z4716 u117 117),Z7492,(R u84 Z891 84)⟩,⟨Z1776,(R Z5386 u117 117),Z1776,Z1776⟩,⟨Z2652,(R Z5730 u109 109),Z2652,Z2652⟩,⟨Z3859,(R (R Z6692 u44 44) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4283 u109 109),Z6911,(R Z166 u20 20)⟩,⟨(R u7 Z1149 7),Z4869,Z7834,(R u7 Z1149 7)⟩,⟨(R Z1975 u118 118),Z5488,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z5964,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4422,(R (R Z7103 u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R u92 Z1372 92),(R Z5239 u109 109),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2180,(R Z5575 u93 93),Z2180,Z2180⟩,⟨Z3434,Z6240,Z3434,Z3434⟩⟩,⟨⟨Z612,(R Z4618 u127 127),Z7308,Z612⟩,⟨(R u92 Z1649 92),(R Z5326 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5658,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3658,Z6492,Z3658,Z3658⟩⟩,⟨⟨(R Z942 u20 20),Z4778,Z7572,(R Z942 u20 20)⟩,⟨Z1815,(R Z5407 u127 127),Z1815,Z1815⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z5757 u117 117),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3955,Z6728,Z3955,Z3955⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R (R Z6744 u44 44) u108 108),(R u1 Z6 1)⟩,⟨Z958,(R Z4785 u93 93),Z7612,Z958⟩,⟨Z1821,(R (R Z5414 u117 117) u127 127),Z1821,Z1821⟩,⟨(R u54 Z2725 54),(R (R Z5767 u109 109) u127 127),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z189,Z4292,(R (R Z6928 u44 44) u108 108),Z189⟩,⟨(R u71 Z1167 71),(R Z4876 u109 109),(R (R (R Z7844 u44 44) u108 108) u116 116),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R Z5495 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z5984,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,(R Z4439 u109 109),(R (R Z7114 u44 44) u108 108),Z436⟩,⟨Z1384,Z5247,Z1384,Z1384⟩,⟨(R Z2188 u108 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3445,Z6264,Z3445,Z3445⟩⟩,⟨⟨(R u14 Z657 14),(R Z4630 u109 109),Z7332,(R u14 Z657 14)⟩,⟨(R u1 Z1672 1),(R Z5331 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z5665,Z2489,Z2489⟩,⟨Z3691,(R (R Z6518 u44 44) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4035 u117 117),Z6797,(R u65 Z28 65)⟩,⟨Z1038,(R Z4813 u93 93),(R Z7671 u116 116),Z1038⟩,⟨(R (R Z1865 u108 108) u116 116),Z5433,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2848 u56 56),(R Z5791 u109 109),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4330,(R (R Z6978 u44 44) u108 108),(R Z295 u78 78)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4900 u117 117) u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2022 71),(R Z5516 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z6048,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4486,(R (R (R Z7168 u44 44) u108 108) u116 116),(R Z488 u78 78)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5264 u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2235,Z5602,Z2235,Z2235⟩,⟨Z3506,(R Z6324 u16 16),Z3506,Z3506⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z4658 u117 117),(R (R Z7384 u44 44) u108 108),(R (R Z807 u78 78) u79 79)⟩,⟨Z1738,Z5350,Z1738,Z1738⟩,⟨(R Z2556 u117 117),Z5687,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3753,Z6604,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4209,(R (R Z6835 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1088,Z4833,Z7769,Z1088⟩,⟨Z1895,Z5455,Z1895,Z1895⟩,⟨(R u57 Z2947 57),(R Z5821 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4366 u127 127),(R (R Z7027 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),(R Z5208 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2067,(R (R Z5538 u93 93) u117 117),Z2067,Z2067⟩,⟨Z3333,Z6116,Z3333,Z3333⟩⟩,⟨⟨(R Z540 u79 79),Z4526,(R (R Z7234 u44 44) u108 108),(R Z540 u79 79)⟩,⟨Z1556,(R Z5286 u109 109),Z1556,Z1556⟩,⟨Z2401,(R Z5621 u117 117),Z2401,Z2401⟩,⟨Z3572,Z6384,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R Z4691 u127 127),(R (R (R Z7457 u16 16) u44 44) u108 108),(R u65 Z854 65)⟩,⟨Z1759,(R Z5372 u127 127),Z1759,Z1759⟩,⟨(R (R Z2612 u116 116) u118 118),Z5715,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3805,(R (R Z6658 u44 44) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4255,(R (R Z6878 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1128 u118 118),Z4854,(R (R Z7812 u44 44) u108 108),(R Z1128 u118 118)⟩,⟨(R u54 Z1940 54),Z5475,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2963 121),(R Z5853 u117 117),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4405 u93 93) u117 117),(R Z7069 u16 16),(R u71 Z366 71)⟩,⟨(R u92 Z1328 92),(R (R Z5227 u93 93) u109 109),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u121 Z2117 121),(R (R Z5561 u93 93) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,Z6188,Z3385,Z3385⟩⟩,⟨⟨Z583,(R Z4587 u127 127),(R (R Z7283 u44 44) u108 108),Z583⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5312 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2425,Z5641,Z2425,Z2425⟩,⟨Z3618,Z6448,Z3618,Z3618⟩⟩,⟨⟨(R u84 Z903 84),(R Z4731 u127 127),(R Z7520 u116 116),(R u84 Z903 84)⟩,⟨Z1790,(R (R Z5393 u109 109) u117 117),Z1790,Z1790⟩,⟨(R Z2661 u116 116),(R Z5737 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3864,(R Z6702 u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R (R Z6760 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4792,(R (R Z7623 u44 44) u108 108),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1828,(R Z5420 u93 93),Z1828,Z1828⟩,⟨(R Z2745 u61 61),Z5772,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4306,(R Z6940 u16 16),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z4882 u109 109) u127 127),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),Z5501,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z6004,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u14 Z447 14),Z4448,Z7139,(R u14 Z447 14)⟩,⟨(R u92 Z1424 92),Z5251,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2207,Z5589,Z2207,Z2207⟩,⟨Z3452,Z6276,Z3452,Z3452⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z4635 u109 109) u117 117),Z7340,(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5336 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u128 128),Z5670,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3710,(R Z6528 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4046 u127 127),Z6811,(R u65 Z32 65)⟩,⟨Z1047,(R Z4819 u93 93),(R (R Z7678 u44 44) u108 108),Z1047⟩,⟨(R (R Z1869 u108 108) u116 116),Z5437,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5801 u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z4342,(R (R Z6988 u44 44) u108 108),(R u7 Z302 7)⟩,⟨(R u120 Z1223 120),Z5195,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2031,(R Z5522 u93 93),Z2031,Z2031⟩,⟨Z3231,Z6068,Z3231,Z3231⟩⟩,⟨⟨(R Z492 u78 78),Z4495,Z7182,(R Z492 u78 78)⟩,⟨(R u92 Z1443 92),(R Z5269 u109 109),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2239 u108 108),(R Z5607 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3522,(R Z6338 u16 16),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z814 1),Z4668,(R (R Z7392 u44 44) u108 108),(R u1 Z814 1)⟩,⟨Z1744,Z5356,Z1744,Z1744⟩,⟨(R u54 Z2566 54),(R Z5694 u117 117),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3758,Z6618,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4216,(R (R Z6852 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1103,Z4839,Z7776,Z1103⟩,⟨(R Z1920 u117 117),(R Z5460 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R Z4377 u93 93),Z7037,Z334⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2072 120),(R Z5544 u93 93),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3351,Z6138,Z3351,Z3351⟩⟩,⟨⟨(R Z545 u79 79),Z4535,Z7259,(R Z545 u79 79)⟩,⟨Z1560,(R (R Z5291 u109 109) u127 127),Z1560,Z1560⟩,⟨Z2405,(R Z5626 u109 109),Z2405,Z2405⟩,⟨Z3591,Z6404,Z3591,Z3591⟩⟩,⟨⟨Z873,Z4702,(R Z7474 u16 16),Z873⟩,⟨Z1763,Z5376,Z1763,Z1763⟩,⟨Z2623,Z5720,Z2623,Z2623⟩,⟨Z3830,Z6672,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z141,Z4263,Z6885,Z141⟩,⟨(R u7 Z1137 7),(R Z4860 u109 109),Z7820,(R u7 Z1137 7)⟩,⟨Z1961,(R Z5480 u127 127),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z5859 u117 117) u127 127),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4413 u93 93),(R Z7076 u16 16),(R u71 Z370 71)⟩,⟨Z1358,(R (R Z5231 u93 93) u117 117),Z1358,Z1358⟩,⟨Z2136,(R Z5566 u93 93),Z2136,Z2136⟩,⟨Z3422,Z6212,Z3422,Z3422⟩⟩,⟨⟨(R Z594 u108 108),Z4597,(R Z7293 u16 16),(R Z594 u108 108)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5317,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5648 u117 117),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3642,Z6468,Z3642,Z3642⟩⟩,⟨⟨Z915,(R Z4770 u93 93),(R (R Z7548 u44 44) u108 108),Z915⟩,⟨Z1796,Z5398,Z1796,Z1796⟩,⟨Z2665,(R Z5742 u127 127),Z2665,Z2665⟩,⟨Z3880,(R Z6716 u16 16),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,Z6773,(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4797,Z7637,(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1837,(R Z5424 u93 93),Z1837,Z1837⟩,⟨(R u62 (R u54 Z2789 54) 62),Z5777,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4311 u127 127),Z6953,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1196,(R Z4888 u127 127),Z1196,Z1196⟩,⟨(R u71 Z2007 71),(R Z5508 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R (R Z6014 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u14 Z457 14),Z4462,(R (R Z7148 u44 44) u108 108),(R u14 Z457 14)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5256,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2213 u44 44),Z5593,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3488,Z6292,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R Z4644 u109 109),Z7364,(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5341,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z5674,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3718,Z6580,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,Z6817,(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4825 u93 93) u127 127),Z7699,(R (R Z1074 u93 93) u117 117)⟩,⟨Z1874,(R Z5442 u127 127),Z1874,Z1874⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z5807 u117 117),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4351,Z7010,(R u7 Z314 7)⟩,⟨(R u120 Z1228 120),Z5199,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2052,(R Z5527 u93 93),Z2052,Z2052⟩,⟨Z3317,(R (R Z6086 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z503,(R Z4500 u117 117),(R Z7196 u16 16),Z503⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5273 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5611,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3546,(R Z6348 u16 16),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z827 1),Z4675,(R (R (R Z7407 u16 16) u44 44) u108 108),(R u1 Z827 1)⟩,⟨Z1751,Z5361,Z1751,Z1751⟩,⟨(R u54 Z2573 54),Z5700,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3763,Z6632,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4231,Z6863,(R u65 Z70 65)⟩,⟨Z1114,Z4843,Z7784,Z1114⟩,⟨Z1924,Z5466,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4391 u93 93) u109 109),Z7047,(R u7 Z340 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5217,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2078,(R (R Z5550 u93 93) u127 127),Z2078,Z2078⟩,⟨Z3357,(R (R Z6154 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4551 u127 127),(R (R Z7268 u44 44) u108 108),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1566,Z5298,Z1566,Z1566⟩,⟨Z2411,(R (R Z5631 u109 109) u127 127),Z2411,Z2411⟩,⟨Z3608,Z6424,Z3608,Z3608⟩⟩,⟨⟨(R Z886 u20 20),(R Z4707 u127 127),(R (R (R Z7483 u16 16) u44 44) u108 108),(R Z886 u20 20)⟩,⟨Z1768,(R Z5381 u127 127),Z1768,Z1768⟩,⟨Z2635,(R Z5725 u109 109),Z2635,Z2635⟩,⟨Z3840,(R Z6684 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z163,Z4276,Z6895,Z163⟩,⟨(R u7 Z1145 7),Z4866,(R (R (R Z7828 u44 44) u108 108) u116 116),(R u7 Z1145 7)⟩,⟨(R Z1971 u118 118),(R (R Z5484 u109 109) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3020 57),(R Z5868 u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4418 u93 93) u127 127),(R (R Z7091 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),Z5236,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5571 u93 93) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3428,(R Z6228 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z605 14),(R Z4607 u117 117),(R Z7300 u16 16),(R u14 Z605 14)⟩,⟨(R u92 Z1643 92),Z5321,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2454,Z5654,Z2454,Z2454⟩,⟨Z3649,(R (R Z6480 u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R Z938 u20 20),Z4774,(R (R (R Z7562 u44 44) u108 108) u116 116),(R Z938 u20 20)⟩,⟨Z1808,Z5403,Z1808,Z1808⟩,⟨Z2680,(R (R Z5749 u117 117) u127 127),Z2680,Z2680⟩,⟨Z3885,Z6722,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4020 u109 109),(R (R (R Z6789 u16 16) u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4805 u109 109),(R (R Z7656 u44 44) u108 108),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1845,(R Z5429 u93 93),Z1845,Z1845⟩,⟨Z2836,(R Z5784 u117 117),Z2836,Z2836⟩⟩,⟨⟨(R u14 Z267 14),Z4319,(R (R Z6967 u44 44) u108 108),(R u14 Z267 14)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4893 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2016 71),(R Z5512 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6028,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4474,Z7158,Z481⟩,⟨(R u92 Z1432 92),(R Z5260 u109 109),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2228,Z5598,Z2228,Z2228⟩,⟨Z3500,(R Z6308 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z802,Z4650,(R (R Z7373 u44 44) u108 108),Z802⟩,⟨Z1723,Z5345,Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z5681 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,Z6590,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4205,Z6823,(R u1 Z40 1)⟩,⟨Z1079,Z4829,(R (R Z7723 u44 44) u108 108),Z1079⟩,⟨Z1885,(R Z5450 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2940 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4355 u117 117),Z7022,(R u71 Z321 71)⟩,⟨(R u57 Z1244 57),Z5203,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2058,(R (R Z5534 u93 93) u109 109),Z2058,Z2058⟩,⟨Z3322,Z6100,Z3322,Z3322⟩⟩,⟨⟨Z522,(R Z4510 u127 127),(R (R Z7211 u44 44) u108 108),Z522⟩,⟨(R (R Z1547 u78 78) u93 93),Z5279,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R Z2321 u61 61),(R Z5616 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3564,Z6368,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R Z4680 u117 117),(R (R (R Z7430 u16 16) u44 44) u108 108),(R u65 Z847 65)⟩,⟨Z1755,Z5366,Z1755,Z1755⟩,⟨Z2596,(R Z5707 u127 127),Z2596,Z2596⟩,⟨Z3789,Z6644,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4240 u117 117),(R (R Z6870 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u118 118),Z4849,(R (R Z7791 u44 44) u108 108),(R Z1124 u118 118)⟩,⟨Z1931,Z5471,Z1931,Z1931⟩,⟨(R u121 Z2959 121),(R Z5842 u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4400 u93 93),Z7056,(R u71 Z362 71)⟩,⟨(R u92 Z1317 92),(R Z5223 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u57 Z2095 57),(R (R Z5555 u93 93) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z6172,Z3375,Z3375⟩⟩,⟨⟨(R u92 Z575 92),Z4571,Z7278,(R u92 Z575 92)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5303 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2417,Z5636,Z2417,Z2417⟩,⟨Z3613,(R (R Z6434 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4718 u117 117) u127 127),Z7503,(R u84 Z894 84)⟩,⟨Z1777,(R Z5389 u127 127),Z1777,Z1777⟩,⟨Z2655,(R (R Z5731 u109 109) u127 127),Z2655,Z2655⟩,⟨Z3860,(R (R (R Z6694 u44 44) u108 108) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4284 u109 109),(R (R Z6913 u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u71 Z1158 71),Z4870,(R (R Z7837 u44 44) u108 108),(R u71 Z1158 71)⟩,⟨(R Z1976 u118 118),Z5489,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),Z5968,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4427,(R Z7105 u116 116),(R u65 Z422 65)⟩,⟨(R u92 Z1373 92),Z5241,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2183 u108 108),(R (R Z5576 u93 93) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3437,Z6244,Z3437,Z3437⟩⟩,⟨⟨Z615,(R Z4619 u127 127),Z7314,Z615⟩,⟨(R Z1656 u128 128),(R Z5327 u93 93),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z5659 u117 117),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3663,Z6500,Z3663,Z3663⟩⟩,⟨⟨Z943,Z4779,Z7582,Z943⟩,⟨Z1816,(R Z5408 u117 117),Z1816,Z1816⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5760 u127 127),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3966,Z6731,Z3966,Z3966⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3988,Z6745,(R u1 Z7 1)⟩,⟨Z961,Z4786,(R (R Z7614 u44 44) u108 108),Z961⟩,⟨Z1822,(R Z5417 u127 127),Z1822,Z1822⟩,⟨(R u54 Z2726 54),Z5768,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z194,Z4295,(R Z6934 u16 16),Z194⟩,⟨(R u71 Z1169 71),(R Z4877 u109 109),(R (R Z7845 u44 44) u108 108),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z5497,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z5988,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4442,Z7119,Z440⟩,⟨Z1393,Z5248,Z1393,Z1393⟩,⟨Z2189,(R (R Z5586 u93 93) u127 127),Z2189,Z2189⟩,⟨Z3446,Z6268,Z3446,Z3446⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4631 u109 109),Z7334,(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u65 Z1689 65),(R (R Z5332 u93 93) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z5666,Z2495,Z2495⟩,⟨Z3696,(R (R Z6520 u44 44) u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4042,(R (R Z6802 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1041,(R Z4814 u93 93),Z7673,Z1041⟩,⟨(R Z1866 u108 108),Z5434,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2850 u56 56),(R (R Z5795 u109 109) u127 127),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z296,Z4331,(R Z6980 u116 116),Z296⟩,⟨(R u120 Z1217 120),(R Z4903 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2023 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z6052,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z489 u78 78),Z4487,(R (R Z7169 u44 44) u108 108),(R Z489 u78 78)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5266,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2236 u108 108),Z5603,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3517,(R Z6328 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R Z4659 u117 117),Z7385,(R (R Z808 u78 78) u79 79)⟩,⟨Z1740,(R Z5351 u127 127),Z1740,Z1740⟩,⟨Z2560,Z5688,Z2560,Z2560⟩,⟨Z3754,Z6608,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4210,Z6848,(R u65 Z63 65)⟩,⟨(R u54 Z1089 54),(R Z4834 u117 117),Z7770,(R u54 Z1089 54)⟩,⟨Z1897,Z5457,Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5822 u109 109) u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4370 u93 93),(R (R Z7031 u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R u121 Z1265 121),Z5209,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 Z2068 120),(R Z5540 u93 93),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3337,Z6120,Z3337,Z3337⟩⟩,⟨⟨(R Z541 u79 79),Z4527,Z7242,(R Z541 u79 79)⟩,⟨Z1557,(R Z5287 u109 109),Z1557,Z1557⟩,⟨Z2402,Z5623,Z2402,Z2402⟩,⟨Z3575,(R (R Z6386 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R Z4692 u127 127),(R (R (R Z7464 u16 16) u44 44) u108 108),(R u65 Z856 65)⟩,⟨Z1760,Z5373,Z1760,Z1760⟩,⟨Z2613,(R Z5716 u127 127),Z2613,Z2613⟩,⟨Z3809,(R (R Z6660 u44 44) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4256,(R (R (R Z6879 u44 44) u108 108) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z4855 u117 117),(R (R (R Z7813 u44 44) u108 108) u116 116),Z1129⟩,⟨Z1951,Z5476,Z1951,Z1951⟩,⟨(R u121 Z2964 121),Z5855,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4406 u93 93) u117 117),(R Z7070 u16 16),(R u71 Z367 71)⟩,⟨Z1339,(R Z5228 u93 93),Z1339,Z1339⟩,⟨(R u121 Z2119 121),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,Z6192,Z3386,Z3386⟩⟩,⟨⟨(R u92 Z584 92),(R Z4590 u109 109),(R (R Z7287 u44 44) u108 108),(R u92 Z584 92)⟩,⟨Z1606,(R Z5313 u93 93),Z1606,Z1606⟩,⟨Z2426,(R Z5642 u127 127),Z2426,Z2426⟩,⟨Z3619,Z6452,Z3619,Z3619⟩⟩,⟨⟨(R u84 Z905 84),(R Z4732 u127 127),Z7533,(R u84 Z905 84)⟩,⟨Z1791,(R Z5395 u109 109),Z1791,Z1791⟩,⟨(R Z2662 u116 116),Z5738,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3866,(R Z6704 u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3999,(R Z6764 u16 16),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z4793,(R (R Z7627 u44 44) u108 108),(R u84 Z999 84)⟩,⟨Z1830,(R Z5421 u93 93),Z1830,Z1830⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5773 u127 127),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4307,(R (R (R Z6942 u16 16) u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),Z4883,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1995 7),(R Z5502 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6006,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z452 14),Z4451,(R (R Z7141 u44 44) u108 108),(R u14 Z452 14)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5252,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2209,(R Z5590 u109 109),Z2209,Z2209⟩,⟨Z3454,(R (R Z6280 u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R Z4636 u109 109) u117 117),Z7347,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5338 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5671 u127 127),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3713,Z6532,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4048 u127 127),Z6812,(R u65 Z33 65)⟩,⟨Z1049,(R Z4820 u93 93),(R (R Z7682 u44 44) u108 108),Z1049⟩,⟨(R (R Z1870 u108 108) u116 116),Z5438,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 Z2914 120),Z5802,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4343,(R Z6990 u116 116),(R u7 Z304 7)⟩,⟨(R u120 Z1224 120),Z5196,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2035,(R (R Z5524 u93 93) u109 109),Z2035,Z2035⟩,⟨(R (R Z3232 u61 61) u64 64),Z6076,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4497 u117 117),(R (R Z7184 u44 44) u108 108),Z493⟩,⟨Z1461,Z5270,Z1461,Z1461⟩,⟨(R Z2240 u108 108),Z5608,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3524,(R Z6340 u16 16),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R Z4670 u127 127),(R (R (R Z7393 u44 44) u108 108) u116 116),(R u1 Z817 1)⟩,⟨Z1746,Z5357,Z1746,Z1746⟩,⟨(R u54 Z2567 54),Z5696,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3759,Z6620,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u109 109),Z6855,(R u65 Z67 65)⟩,⟨Z1104,Z4840,(R (R Z7778 u44 44) u108 108),Z1104⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5463 u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4380 u93 93),(R Z7038 u16 16),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5213,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2073 120),(R Z5545 u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3352,Z6146,Z3352,Z3352⟩⟩,⟨⟨Z546,(R Z4540 u117 117),(R (R Z7261 u44 44) u108 108),Z546⟩,⟨Z1562,Z5292,Z1562,Z1562⟩,⟨Z2407,(R Z5627 u109 109),Z2407,Z2407⟩,⟨Z3593,Z6408,Z3593,Z3593⟩⟩,⟨⟨Z882,Z4703,(R (R (R Z7475 u16 16) u44 44) u108 108),Z882⟩,⟨Z1764,Z5377,Z1764,Z1764⟩,⟨Z2626,(R Z5721 u117 117),Z2626,Z2626⟩,⟨Z3833,(R (R Z6674 u44 44) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z156,Z4264,Z6889,Z156⟩,⟨(R u7 Z1139 7),Z4862,Z7822,(R u7 Z1139 7)⟩,⟨Z1963,(R Z5481 u109 109),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z5862 u127 127),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z387,(R Z4415 u93 93),(R (R (R Z7078 u16 16) u44 44) u108 108),Z387⟩,⟨(R Z1362 u28 28),(R Z5233 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5567 u93 93),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3424,Z6216,Z3424,Z3424⟩⟩,⟨⟨Z599,Z4599,(R Z7295 u16 16),Z599⟩,⟨(R u92 Z1637 92),Z5318,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z5649 u117 117) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3644,Z6470,Z3644,Z3644⟩⟩,⟨⟨Z917,Z4771,(R (R Z7553 u44 44) u108 108),Z917⟩,⟨Z1797,(R Z5399 u117 117),Z1797,Z1797⟩,⟨Z2668,(R Z5743 u117 117),Z2668,Z2668⟩,⟨Z3881,Z6717,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4010,(R (R Z6775 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),(R Z4798 u127 127),(R Z7641 u116 116),(R u84 Z1008 84)⟩,⟨(R Z1839 u44 44),(R Z5425 u93 93),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5778 u127 127),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4312 u127 127),(R Z6957 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),Z4889,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2010 71),(R Z5509 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6016 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z459 14),Z4464,(R Z7150 u116 116),(R u14 Z459 14)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5257 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2214 u44 44),(R Z5594 u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3489,(R Z6296 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4646 u109 109) u127 127),(R (R Z7366 u44 44) u108 108),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5342,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R Z5676 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,Z6584,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,Z6818,(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4826,(R (R Z7708 u44 44) u108 108),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1876,Z5444,Z1876,Z1876⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z5809,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4352,(R (R Z7012 u44 44) u108 108),(R u7 Z317 7)⟩,⟨Z1235,(R Z5200 u109 109),Z1235,Z1235⟩,⟨(R Z2053 u56 56),(R (R Z5528 u93 93) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3318,(R (R Z6088 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z514,Z4506,(R (R (R Z7198 u16 16) u44 44) u108 108),Z514⟩,⟨(R (R Z1472 u30 30) u61 61),Z5275,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5612,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3547,Z6352,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),Z4676,(R Z7417 u16 16),(R u65 Z840 65)⟩,⟨Z1752,(R Z5362 u127 127),Z1752,Z1752⟩,⟨Z2576,(R Z5701 u127 127),Z2576,Z2576⟩,⟨Z3764,Z6636,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,(R (R Z6865 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1116,Z4844,(R Z7785 u116 116),Z1116⟩,⟨Z1925,Z5467,Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4392 u93 93) u109 109),(R (R Z7049 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5218 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2083,(R (R Z5551 u93 93) u109 109),Z2083,Z2083⟩,⟨Z3359,(R Z6162 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4554,Z7272,(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1569,(R Z5299 u117 117),Z1569,Z1569⟩,⟨Z2412,Z5632,Z2412,Z2412⟩,⟨Z3609,Z6426,Z3609,Z3609⟩⟩,⟨⟨(R Z887 u20 20),(R Z4708 u127 127),(R (R (R (R Z7484 u16 16) u44 44) u108 108) u116 116),(R Z887 u20 20)⟩,⟨Z1771,(R Z5382 u109 109),Z1771,Z1771⟩,⟨Z2637,(R Z5726 u109 109),Z2637,Z2637⟩,⟨Z3854,Z6688,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4278,Z6896,(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R Z4867 u127 127),(R (R Z7829 u44 44) u108 108),(R u7 Z1146 7)⟩,⟨(R Z1973 u118 118),(R Z5486 u109 109),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4419 u93 93) u127 127),Z7095,(R u65 Z415 65)⟩,⟨(R Z1366 u28 28),Z5237,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5572 u93 93),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3430,Z6232,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z606 14),Z4614,(R Z7301 u16 16),(R u14 Z606 14)⟩,⟨(R u92 Z1644 92),Z5322,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5655 u109 109),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3651,Z6484,Z3651,Z3651⟩⟩,⟨⟨(R Z940 u20 20),Z4775,(R (R Z7563 u44 44) u108 108),(R Z940 u20 20)⟩,⟨Z1813,(R Z5404 u117 117),Z1813,Z1813⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z5752 u127 127),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3886,Z6725,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R (R Z6791 u16 16) u116 116),(R u65 Z25 65)⟩,⟨Z1023,Z4807,Z7661,Z1023⟩,⟨Z1848,(R (R Z5430 u93 93) u127 127),Z1848,Z1848⟩,⟨Z2838,(R (R Z5785 u117 117) u127 127),Z2838,Z2838⟩⟩,⟨⟨Z270,Z4322,Z6971,Z270⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z4894 u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),(R (R Z5513 u93 93) u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6032,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z482,Z4478,(R (R Z7159 u44 44) u108 108),Z482⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5261,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2230,Z5599,Z2230,Z2230⟩,⟨Z3501,(R Z6314 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z803,Z4651,Z7377,Z803⟩,⟨Z1724,Z5346,Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z5682 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,Z6592,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4206,(R (R Z6825 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u54 Z1080 54),(R Z4830 u109 109),(R (R Z7727 u44 44) u108 108),(R u54 Z1080 54)⟩,⟨Z1888,Z5452,Z1888,Z1888⟩,⟨(R u57 Z2941 57),(R Z5816 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4356 u117 117),(R (R Z7023 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R Z5204 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2059 120),(R Z5535 u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3323,Z6102,Z3323,Z3323⟩⟩,⟨⟨Z523,(R Z4511 u127 127),Z7218,Z523⟩,⟨Z1553,Z5280,Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z5617 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3566,Z6376,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z849 65),Z4687,(R Z7438 u16 16),(R u65 Z849 65)⟩,⟨Z1756,Z5367,Z1756,Z1756⟩,⟨(R (R Z2607 u116 116) u118 118),Z5711,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3793,(R Z6648 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,Z6871,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1125 u118 118),Z4850,(R (R (R Z7792 u44 44) u108 108) u116 116),(R Z1125 u118 118)⟩,⟨(R u54 Z1934 54),(R Z5472 u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2960 121),(R Z5846 u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4402 u93 93),Z7057,(R u71 Z363 71)⟩,⟨Z1322,(R Z5224 u93 93),Z1322,Z1322⟩,⟨(R u57 Z2097 57),(R (R Z5558 u93 93) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3380,(R Z6176 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z577,(R Z4575 u117 117),(R (R Z7279 u44 44) u108 108),Z577⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5305,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2418,(R Z5637 u127 127),Z2418,Z2418⟩,⟨Z3614,(R (R Z6436 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z897,(R (R Z4719 u117 117) u127 127),Z7506,Z897⟩,⟨Z1779,(R Z5390 u109 109),Z1779,Z1779⟩,⟨Z2656,Z5732,Z2656,Z2656⟩,⟨Z3861,(R (R (R Z6696 u44 44) u108 108) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4286,(R Z6917 u16 16),(R u84 Z183 84)⟩,⟨(R u71 Z1161 71),Z4871,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u71 Z1161 71)⟩,⟨Z1977,(R Z5490 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3031 57),(R Z5972 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4430,Z7107,(R u65 Z424 65)⟩,⟨(R u92 Z1374 92),Z5242,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2185 u108 108),(R (R Z5577 u93 93) u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3439,Z6248,Z3439,Z3439⟩⟩,⟨⟨Z625,(R Z4622 u109 109),Z7320,Z625⟩,⟨Z1659,(R Z5328 u93 93),Z1659,Z1659⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z5661,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3668,Z6508,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z947 84),(R Z4780 u117 117),Z7598,(R u84 Z947 84)⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨(R u54 Z2720 54),(R Z5761 u109 109),(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3967,(R Z6733 u16 16),Z3967,Z3967⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3992,Z6755,(R u1 Z10 1)⟩,⟨Z969,Z4787,(R (R Z7619 u44 44) u108 108),Z969⟩,⟨Z1824,(R Z5418 u93 93),Z1824,Z1824⟩,⟨(R u54 Z2729 54),Z5769,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4298 u117 117),(R Z6937 u16 16),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z4879 u109 109) u117 117),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),(R Z5498 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),Z5996,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u14 Z441 14),Z4443,Z7122,(R u14 Z441 14)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5249,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2202,Z5587,Z2202,Z2202⟩,⟨Z3447,Z6270,Z3447,Z3447⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z4632 u109 109),Z7337,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5333 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5667,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3707,Z6522,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4043,Z6806,(R u65 Z30 65)⟩,⟨Z1044,(R Z4816 u93 93),(R (R Z7674 u44 44) u108 108),Z1044⟩,⟨(R Z1867 u116 116),(R Z5435 u109 109),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2857 120),Z5796,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4334,Z6983,(R Z297 u78 78)⟩,⟨(R u84 Z1219 84),Z5193,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2024,(R Z5519 u93 93),Z2024,Z2024⟩,⟨(R u126 Z3209 126),Z6056,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z490,Z4490,Z7176,Z490⟩,⟨(R u92 Z1439 92),(R Z5267 u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2237 u108 108),(R Z5604 u117 117),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3519,(R Z6332 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R Z809 u79 79),Z4666,(R Z7386 u116 116),(R Z809 u79 79)⟩,⟨Z1741,Z5352,Z1741,Z1741⟩,⟨(R u54 Z2561 54),(R Z5689 u117 117),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3756,Z6612,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4211,Z6849,(R u65 Z64 65)⟩,⟨(R u54 Z1092 54),(R Z4837 u127 127),(R (R Z7772 u44 44) u108 108),(R u54 Z1092 54)⟩,⟨Z1898,Z5458,Z1898,Z1898⟩,⟨(R u121 Z2949 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4371 u93 93),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),Z5210,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2070 120),(R (R Z5541 u93 93) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3339,Z6126,Z3339,Z3339⟩⟩,⟨⟨Z543,Z4529,(R (R Z7244 u44 44) u108 108),Z543⟩,⟨Z1558,(R (R Z5288 u109 109) u117 117),Z1558,Z1558⟩,⟨Z2403,(R Z5624 u127 127),Z2403,Z2403⟩,⟨Z3579,Z6392,Z3579,Z3579⟩⟩,⟨⟨Z859,(R Z4695 u117 117),(R Z7468 u16 16),Z859⟩,⟨Z1761,(R Z5374 u109 109),Z1761,Z1761⟩,⟨Z2619,(R Z5717 u109 109),Z2619,Z2619⟩,⟨Z3823,Z6664,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4258 u93 93),(R (R Z6880 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4858 u127 127),Z7818,(R u7 Z1132 7)⟩,⟨Z1954,(R Z5477 u117 117),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5856 u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4407 u93 93) u117 117),(R Z7073 u16 16),(R u71 Z368 71)⟩,⟨Z1341,(R Z5229 u93 93),Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R (R Z5564 u93 93) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3388,Z6200,Z3388,Z3388⟩⟩,⟨⟨(R u92 Z586 92),Z4594,(R (R (R Z7288 u44 44) u108 108) u116 116),(R u92 Z586 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5314,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2427,(R Z5643 u117 117),Z2427,Z2427⟩,⟨Z3620,Z6460,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z906 84),Z4768,Z7540,(R u84 Z906 84)⟩,⟨Z1793,(R (R Z5396 u109 109) u127 127),Z1793,Z1793⟩,⟨(R Z2663 u116 116),(R Z5739 u117 117),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3868,Z6708,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4000,Z6770,(R u1 Z17 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4794,(R (R (R Z7628 u44 44) u108 108) u116 116),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1831,(R Z5422 u93 93),Z1831,Z1831⟩,⟨(R u62 (R u54 Z2780 54) 62),Z5774,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4308,Z6950,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,Z4884,Z1177,Z1177⟩,⟨(R u7 Z1996 7),(R Z5504 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),Z6008,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4455 u117 117),Z7146,(R u14 Z453 14)⟩,⟨(R u92 Z1426 92),Z5253,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2210 u44 44),Z5591,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3456,Z6284,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z4642 u109 109),(R (R Z7349 u44 44) u108 108),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5339 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z5672 u109 109),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3715,Z6572,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4191,(R (R Z6814 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R (R Z4822 u93 93) u117 117),(R (R (R Z7683 u44 44) u108 108) u116 116),(R Z1072 u117 117)⟩,⟨Z1871,(R Z5439 u117 117),Z1871,Z1871⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z5803 u117 117),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4345,Z7003,(R u7 Z305 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5197,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2041,(R Z5525 u93 93),Z2041,Z2041⟩,⟨(R (R Z3233 u61 61) u64 64),Z6080,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z497,(R Z4498 u117 117),Z7185,Z497⟩,⟨(R (R Z1469 u30 30) u61 61),Z5271,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2241,(R Z5609 u109 109),Z2241,Z2241⟩,⟨Z3525,(R (R Z6342 u16 16) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R Z4671 u127 127),(R (R Z7394 u44 44) u108 108),(R u1 Z823 1)⟩,⟨Z1749,Z5358,Z1749,Z1749⟩,⟨Z2570,(R Z5697 u127 127),Z2570,Z2570⟩,⟨Z3760,(R Z6624 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4226,Z6857,(R u65 Z68 65)⟩,⟨Z1105,(R Z4841 u109 109),Z7782,Z1105⟩,⟨(R (R Z1922 u109 109) u117 117),Z5464,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2953 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4386 u93 93),Z7041,(R u7 Z337 7)⟩,⟨(R Z1282 u93 93),(R Z5214 u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u120 Z2075 120),(R (R Z5547 u93 93) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3353,Z6148,Z3353,Z3353⟩⟩,⟨⟨Z548,Z4548,Z7262,Z548⟩,⟨Z1563,(R Z5294 u117 117),Z1563,Z1563⟩,⟨Z2408,(R (R Z5628 u109 109) u117 117),Z2408,Z2408⟩,⟨Z3595,Z6416,Z3595,Z3595⟩⟩,⟨⟨Z884,Z4704,(R (R Z7477 u16 16) u116 116),Z884⟩,⟨Z1765,(R Z5378 u117 117),Z1765,Z1765⟩,⟨Z2632,Z5723,Z2632,Z2632⟩,⟨Z3835,(R (R Z6676 u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z159,Z4266,Z6892,Z159⟩,⟨(R u7 Z1141 7),Z4863,(R (R Z7823 u44 44) u108 108),(R u7 Z1141 7)⟩,⟨Z1965,(R Z5482 u109 109),Z1965,Z1965⟩,⟨Z3018,(R Z5864 u117 117),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),(R Z4416 u93 93),(R (R Z7080 u16 16) u116 116),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R Z5234 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5568 u93 93) u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3425,(R (R Z6218 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z602 14),Z4602,(R Z7296 u16 16),(R u14 Z602 14)⟩,⟨(R u92 Z1638 92),(R Z5319 u109 109),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5652 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3645,Z6472,Z3645,Z3645⟩⟩,⟨⟨Z932,Z4772,(R (R Z7557 u44 44) u108 108),Z932⟩,⟨Z1799,Z5401,Z1799,Z1799⟩,⟨Z2669,(R Z5746 u127 127),Z2669,Z2669⟩,⟨Z3882,Z6719,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4012,Z6776,(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4799 u93 93),Z7653,(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1842 u44 44),(R Z5426 u93 93),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5779 u117 117),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z247,(R Z4316 u93 93),Z6962,Z247⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z4890 u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2012 71),(R Z5510 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6020,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z470,(R Z4466 u127 127),Z7152,Z470⟩,⟨(R u92 Z1430 92),Z5258,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2215,Z5596,Z2215,Z2215⟩,⟨Z3491,(R Z6300 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4647 u109 109) u127 127),Z7367,(R u7 Z723 7)⟩,⟨Z1706,Z5343,Z1706,Z1706⟩,⟨(R u57 Z2518 57),(R Z5679 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,(R (R Z6586 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4197 u93 93),Z6820,(R u1 Z38 1)⟩,⟨Z1076,Z4827,(R (R Z7714 u44 44) u108 108),Z1076⟩,⟨Z1879,Z5448,Z1879,Z1879⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z5810 u127 127),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4353 u117 117),Z7016,(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),Z5201,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2054 u56 56),(R Z5530 u93 93),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3319,Z6092,Z3319,Z3319⟩⟩,⟨⟨Z515,Z4508,(R (R Z7200 u16 16) u116 116),Z515⟩,⟨(R u126 Z1541 126),(R Z5276 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5613 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,Z6356,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R Z4677 u117 117),(R (R (R Z7419 u16 16) u44 44) u108 108),(R u65 Z843 65)⟩,⟨Z1753,Z5363,Z1753,Z1753⟩,⟨(R u54 Z2579 54),(R Z5703 u117 117),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3776,(R (R Z6638 u44 44) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z87,Z4235,Z6868,Z87⟩,⟨Z1119,(R Z4845 u117 117),Z7786,Z1119⟩,⟨(R u54 Z1927 54),Z5468,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2957 121),Z5838,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4396 u93 93),(R Z7053 u16 16),(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5221 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2086 57),(R Z5552 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R Z6164 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z573,(R Z4560 u109 109),(R (R Z7274 u44 44) u108 108),Z573⟩,⟨Z1574,Z5301,Z1574,Z1574⟩,⟨Z2413,Z5633,Z2413,Z2413⟩,⟨Z3610,Z6428,Z3610,Z3610⟩⟩,⟨⟨(R Z888 u20 20),(R Z4715 u117 117),(R (R (R Z7485 u16 16) u44 44) u108 108),(R Z888 u20 20)⟩,⟨Z1773,Z5384,Z1773,Z1773⟩,⟨Z2651,(R (R Z5728 u109 109) u117 117),Z2651,Z2651⟩,⟨Z3858,(R (R Z6690 u44 44) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4282 u109 109),(R (R Z6897 u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u7 Z1148 7),(R Z4868 u109 109),(R (R Z7833 u44 44) u108 108),(R u7 Z1148 7)⟩,⟨(R Z1974 u118 118),(R (R Z5487 u109 109) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3022 57),Z5956,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4420 u93 93) u127 127),Z7101,(R u65 Z418 65)⟩,⟨(R u92 Z1370 92),Z5238,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2171,(R (R Z5573 u93 93) u117 117),Z2171,Z2171⟩,⟨Z3433,(R Z6236 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R u14 Z609 14),Z4616,(R (R (R Z7303 u16 16) u44 44) u108 108),(R u14 Z609 14)⟩,⟨Z1646,(R Z5323 u117 117),Z1646,Z1646⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z5657,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3656,(R Z6488 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R Z941 u20 20),(R Z4776 u109 109),Z7569,(R Z941 u20 20)⟩,⟨Z1814,Z5406,Z1814,Z1814⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5753 u109 109),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3939,(R (R Z6727 u44 44) u108 108),Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,Z6794,(R u65 Z26 65)⟩,⟨Z1025,(R Z4809 u117 117),Z7667,Z1025⟩,⟨Z1851,Z5431,Z1851,Z1851⟩,⟨Z2839,(R Z5788 u127 127),Z2839,Z2839⟩⟩,⟨⟨Z292,Z4328,Z6973,Z292⟩,⟨(R u84 Z1209 84),(R Z4897 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),(R Z5514 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),Z6040,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z486,(R Z4484 u109 109),(R (R Z7163 u44 44) u108 108),Z486⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5262,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2232,(R Z5600 u109 109),Z2232,Z2232⟩,⟨Z3503,(R Z6316 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4654,(R (R Z7379 u44 44) u108 108),(R (R Z805 u78 78) u79 79)⟩,⟨Z1726,Z5347,Z1726,Z1726⟩,⟨(R u121 Z2547 121),(R Z5685 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R Z6596 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4207,Z6826,(R u1 Z43 1)⟩,⟨Z1082,Z4831,(R (R (R Z7728 u44 44) u108 108) u116 116),Z1082⟩,⟨Z1893,(R Z5453 u127 127),Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R Z5817 u109 109),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4362,(R Z7025 u116 116),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2062 120),(R Z5536 u93 93),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3325,Z6108,Z3325,Z3325⟩⟩,⟨⟨Z529,Z4519,(R (R Z7223 u44 44) u108 108),Z529⟩,⟨Z1554,(R Z5281 u117 117),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z5619,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3569,Z6378,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),Z4688,(R (R (R Z7440 u16 16) u44 44) u108 108),(R u65 Z851 65)⟩,⟨Z1757,(R Z5369 u117 117),Z1757,Z1757⟩,⟨(R (R Z2608 u116 116) u118 118),Z5712,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3799,Z6652,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4253,Z6873,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1126 u118 118),Z4852,(R (R Z7799 u44 44) u108 108),(R Z1126 u118 118)⟩,⟨(R u54 Z1936 54),(R Z5473 u109 109),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2961 121),(R Z5848 u117 117),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4403 u93 93),Z7062,(R u71 Z364 71)⟩,⟨(R u92 Z1325 92),(R Z5225 u93 93),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u57 Z2099 57),(R (R Z5559 u93 93) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3382,Z6180,Z3382,Z3382⟩⟩,⟨⟨(R u92 Z578 92),(R Z4576 u117 117),Z7280,(R u92 Z578 92)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5308 u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2420,Z5638,Z2420,Z2420⟩,⟨Z3615,Z6440,Z3615,Z3615⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z4720 u117 117) u127 127),(R Z7510 u116 116),(R u84 Z901 84)⟩,⟨Z1787,(R Z5391 u109 109),Z1787,Z1787⟩,⟨Z2658,Z5733,Z2658,Z2658⟩,⟨Z3862,(R (R Z6698 u44 44) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4288,Z6920,(R u84 Z186 84)⟩,⟨(R u71 Z1163 71),(R Z4872 u117 117),(R (R Z7839 u44 44) u108 108),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z5493 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z5976,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4431,Z7109,(R u65 Z427 65)⟩,⟨(R u92 Z1375 92),(R Z5243 u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2186 u108 108),(R (R Z5580 u93 93) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3441,Z6252,Z3441,Z3441⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R Z4623 u109 109),Z7323,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5329 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z5662 u127 127),Z2482,Z2482⟩,⟨Z3670,Z6512,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z948 84),Z4782,Z7599,(R u84 Z948 84)⟩,⟨Z1818,(R Z5411 u127 127),Z1818,Z1818⟩,⟨(R u54 Z2722 54),(R Z5762 u109 109),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3983,Z6735,Z3983,Z3983⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36261 ok36261)
