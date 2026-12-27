import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s19652 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 819749696892747820) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 1103503968455868496) (lf 3288670217) (lf 3288670217)) (lf 114912724033677) (lf 3293467)) (node (node (lf 80999653353768227677749252) (lf 98962758090804) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 7674701301061115166742) (lf 12819243183) (lf 12819243183)) (lf 8120967255) (lf 3506547)) (node (node (lf 14161240211) (lf 105561170034752) (lf 14161240211) (lf 14161240211)) (lf 105015642841255) (lf 131407277777063) (lf 6346436651858344083484)) (node (node (lf 6375858207) (lf 1103464381473275916) (lf 6375858207) (lf 6375858207)) (lf 13624713411) (lf 132506789224625) (lf 8855446047466539712540))) (node (node (node (lf 1204363) (lf 94564711579692) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 6272559594774731063308) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 7449731143) (lf 3178801)) (node (node (lf 253969) (lf 98964100382772) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 999903577189629984) (lf 106114751783085) (lf 106114751783085)) (lf 122060489244826) (lf 85770967367708)) (node (node (lf 7822230220957683957892) (lf 1008922871206690900) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362510377) (lf 132506789404841) (lf 8633850931400998748188)) (node (node (lf 11476967587) (lf 1103496267847827476) (lf 11476967587) (lf 11476967587)) (lf 954875284410613892) (lf 2023635) (lf 8855247895680004816936))) (node (node (node (lf 11074084997) (lf 7822239241346715402292) (lf 11074084997) (lf 11074084997)) (node (lf 3020251173) (lf 7231862344203410636812) (lf 3020251173) (lf 3020251173)) (lf 123709085573325) (lf 3293515)) (node (node (lf 1433759) (lf 8265096208204882935862) (lf 1433759) (lf 1433759)) (node (lf 8855234388183685070992) (lf 1044931881982099498) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 122610177917086) (lf 819754097288069172)) (node (node (lf 1269787) (lf 1053962166686400598) (lf 1269787) (lf 1269787)) (lf 532509) (lf 1071986469458493610) (lf 7822239228152575868956)) (node (node (lf 99517413531813) (lf 134704133701664) (lf 99517413531813) (lf 99517413531813)) (lf 663623) (lf 16577781943) (lf 8633941009990616088616))) (node (node (node (lf 1368199) (lf 8633941016587685855284) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 936830091722489876) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14698569923) (lf 3424613)) (node (node (lf 11879456909) (lf 7822338327135587500096) (lf 11879456909) (lf 11879456909)) (node (lf 434227) (lf 8191291225207982391364) (lf 434227) (lf 434227)) (lf 15772475619) (lf 954863185889493046)) (node (node (lf 2214830093) (lf 1080990362460094566) (lf 2214830093) (lf 2214830093)) (lf 4362592305) (lf 131407411994831) (lf 918820093944234012)) (node (node (lf 127005875314855) (lf 1103496269324222506) (lf 127005875314855) (lf 127005875314855)) (lf 129207314768067) (lf 3195149) (lf 1035920281325846568)))) (node (node (node (node (lf 548875) (lf 864785692227010604) (lf 548875) (lf 548875)) (node (lf 97318121824393) (lf 1103512765488545886) (lf 97318121824393) (lf 97318121824393)) (lf 1062963875027697804) (lf 3244321)) (node (node (lf 95118293082253) (lf 98964100268084) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 7674737329858134196246) (lf 16040452267) (lf 16040452267)) (lf 991317) (lf 3219847)) (node (node (lf 10537312403) (lf 8634085138372831739968) (lf 10537312403) (lf 10537312403)) (lf 855784546461073558) (lf 131407143526567) (lf 7822176177757792567324)) (node (node (lf 12819095703) (lf 1103486371706159116) (lf 12819095703) (lf 12819095703)) (lf 14161600707) (lf 1085498367650955440) (lf 1053928082765594652))) (node (node (node (lf 1597587) (lf 981879284820557868) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 7305577262904345001996) (lf 129204361732267) (lf 129204361732267)) (lf 14966989007) (lf 3178809)) (node (node (lf 385055) (lf 7527136373262611120182) (lf 385055) (lf 385055)) (node (lf 132504104607919) (lf 127556502716448) (lf 132504104607919) (lf 132504104607919)) (lf 1826911) (lf 1053928083772227612)) (node (node (lf 10256777044239291965446) (lf 981901273710936148) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1405158271735988264) (lf 16108036264) (lf 7527082315773431414812)) (node (node (lf 15235080355) (lf 1103489670912180246) (lf 15235080355) (lf 15235080355)) (lf 1630279) (lf 1728691) (lf 819747496929968168))) (node (node (node (lf 13221601413) (lf 819754094939258932) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 7010555458514021908492) (lf 26941055082509) (lf 26941055082509)) (lf 123709085556881) (lf 3391829)) (node (node (lf 1187857) (lf 100062269718582) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1044942877501194288) (lf 1466419) (lf 1466419)) (lf 53332689952801) (lf 954862086109429812)) (node (node (lf 14698127515) (lf 131949449314390) (lf 14698127515) (lf 14698127515)) (lf 1564735) (lf 15906726061) (lf 819740902141902876)) (node (node (lf 774711505958748292) (lf 1103478676735262756) (lf 774711505958748292) (lf 774711505958748292)) (lf 5436383241) (lf 210014640652382) (lf 918826691014000680))) (node (node (node (lf 11342520453) (lf 8265060178308352278580) (lf 11342520453) (lf 11342520453)) (node (lf 3288719403) (lf 7010555462912068419604) (lf 3288719403) (lf 3288719403)) (lf 117112149942421) (lf 3441003)) (node (node (lf 14027202705) (lf 8265096213702441074752) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 7674755370644922777670) (lf 99517816152213) (lf 99517816152213)) (lf 15772442787) (lf 116554944118795)) (node (node (lf 10537353356) (lf 134699301470216) (lf 10537353356) (lf 10537353356)) (lf 532513) (lf 1080995317913600174) (lf 954848889621086236)) (node (node (lf 8486322024707362447494) (lf 1103490773108179006) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8634058123378647646346) (lf 3260687) (lf 7527082324569524437036)))) (node (node (node (node (lf 1106053) (lf 864785694508711980) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 7674728314962298044424) (lf 128104984289445) (lf 128104984289445)) (lf 5436465227) (lf 3211559)) (node (node (lf 112710479093893) (lf 8855419039062914973748) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 1071984264730230806) (lf 1450033) (lf 1450033)) (lf 1558297154224275530) (lf 3408255)) (node (node (lf 10537312389) (lf 1053947873974894656) (lf 10537312389) (lf 10537312389)) (lf 1107989974220062870) (lf 131407143297191) (lf 6715389547731715719196)) (node (node (lf 10625756950164884652048) (lf 1103503963892465676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1613893) (lf 811091) (lf 6715425583125804515368))) (node (node (node (lf 872488965) (lf 1008900882584829996) (lf 872488965) (lf 872488965)) (node (lf 11745452195) (lf 1044916486805815308) (lf 11745452195) (lf 11745452195)) (lf 16040714443) (lf 3309887)) (node (node (lf 1187975) (lf 8265006136212335362102) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 130857453862944) (lf 106114751766673) (lf 106114751766673)) (lf 6376087639) (lf 810740301231980584)) (node (node (lf 819742003734659206) (lf 1008922871475208276) (lf 819742003734659206) (lf 819742003734659206)) (lf 12013887643) (lf 1630363545429098538) (lf 8264952078723155656732)) (node (node (lf 1351717) (lf 134700509429786) (lf 1351717) (lf 1351717)) (lf 113263053914246) (lf 2023543) (lf 8633895973994342301736))) (node (node (node (lf 7231862348606289805445) (lf 819754096281436212) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577771) (lf 8781541968785162420236) (lf 130304007577771) (lf 130304007577771)) (lf 1080987069898670224) (lf 3440987)) (node (node (lf 5435957261) (lf 981884782378696758) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1044957171152568368) (lf 12148170915) (lf 12148170915)) (lf 1843422) (lf 1008905281637974068)) (node (node (lf 1286173) (lf 1080983765390327898) (lf 1286173) (lf 1286173)) (lf 12953575599) (lf 1957999) (lf 8043645193033766928412)) (node (node (lf 88858040197222780681601030) (lf 134705745002532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 58829979623499) (lf 3318163) (lf 1008898681950879784))) (node (node (node (lf 221195) (lf 8265096207105371308084) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 8191291198819703324692) (lf 3154468903) (lf 3154468903)) (lf 134154714382484) (lf 3309935)) (node (node (lf 1812127763) (lf 8855392024062220468288) (lf 1812127763) (lf 1812127763)) (node (lf 134152566636692) (lf 8781587036667273412678) (lf 134152566636692) (lf 134152566636692)) (lf 195719848296484) (lf 116557293224020)) (node (node (lf 2214846487) (lf 1103486371437723656) (lf 2214846487) (lf 2214846487)) (lf 1581246) (lf 62129856716849) (lf 1008892084881113116)) (node (node (lf 2751782949) (lf 1103492972534120516) (lf 2751782949) (lf 2751782949)) (lf 42336231399437) (lf 3211543) (lf 8264952087519248678956)))) (node (node (node (node (lf 1597573) (lf 8265096202707324796972) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 5682263784414951669772) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5302214727) (lf 3326247)) (node (node (lf 7526974222789667537028) (lf 8634085131775761973300) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446953) (lf 127554354970656) (lf 62126769446953) (lf 62126769446953)) (lf 122610245066955) (lf 774704907143184412)) (node (node (lf 14295408773) (lf 1008918474770874444) (lf 14295408773) (lf 14295408773)) (lf 8120623157) (lf 8781695141208057757862) (lf 774704903586414620)) (node (node (lf 2617548835) (lf 1103473178103300116) (lf 2617548835) (lf 2617548835)) (lf 55531042086981) (lf 2007267) (lf 8043591156435308150824))) (node (node (node (lf 4630618117) (lf 1053936878858616876) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 765688905285763084) (lf 1417261) (lf 1417261)) (lf 1712209) (lf 3260743)) (node (node (lf 1302667) (lf 8855301946572114755638) (lf 1302667) (lf 1302667)) (node (lf 132504104607913) (lf 1044946175230820388) (lf 132504104607913) (lf 132504104607913)) (lf 123160269373646) (lf 810742500255236140)) (node (node (lf 1228948) (lf 1080980466318475348) (lf 1228948) (lf 1228948)) (lf 11946770586) (lf 131407411765419) (lf 8855247889082935050268)) (node (node (lf 55528894341157) (lf 134701314785312) (lf 55528894341157) (lf 55528894341157)) (lf 1035941177349128326) (lf 974951) (lf 864783493203755048))) (node (node (node (lf 319495) (lf 8043645206227906461748) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 792714901499150356) (lf 130304007577765) (lf 130304007577765)) (lf 6107619411) (lf 3408225)) (node (node (lf 3288604689) (lf 100063612010550) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 7674737355146901635140) (lf 12282388627) (lf 12282388627)) (lf 1859683) (lf 1080962875944468532)) (node (node (lf 15944730714125) (lf 1053965466160939104) (lf 15944730714125) (lf 15944730714125)) (lf 864796144030826654) (lf 61030076833839) (lf 8633941003393546321948)) (node (node (lf 88859811120685952352403462) (lf 1103496269055787046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 129206509478091) (lf 3227913) (lf 981877085797302312))) (node (node (node (lf 1269899) (lf 8855392017465150701620) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1044925283570057238) (lf 7449468967) (lf 7449468967)) (lf 6510272597) (lf 3457393)) (node (node (lf 14161191059) (lf 105559827857472) (lf 14161191059) (lf 14161191059)) (lf 4228309031) (lf 128108608643271) (lf 123153356161035)) (node (node (lf 4228112411) (lf 1103496267042521096) (lf 4228112411) (lf 4228112411)) (lf 4765294659) (lf 132507192074449) (lf 8855419025868775440412)) (node (node (lf 2751782921) (lf 1103496271203270726) (lf 2751782921) (lf 2751782921)) (lf 114912724082885) (lf 3326231) (lf 7084369473998944649260))))) (node (node (node (node (node (lf 286725) (lf 8633895976193365557292) (lf 286725) (lf 286725)) (node (lf 97318121824421) (lf 134705745363024) (lf 97318121824421) (lf 97318121824421)) (lf 130306155323533) (lf 3326235)) (node (node (lf 81000833945388945089052676) (lf 1035926877187522612) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 7305793441184017317910) (lf 16040468655) (lf 16040468655)) (lf 991319) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 8265123235300205346880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642742935) (lf 135805324288199) (lf 6641584557038233780252)) (node (node (lf 10671579287) (lf 1103466580496564236) (lf 10671579287) (lf 10671579287)) (lf 14161584323) (lf 1085498367919587536) (lf 1008892086491807772))) (node (node (node (lf 1335435) (lf 94566053756972) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 6493920523659648335884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449862223) (lf 3211569)) (node (node (lf 385041) (lf 1035926878395613236) (lf 385041) (lf 385041)) (node (lf 132503030849709) (lf 891820483057057824) (lf 132503030849709) (lf 132503030849709)) (lf 122060489179290) (lf 1008892087498440732)) (node (node (lf 1237015) (lf 116554944135252) (lf 1237015) (lf 1237015)) (lf 8120705077) (lf 16108036326) (lf 774704905868115996)) (node (node (lf 12013838499) (lf 1103503964429336596) (lf 12013838499) (lf 12013838499)) (lf 112163408068740) (lf 2023603) (lf 810740299956912168))) (node (node (node (lf 13221568645) (lf 819754093999734836) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 7305649320498383061004) (lf 24741897609229) (lf 24741897609229)) (lf 132505178595533) (lf 3342667)) (node (node (lf 1695903) (lf 8634031089679745056822) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 8781541985277836836906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1843297) (lf 864790093830291508)) (node (node (lf 10404368998033136959498) (lf 123153356161110) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 434221) (lf 1062978719843958954) (lf 819740900799725596)) (node (node (lf 95119098552453) (lf 134705073340448) (lf 95119098552453) (lf 95119098552453)) (lf 5436399625) (lf 2007277) (lf 8855301938875533361192))) (node (node (node (lf 1630343) (lf 8855301945472603127860) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 999880487445200916) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14698569875) (lf 3506533)) (node (node (lf 14026940557) (lf 918839885153534016) (lf 14026940557) (lf 14026940557)) (node (lf 3557187621) (lf 1044949475913236548) (lf 3557187621) (lf 3557187621)) (lf 15504007363) (lf 100064886964278)) (node (node (lf 86322065875085) (lf 1080992561483350122) (lf 86322065875085) (lf 86322065875085)) (lf 4362592289) (lf 131407411994799) (lf 954848888681562140)) (node (node (lf 127005875298467) (lf 134705745051690) (lf 127005875298467) (lf 127005875298467)) (lf 8043708269824413548682) (lf 3244301) (lf 1053934679835361320)))) (node (node (node (node (lf 286739) (lf 8265006130714777223212) (lf 286739) (lf 286739)) (node (lf 128104984289447) (lf 134706148212846) (lf 128104984289447) (lf 128104984289447)) (lf 1062962225558880396) (lf 3277089)) (node (node (lf 112710479126669) (lf 8265123228703135580212) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 8781541974282720559126) (lf 12819226791) (lf 12819226791)) (lf 991329) (lf 3416479)) (node (node (lf 12147925139) (lf 1008911877701107776) (lf 12147925139) (lf 12147925139)) (lf 1107989974220161190) (lf 127008828350631) (lf 756690506016423964)) (node (node (lf 14966579351) (lf 1103489670241091596) (lf 14966579351) (lf 14966579351)) (lf 15235342531) (lf 1085497268139327664) (lf 1080949680529866780))) (node (node (node (lf 1597603) (lf 1008900881242652716) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 7453151215494289850380) (lf 11611234467) (lf 11611234467)) (lf 16040730831) (lf 3227961)) (node (node (lf 647215) (lf 7822284278442500816950) (lf 647215) (lf 647215)) (node (lf 106114751766697) (lf 936857579513495584) (lf 106114751766697) (lf 106114751766697)) (lf 53332690034775) (lf 1080949681536499740)) (node (node (lf 84023517546408279781031942) (lf 8634058127770183745620) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1405189058732671028) (lf 1925227) (lf 7822230220953321111580)) (node (node (lf 12013887651) (lf 1103490770423824406) (lf 12013887651) (lf 12013887651)) (lf 6912860231) (lf 1108019663920054450) (lf 8043600163634562908200))) (node (node (node (lf 11074183301) (lf 8486322028001467220020) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 1044931879968833548) (lf 3020201997) (lf 3020201997)) (lf 132505178579089) (lf 3490133)) (node (node (lf 1140957193) (lf 1053942375477067830) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 7674737344151785357360) (lf 3691421747) (lf 3691421747)) (lf 6510223393) (lf 954862086377865268)) (node (node (lf 14698143899) (lf 1008926170010091610) (lf 14698143899) (lf 14698143899)) (lf 4362592311) (lf 16175177933) (lf 7527136358968959959068)) (node (node (lf 810740302977712260) (lf 1103489671851704356) (lf 810740302977712260) (lf 810740302977712260)) (lf 565257) (lf 210014640652350) (lf 8265096200508301541416))) (node (node (node (lf 11342585993) (lf 918833288083767348) (lf 11342585993) (lf 11342585993)) (node (lf 3288719399) (lf 1044931880505704468) (lf 3288719399) (lf 3288719399)) (lf 134154714497220) (lf 3457387)) (node (node (lf 936845489248239752) (lf 954868680830386240) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134152566751396) (lf 8781560015069509140550) (lf 134152566751396) (lf 134152566751396)) (lf 195719848542276) (lf 116557561495636)) (node (node (lf 10537304204) (lf 1103472077786349576) (lf 10537304204) (lf 10537304204)) (lf 4362477601) (lf 1080995317645164718) (lf 8634031075386093895708)) (node (node (lf 8486322024707295297670) (lf 1103496270666399806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8634058124478159274122) (lf 3293455) (lf 7822230229749414133804)))) (node (node (node (node (lf 1138821) (lf 7822338316140471222316) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 7674737322161552801800) (lf 128104447385737) (lf 128104447385737)) (lf 5436465223) (lf 3227943)) (node (node (lf 112711552835717) (lf 981883682867068980) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 765696601867157530) (lf 35737416605737) (lf 35737416605737)) (lf 1558297154224275482) (lf 3441023)) (node (node (lf 12147990677) (lf 1080969471739166784) (lf 12147990677) (lf 12147990677)) (lf 9076653868811560468630) (lf 135805189808295) (lf 7084324429206577840156)) (node (node (lf 10625756967207516225564) (lf 134705744805900) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 5704884293) (lf 679987) (lf 7084360464600666636328))) (node (node (node (lf 2483101701) (lf 1035922479141126188) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 8781316788803793485836) (lf 15772016811) (lf 15772016811)) (lf 14966972615) (lf 3350935)) (node (node (lf 1302673) (lf 864791190724673590) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 1044928583044513828) (lf 132504104607917) (lf 132504104607917)) (lf 6376087631) (lf 864783491727163403)) (node (node (lf 10134659209) (lf 8634085149367948017748) (lf 10134659209) (lf 10134659209)) (lf 12752142506) (lf 1630363545428901930) (lf 810733701544968220)) (node (node (lf 29140078370853) (lf 1103489671180615706) (lf 29140078370853) (lf 29140078370853)) (lf 1035941177349128326) (lf 991351) (lf 8855256902879259574312))) (node (node (node (lf 1105927) (lf 7527136372163099492404) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1044957168736649228) (lf 95119232770189) (lf 95119232770189)) (lf 1728595) (lf 3473755)) (node (node (lf 2214731785) (lf 1008906378800791606) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 1071984266475061296) (lf 12148170899) (lf 12148170899)) (lf 15101313232) (lf 98965107015732)) (node (node (lf 18143888236565) (lf 1080987063388242016) (lf 18143888236565) (lf 18143888236565)) (lf 12953575583) (lf 7584211051) (lf 8265006121918684200988)) (node (node (lf 88859811084653856798556166) (lf 1103512761596231716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 99740291179273090748661770) (lf 3482023) (lf 92365688324136))) (node (node (node (lf 352267) (lf 954862083760619572) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1044949472692011028) (lf 4228243499) (lf 4228243499)) (lf 6376054855) (lf 3375473)) (node (node (lf 10134659219) (lf 954868682172563520) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8781650087062056714310) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 119855828107354)) (node (node (lf 4228128799) (lf 1103489669972656136) (lf 4228128799) (lf 4228128799)) (lf 12953567408) (lf 202317723713616) (lf 1053928081825906716)) (node (node (lf 22542605918217) (lf 1103496271069052996) (lf 22542605918217) (lf 22542605918217)) (lf 44535388872717) (lf 3227927) (lf 810742497637990444)))) (node (node (node (node (lf 1204359) (lf 8634031084182186917932) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957384) (lf 666609712812425228) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6375989323) (lf 3162411)) (node (node (lf 7527046280383705464964) (lf 8855446060660679245876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 1071947978161569824) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 122610245001371) (lf 810733704162213916)) (node (node (lf 14295670933) (lf 112158239916108) (lf 14295670933) (lf 14295670933)) (lf 4362526761) (lf 9076843046387410583718) (lf 8264916049926136627228)) (node (node (lf 2885984291) (lf 1103486372243030036) (lf 2885984291) (lf 2885984291)) (lf 117111747289283) (lf 2007251) (lf 8264952085320225423400))) (node (node (node (lf 2483200005) (lf 1080958476622889004) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 882782497342226444) (lf 26941055131685) (lf 26941055131685)) (lf 6510223439) (lf 3293511)) (node (node (lf 1433739) (lf 864791192066850870) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 1044949473765752868) (lf 132504104607889) (lf 132504104607889)) (lf 123160269373598) (lf 954857688331354156)) (node (node (lf 10067542152) (lf 116556286427220) (lf 10067542152) (lf 10067542152)) (lf 104465551409306) (lf 129207851638955) (lf 810733702887145500)) (node (node (lf 88253503491431971867082756) (lf 134701583253536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5436399685) (lf 974935) (lf 8043645199630836695080))) (node (node (node (lf 581639) (lf 8265006135112823734324) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 855765297221861396) (lf 130303739076749) (lf 130303739076749)) (lf 14698586323) (lf 3514795)) (node (node (lf 5436088337) (lf 1035927977907241014) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 1044943978355015748) (lf 1466531) (lf 1466531)) (lf 6913040483) (lf 98965107179572)) (node (node (lf 1946378261) (lf 1080987063925211232) (lf 1946378261) (lf 1946378261)) (lf 1581121) (lf 7449960527) (lf 8855301932278463594524)) (node (node (lf 100616656707747) (lf 134705745018918) (lf 100616656707747) (lf 100616656707747)) (lf 120410282221763) (lf 3260681) (lf 8634085125178692206632))) (node (node (node (lf 1400971) (lf 954862085102796852) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 7305703369191469744150) (lf 7449600047) (lf 7449600047)) (lf 712789) (lf 3482023)) (node (node (lf 10403111059) (lf 1035933474257289280) (lf 10403111059) (lf 10403111059)) (lf 4228309015) (lf 128108608643239) (lf 9329115236)) (node (node (lf 6375596059) (lf 134705744773128) (lf 6375596059) (lf 6375596059)) (lf 5033730115) (lf 132507192074417) (lf 981870488727535644)) (node (node (lf 3288670245) (lf 134705745281094) (lf 3288670245) (lf 3288670245)) (lf 114912724082829) (lf 3195163) (lf 7822239236948668891180))))) (node (node (node (node (node (lf 155659) (lf 819749698234925100) (lf 155659) (lf 155659)) (node (lf 92919941079177) (lf 1103512764549021776) (lf 92919941079177) (lf 92919941079177)) (lf 1062963875027697860) (lf 3178785)) (node (node (lf 81000834017446539126980612) (lf 1053941275965440052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 7674728322658879438870) (lf 11745452199) (lf 11745452199)) (lf 794709) (lf 3449251)) (node (node (lf 1220629) (lf 981890279936835648) (lf 1220629) (lf 1220629)) (lf 135802505322663) (lf 128108608413863) (lf 6715371533333206204444)) (node (node (lf 12819095707) (lf 1103472078054785036) (lf 12819095707) (lf 12819095707)) (lf 15235326147) (lf 1085498367919587504) (lf 1080949679992897564))) (node (node (node (lf 1597579) (lf 8265123224305089069100) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 7010429357724455305228) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14027448523) (lf 3244337)) (node (node (lf 385035) (lf 1053941276905127988) (lf 385035) (lf 385035)) (node (lf 106114751783081) (lf 936856480001851424) (lf 106114751783081) (lf 106114751783081)) (lf 120410617757850) (lf 85770967482396)) (node (node (lf 10256632915856606773254) (lf 1080980466318360660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8120606761) (lf 131957033582760) (lf 6715425576528734748700)) (node (node (lf 11476983971) (lf 134700240994326) (lf 11476983971) (lf 11476983971)) (lf 116561454579844) (lf 1859795) (lf 7084369471799921393704))) (node (node (node (lf 10000375941) (lf 8043600170231632674868) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 1044925282898968588) (lf 3020251149) (lf 3020251149)) (lf 132506252353743) (lf 3440973)) (node (node (lf 1695919) (lf 954863184614424630) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497287824) (lf 7674701315354766327856) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6510338129) (lf 918833289358835764)) (node (node (lf 10671595675) (lf 8053882966) (lf 10671595675) (lf 10671595675)) (lf 434205) (lf 16175177963) (lf 8633895967397272535068)) (node (node (lf 99517413499013) (lf 16443572256) (lf 99517413499013) (lf 99517413499013)) (lf 581641) (lf 1999084) (lf 864783495485456424))) (node (node (node (lf 1122313) (lf 864790092555223092) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 127553281196052) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 5704818709) (lf 3359083)) (node (node (lf 11879456905) (lf 954868679890862144) (lf 11879456905) (lf 11879456905)) (node (lf 434213) (lf 8781587035567761784900) (lf 434213) (lf 434213)) (lf 15504007331) (lf 105562445103168)) (node (node (lf 86321998758028) (lf 1103458883646619656) (lf 86321998758028) (lf 86321998758028)) (lf 35738356162593) (lf 1080995317913796814) (lf 8043735265026314502172)) (node (node (lf 6715398561535624495238) (lf 1103496269726875696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8634004080183119200394) (lf 3162383) (lf 1080956277599633448)))) (node (node (node (node (lf 548899) (lf 864785693166534700) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 5460866824533992112136) (lf 128104447402121) (lf 128104447402121)) (lf 1062963875027648652) (lf 3195173)) (node (node (lf 112711552868493) (lf 981883681524891700) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 1044949472826228758) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 3359103)) (node (node (lf 14295408787) (lf 105561170149440) (lf 14295408787) (lf 14295408787)) (lf 1107989974220161174) (lf 135805726941383) (lf 756690507358601244)) (node (node (lf 14966841503) (lf 1103490769752735756) (lf 14966841503) (lf 14966841503)) (lf 14161633475) (lf 974947) (lf 7084324435803647606824))) (node (node (node (lf 7158066364012550996100) (lf 8486511174787770613804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 7674512144379207122956) (lf 129204227498147) (lf 129204227498147)) (lf 13893198023) (lf 3162431)) (node (node (lf 81605370723245044590002182) (lf 864791189785149494) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390276241) (lf 127557308121120) (lf 97318390276241) (lf 97318390276241)) (lf 6510338139) (lf 85770967646236)) (node (node (lf 12282159251) (lf 8855419056655101018196) (lf 12282159251) (lf 12282159251)) (lf 12819259547) (lf 61030076604459) (lf 810733700605444124)) (node (node (lf 15235113123) (lf 1103496267982045206) (lf 15235113123) (lf 15235113123)) (lf 6912925767) (lf 2007253) (lf 8264961092519480180776))) (node (node (node (lf 13221666949) (lf 8633895980591412068404) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 7305793435686459179020) (lf 97318390292645) (lf 97318390292645)) (lf 132506252353681) (lf 3359067)) (node (node (lf 2214731789) (lf 100063611895862) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 8781541988576371720240) (lf 12282405043) (lf 12282405043)) (lf 1585320401457250336) (lf 98965106901044)) (node (node (lf 14698111123) (lf 8855446081551400173658) (lf 14698111123) (lf 14698111123)) (lf 11732417495893667069982) (lf 16175177901) (lf 7822284264148849655836)) (node (node (lf 810742502000967812) (lf 1103490771363348516) (lf 810742502000967812) (lf 810742502000967812)) (lf 663561) (lf 210014640521278) (lf 954855486690852904))) (node (node (node (lf 756683911430455428) (lf 954862082821095476) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228259887) (lf 7674737328758622568468) (lf 4228259887) (lf 4228259887)) (lf 134154714497172) (lf 3506539)) (node (node (lf 1204243) (lf 8486457142587358347328) (lf 1204243) (lf 1204243)) (node (lf 134152566751380) (lf 8191291226307494019142) (lf 134152566751380) (lf 134152566751380)) (lf 195719848542244) (lf 1053958870097805396)) (node (node (lf 1302559) (lf 1103473177297993736) (lf 1302559) (lf 1302559)) (lf 12953567408) (lf 1076488969238724782) (lf 8855392004271011168284)) (node (node (lf 1384489) (lf 134705745215550) (lf 1384489) (lf 1384489)) (lf 1679437) (lf 3326223) (lf 810742496698466348)))) (node (node (node (node (lf 1204357) (lf 918828890037256236) (lf 1204357) (lf 1204357)) (node (lf 128104984289417) (lf 1071984263790706696) (lf 128104984289417) (lf 128104984289417)) (lf 6376005711) (lf 3260711)) (node (node (lf 112711552966797) (lf 1008905279289163828) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 7674737332057157451802) (lf 62125695672361) (lf 62125695672361)) (lf 1558297154224209946) (lf 3473791)) (node (node (lf 14295474325) (lf 954875279242330188) (lf 14295474325) (lf 14295474325)) (lf 4362526773) (lf 9076870068535266394310) (lf 7527046286976412385308)) (node (node (lf 10625756967207516225552) (lf 1103512759985618956) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 6778626117) (lf 1666396739890462770) (lf 7822230227550390878248))) (node (node (node (lf 4630585349) (lf 94566053871660) (lf 4630585349) (lf 4630585349)) (node (lf 15771984035) (lf 1044917586317459468) (lf 15771984035) (lf 15771984035)) (lf 16040714439) (lf 3211591)) (node (node (lf 1433745) (lf 8486367065097252634678) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 1044931881579446308) (lf 132503030833297) (lf 132503030833297)) (lf 6376087583) (lf 864783496760524840)) (node (node (lf 10067542152) (lf 8855446078252865290324) (lf 10067542152) (lf 10067542152)) (lf 12752142490) (lf 1630361895557480490) (lf 8486313007608072929308)) (node (node (lf 55528357437477) (lf 1103490770692259866) (lf 55528357437477) (lf 55528357437477)) (lf 126457193447558) (lf 8121147495) (lf 819747499211669544))) (node (node (node (lf 73735) (lf 7822284277342989189172) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 6272586620770541846548) (lf 130303739125901) (lf 130303739125901)) (lf 5839167571) (lf 3490139)) (node (node (lf 3288473609) (lf 8634085132875273601078) (lf 3288473609) (lf 3288473609)) (node (lf 1499315) (lf 7674737351848366751806) (lf 1499315) (lf 1499315)) (lf 15101313232) (lf 98965375451188)) (node (node (lf 18143888236557) (lf 123153356193888) (lf 18143888236557) (lf 18143888236557)) (lf 106115691372719) (lf 7584211047) (lf 864776897073512476)) (node (node (lf 88859811120682653817520134) (lf 1103489671985922086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 99740291233317385788735498) (lf 3178761) (lf 92367030501416))) (node (node (node (lf 614411) (lf 8486457135990288580660) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1044957169273520148) (lf 7449468971) (lf 7449468971)) (lf 5839052823) (lf 3408241)) (node (node (lf 10403094675) (lf 981890277923536960) (lf 10403094675) (lf 10403094675)) (node (lf 4228309043) (lf 1044957173300052048) (lf 4228309043) (lf 4228309043)) (lf 61029808136231) (lf 1053965467167572064)) (node (node (lf 6375612447) (lf 1103490769484300296) (lf 6375612447) (lf 6375612447)) (lf 1581232) (lf 202317723713584) (lf 85769960734748)) (node (node (lf 3288670247) (lf 134705745264708) (lf 3288670247) (lf 3288670247)) (lf 1495239061920104516) (lf 3277079) (lf 8633886968994110799916)))) (node (node (node (node (lf 1335431) (lf 954857687056285740) (lf 1335431) (lf 1335431)) (node (lf 1044931881915941000) (lf 6051198665889813790732) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 7449731147) (lf 3195179)) (node (node (lf 7527046286980976582794) (lf 1008905280631341108) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491159056) (lf 855780690384781344) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 120410684874907) (lf 819740903148535836)) (node (node (lf 99516339626117) (lf 1035940072535146572) (lf 99516339626117) (lf 99516339626117)) (lf 8120705079) (lf 9076870068535266164902) (lf 774704904525938716)) (node (node (lf 2886000675) (lf 1103489670777962516) (lf 2886000675) (lf 2886000675)) (lf 117111747289221) (lf 2007219) (lf 810740298614734888))) (node (node (node (lf 9463472261) (lf 7084369478396991160372) (lf 9463472261) (lf 9463472261)) (node (lf 3288703019) (lf 891789696731185164) (lf 3288703019) (lf 3288703019)) (lf 6510223437) (lf 3342663)) (node (node (lf 1695883) (lf 918834387595395126) (lf 1695883) (lf 1695883)) (node (lf 7084346957107568115856) (lf 1071984265803972646) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1008928926708908190) (lf 94567328940076)) (node (node (lf 1228936) (lf 1053958869091172436) (lf 1228936) (lf 1228936)) (lf 532533) (lf 1071986469458690250) (lf 7084369465202851627036)) (node (node (lf 95119098552483) (lf 134703328296992) (lf 95119098552483) (lf 95119098552483)) (lf 581701) (lf 974903) (lf 8265006128515753967656))) (node (node (node (lf 1122439) (lf 864790091213045812) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 882786895388737556) (lf 792728653582860428) (lf 792728653582860428)) (lf 14295916739) (lf 3375461)) (node (node (lf 5436219409) (lf 1053942376416755766) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 8781541999571487998020) (lf 1466515) (lf 1466515)) (lf 7181475939) (lf 98965375615028)) (node (node (lf 1946378253) (lf 131949449314404) (lf 1946378253) (lf 1946378253)) (lf 532543) (lf 110620845065368920025317422) (lf 864776898415689756)) (node (node (lf 127004935774371) (lf 1103489672254357546) (lf 127004935774371) (lf 127004935774371)) (lf 129206375243971) (lf 3293449) (lf 1008898683561574440))) (node (node (node (lf 1663115) (lf 981883680853770292) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 7674638250666331865110) (lf 11879702699) (lf 11879702699)) (lf 8120885333) (lf 3391859)) (node (node (lf 12013723795) (lf 1053947873035206720) (lf 12013723795) (lf 12013723795)) (lf 3691307031) (lf 135805726957799) (lf 128651921129578)) (node (node (lf 4228112407) (lf 1103512759717183496) (lf 4228112407) (lf 4228112407)) (lf 5033746499) (lf 132507191877809) (lf 1008892085149630492)) (node (node (lf 26940786647049) (lf 1103496271471706186) (lf 26940786647049) (lf 26940786647049)) (lf 112713566560397) (lf 3244315) (lf 8043600165833586163756))))) (node (node (node (node (node (lf 286731) (lf 7822284272944942678060) (lf 286731) (lf 286731)) (node (lf 128104447402149) (lf 134705745477726) (lf 128104447402149) (lf 128104447402149)) (lf 936861435992506508) (lf 3211553)) (node (node (lf 112709673787525) (lf 1080962874132316212) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226795) (lf 1044942875756363798) (lf 12819226795) (lf 12819226795)) (lf 8120967253) (lf 3187075)) (node (node (lf 46732801187861) (lf 1008911876358930496) (lf 46732801187861) (lf 46732801187861)) (lf 135802505322647) (lf 131407143526599) (lf 7084306414808068325404)) (node (node (lf 14966579355) (lf 1103473177566429196) (lf 14966579355) (lf 14966579355)) (lf 13624729795) (lf 1085498367919390896) (lf 85769960849436))) (node (node (node (lf 1335443) (lf 981879283478380588) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 7231790286609372577804) (lf 11745468587) (lf 11745468587)) (lf 14027448519) (lf 3260721)) (node (node (lf 385031) (lf 1080962874669400116) (lf 385031) (lf 385031)) (node (lf 132503030849705) (lf 999906875724562464) (lf 132503030849705) (lf 132503030849705)) (lf 999919527894007962) (lf 85771235917852)) (node (node (lf 10256777031044682629126) (lf 116556286312532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8120705065) (lf 15638249640) (lf 7084360458003596869660)) (node (node (lf 12013854883) (lf 1103486372377247766) (lf 12013854883) (lf 12013854883)) (lf 116561924366468) (lf 1859763) (lf 7822239234749645635624))) (node (node (node (lf 11074117765) (lf 8264961099116549947444) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 1044928581433901068) (lf 3288703013) (lf 3288703013)) (lf 132506252353741) (lf 3490125)) (node (node (lf 7600842271574581133446) (lf 1008906378532274230) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8855301943827363070096) (lf 7305793455477668479024) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6510338081) (lf 954862082686615559)) (node (node (lf 10537361555) (lf 128650914381910) (lf 10537361555) (lf 10537361555)) (lf 368669) (lf 15906726093) (lf 8855256896282189807644)) (node (node (lf 810742502202319010) (lf 1103473179177041956) (lf 810742502202319010) (lf 810742502202319010)) (lf 663621) (lf 7449862207) (lf 8855355982071061905448))) (node (node (node (lf 9740061023700435124228) (lf 7822338320538517733428) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 1044925283435839508) (lf 1433647) (lf 1433647)) (lf 1531270608053633044) (lf 3391851)) (node (node (lf 14026940553) (lf 8043735284817523802176) (lf 14026940553) (lf 14026940553)) (node (lf 3557072917) (lf 1044957172494745668) (lf 3557072917) (lf 3557072917)) (lf 15772442819) (lf 1008911876090232839)) (node (node (lf 10537353364) (lf 1103463281693196296) (lf 10537353364) (lf 10537353364)) (lf 532529) (lf 1080995317913796782) (lf 8265096193911231774748)) (node (node (lf 8486285992611741450374) (lf 134705745100848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8634058124478226456714) (lf 3244303) (lf 7084360466799689891884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633941012189639344172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 7305793433487435923464) (lf 97318121808009) (lf 97318121808009)) (lf 1695823) (lf 3162407)) (node (node (lf 95118293049477) (lf 8634058110177997701172) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 8781587010278994346006) (lf 16040583343) (lf 16040583343)) (lf 52232909840411) (lf 3383707)) (node (node (lf 117110136283283) (lf 1035933475465379904) (lf 117110136283283) (lf 117110136283283)) (lf 1107986125593821334) (lf 135805726941351) (lf 6641602571436743295004)) (node (node (lf 53330676293661) (lf 1103496267310956556) (lf 53330676293661) (lf 53330676293661)) (lf 15235375299) (lf 974931) (lf 774711502937882664))) (node (node (node (lf 1089541) (lf 8634085127377715462188) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 8191020978444014092300) (lf 15772000427) (lf 15772000427)) (lf 14966972619) (lf 3244351)) (node (node (lf 1187979) (lf 8043645207327418089526) (lf 1187979) (lf 1187979)) (node (lf 132503030833321) (lf 127558247759904) (lf 132503030833321) (lf 132503030833321)) (lf 6510338135) (lf 774711504212951080)) (node (node (lf 12282224791) (lf 981901275053113428) (lf 12282224791) (lf 12282224791)) (lf 12819194011) (lf 1630363545429098570) (lf 8043591149838238384156)) (node (node (lf 8338730055520019054755) (lf 134705744887830) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 98531217821735768159698950) (lf 2007221) (lf 819747497869492264))) (node (node (node (lf 13221798021) (lf 8855256909476329340980) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 7674737324360576057356) (lf 97318390292621) (lf 97318390292621)) (lf 1080978823360118928) (lf 3391835)) (node (node (lf 3288473613) (lf 981884781036519478) (lf 3288473613) (lf 3288473613)) (node (lf 1482931) (lf 7674755358550294872112) (lf 1482931) (lf 1482931)) (lf 15101313232) (lf 98965375336500)) (node (node (lf 8043492070650799079562) (lf 119854821310554) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12953575607) (lf 15906480301) (lf 864776896133988380)) (node (node (lf 810742502202318980) (lf 1103496268921569316) (lf 810742502202318980) (lf 810742502202318980)) (lf 1663051) (lf 3227907) (lf 954855488033030184))) (node (node (node (lf 106507) (lf 8043735278220454035508) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 8781541973183208931348) (lf 7449485359) (lf 7449485359)) (lf 1098995421161226388) (lf 3285391)) (node (node (lf 1543675923) (lf 8634031095177303195712) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 1044949476047454278) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1603336999258325028) (lf 1053958868151468043)) (node (node (lf 2214846491) (lf 1103475376321282056) (lf 2214846491) (lf 2214846491)) (lf 12953567408) (lf 1974385) (lf 954848890963263516)) (node (node (lf 26940786663461) (lf 1103490773510832196) (lf 26940786663461) (lf 26940786663461)) (lf 44535388921869) (lf 3162391) (lf 8043591158634331406380)))) (node (node (node (node (lf 1335429) (lf 954857684774584364) (lf 1335429) (lf 1335429)) (node (lf 1044931881915957412) (lf 5534689831825006821388) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 7449747535) (lf 3309863)) (node (node (lf 6346382602072256233604) (lf 8486511179185817124916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 8781541976481743814682) (lf 62126769446957) (lf 62126769446957)) (lf 1558295504352788506) (lf 3506559)) (node (node (lf 12147925125) (lf 112158239801420) (lf 12147925125) (lf 12147925125)) (lf 3691421737) (lf 9076870068535266394278) (lf 7822194192156302082076)) (node (node (lf 10625756967207516209168) (lf 134700106776596) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 6778691653) (lf 2023669) (lf 810740297675210792))) (node (node (node (lf 1409392645) (lf 1035922480349102124) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 6272586616372495335436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 16040845519) (lf 3227975)) (node (node (lf 1695889) (lf 8633941017687197483062) (lf 1695889) (lf 1695889)) (node (lf 106114751733905) (lf 8191237164420267802660) (lf 106114751733905) (lf 106114751733905)) (lf 123710025195727) (lf 810742499986800684)) (node (node (lf 10067542152) (lf 1008922872817385556) (lf 10067542152) (lf 10067542152)) (lf 12752076954) (lf 131407411962027) (lf 8633886960198017777692)) (node (node (lf 55528894308389) (lf 134705744920602) (lf 55528894308389) (lf 55528894308389)) (lf 126457663250566) (lf 8121147479) (lf 7822284270745919422504))) (node (node (node (lf 188423) (lf 864790090273521716) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 765693303332274196) (lf 97318390243469) (lf 97318390243469)) (lf 6107603027) (lf 3318163)) (node (node (lf 5435957257) (lf 1008906380142968886) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 1044957172092092478) (lf 12282388643) (lf 12282388643)) (lf 1843408) (lf 1053941277911760948)) (node (node (lf 2214830107) (lf 8855473106447699329120) (lf 2214830107) (lf 2214830107)) (lf 12819292319) (lf 7449960551) (lf 8486367050803601473564)) (node (node (lf 88859811120685952419553286) (lf 1103490771497566246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 120410416455883) (lf 3211529) (lf 8486484150990983086120))) (node (node (node (lf 1155211) (lf 8634031088580233429044) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 1071984264596013076) (lf 4228243495) (lf 4228243495)) (lf 52232641372183) (lf 3441009)) (node (node (lf 12013707411) (lf 1008911876090413120) (lf 12013707411) (lf 12013707411)) (lf 3691405335) (lf 131407277777123) (lf 1053965465221333003)) (node (node (lf 2080595991) (lf 1103492968507588616) (lf 2080595991) (lf 2080595991)) (lf 1597507) (lf 202317723467824) (lf 8265123215508996046876)) (node (node (lf 26940786663433) (lf 1103512763743715396) (lf 26940786663433) (lf 26940786663433)) (lf 1495237412451287052) (lf 3293463) (lf 810742498980167724)))) (node (node (node (node (lf 1597575) (lf 1008900880974135340) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 6124985642184786214924) (lf 1400875) (lf 1400875)) (lf 6375989319) (lf 3309867)) (node (node (lf 7527046286980775231620) (lf 1080962874132430900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524526761) (lf 127555160375328) (lf 97318524526761) (lf 97318524526761)) (lf 122060489244874) (lf 954848891969896476)) (node (node (lf 117110136348821) (lf 1080976068808933452) (lf 117110136348821) (lf 117110136348821)) (lf 8120623145) (lf 9076870067985174806694) (lf 8486276978811053899804)) (node (node (lf 11208532131) (lf 1103490770289606676) (lf 11208532131) (lf 11208532131)) (lf 116561924366530) (lf 2023651) (lf 8633886966795087544360))) (node (node (node (lf 10000343173) (lf 7527091336166825705524) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 127552744325132) (lf 26941055131661) (lf 26941055131661)) (lf 7583965261) (lf 3195211)) (node (node (lf 1695879) (lf 954863182332723254) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320616) (lf 7305703380186586021930) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123160269275294) (lf 94567329103916)) (node (node (lf 1212552) (lf 1080980466855444564) (lf 1212552) (lf 1212552)) (lf 532525) (lf 1071986469458690218) (lf 7527091322972686172188)) (node (node (lf 99517413499043) (lf 134703462531104) (lf 99517413499043) (lf 99517413499043)) (lf 4765294601) (lf 7986667575) (lf 864783494143279144))) (node (node (node (lf 1237127) (lf 8486367063997741006900) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 891794094777696276) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14295916691) (lf 3391845)) (node (node (lf 9731940489) (lf 1080963974181027894) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1044946177378304068) (lf 1482805) (lf 1482805)) (lf 7181492323) (lf 954863185621057590)) (node (node (lf 18143888187405) (lf 1053968764695822438) (lf 18143888187405) (lf 18143888187405)) (lf 4362592305) (lf 132507192090855) (lf 7822338307344378200092)) (node (node (lf 100617059377319) (lf 1103490771766001706) (lf 100617059377319) (lf 100617059377319)) (lf 129207314784459) (lf 3178765) (lf 92367030616104))) (node (node (node (lf 1155085) (lf 1008905279020646452) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 1044931880639922198) (lf 11879702695) (lf 11879702695)) (lf 794711) (lf 3424627)) (node (node (lf 14161207443) (lf 1080969471202082880) (lf 14161207443) (lf 14161207443)) (lf 34638307581975) (lf 131407277777095) (lf 128650914381835)) (node (node (lf 6375596055) (lf 1103463281961631756) (lf 6375596055) (lf 6375596055)) (lf 13356277955) (lf 132507057660081) (lf 8634085118581622439964)) (node (node (lf 2751766537) (lf 134705745313866) (lf 2751766537) (lf 2751766537)) (lf 130306155323589) (lf 3277083) (lf 8264961094718503436332))))))
set_option maxRecDepth 524288 in
private def p19652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fc2e24bc786b20b5419c4bc586a6031a5e1c281031a2e6a5e0c18d16312efe2b58569177b13842a14bbb8a9617125dcc0f302612ede21383b6976b17843034b9d87060e925aac43716a92c661478b1883af0bf45a985f503ad2e5e2a28542970b10cc1d84b8385fa2d4a5b9c37f07612da601583a296cb11dc0954b55851e15aa5a6c28f06b12d2e06f806c9693038c200809a95ef0dfc1d24383870a0e0c2d5425b84b61712188c06716962d4a184c3090b460c42321c0190c851a3e0378b68839f01640e7468980b22d5227cc06309f10ba602682e88d0f05c45a441bf822e06fa30bc26d0c2d1a1603a8b828d07016c5b9468188362d9233fc8f715ed04960b881248bd301742f4467b80c62e5a338c063173919be0b88b4c8cd701bc5c2406780aa019a0e8c05903a102160378084844701cc111414380e2050a040c06f01010f4e03a83d2875f016c1d741d580b207520ecc05903b1074e02c81d283af01640eb412b80ae04aa093c057024d04a602b8128810701bc041422580e608921eac07507a91986342867e8cb71a14330400f8d06003a315c6830c55179634385e48cab196c32a464b8cb6192a323c65b0c8d199633d866a8caf1a3c332460d8cae19c2305c66f0c15173e344860c8b2b1a042ca400f8b9e003a0bcc17904e60d325a2c05916892d4e078805716a52dee0308b7a964f01ec5934b0f80c62c3a1f1c07d07c5027e03b809e813701dc04d42ef8b5e0bba0f2c06103c90f9603e83e487d301f41f441eb80c207aa0f3c06103cd07a603081e8846f01ec11b446d8b5a11b2098c05f0261026603b8098812f01dc04b409d80ee0272238c5ad08e111ae2d6846a88df16b423742ed8b5e0bb2178c5af05e1053e03c814e876b018c1da43b780c60eda58ec5af16392c6e1c38b1a9767039c58a4b0180c22c025d8c4e700592ebe2a385c4895705e402c82ff0955190e01581cc8767006c01483b28773018c1dc462f8be618ba318c6570c61177617e85dc8c6718cc321412581de04925d6c079030e2e6a5d5c029002a0e92194c0ef06512ea6072806d80ba01b258bc041162d2e9e0cf81c8974b02cc05b84c097471604072820904fe0dc41624ba1851215b25cfc4bd098606522f4c52100d902b62f480ac973b03a421380c6973703a45ccc429018d2da65b48084972f08540364b9580e62dba31ac5fb0c692df65be819497070df45c14b5596aa02b25a2c27116892e4e0748b8e972318d431fc6890c7d2e3e03d827d018d0f9e03e83e6971b0ad40634b57815a2d5c09343eb80fa0faa5c5c06104fe031a5c4c42909812e1e17f8b6e970b00c404245ed8bda02b25c1c52d07a91a2e11d829a8bcb179405641cf839e074a33ec68b0cfa16525b1c05503e600cc0334b4d81a607dc13585dc8c2f0d9414e45dd80aa177432b861703a2002c0018b4c8bbb01542ee85f716c52d565aa81d697031604160461f8cae187a31ec6330c792da65b480ac96ff17642f144ab81e20492249c4590956124a110c07304412df62f9860896f709fc0f24b7989261a44327c68b0c9d17ae2f580ac8c931a2c3244b778b7612bc2e64b758856031a30dc6870c352dce0ce84f503b1184e341861296e318242ecc6830bb12dbe02b80ad16ae04aa5b6c3810819178634485e096d72c0c32e461d8d1218725aacb550c252d9e02c8b6696d3179434385de8bcf179c05646378d0618da5b3c19d03a52d961be8477075d18a602b862896c7019c0008124962b010458a4b6181e218a25afc07d16bb10940634b5b96ae02b2314c629015917ce34185f296b303641b58b4296af17cc5aac6830bcd18a62f4850302490ca602b82e70652049431485ef8d0e17ba5a4c0570066034c33cc067015a19e42ea45ff8cde17fa307cb490c1d2d4e0bb812496a30dac14d4b4f8d0e183a2fdc6890bf517d62fa866f0c292d360928067169717bc5a4c6870ba906ee02b812480770b9c01d81ba8ba3174430b4b478d22199e3458666839f185c05685d10bd5071e0e38017039d2d160ce81d096870a6c5a0c0ad0c4219e634385e48ba7174c33c4b3f80862c4a0d4c4330981069e0d381a90b552cf62d685c496770ae41ba4b398b66173259bc113166b16bc16682ec966716f42e64b31822a059a597c3190fe52cb62d682cf02360bb233fc67f0b291936347864c9657165432886850cfd0aee19a833705b608da154c2bb0552031a594c08b02d12c9e1428236964b151c1ef84048d1b17242b9868d0d1e19ca591c01500520e82590c335067201ec0d08287046d2c7e03e842d070e0faa175c5af05d518b6343862c8763018c1d846398c72140e33785f489f30ecc27c85030b552c7616782ea9637018c21683b0963310dc06342e980520e0c1c2812105d216aa266c4ad09992c5e02e80e5041e01b258ac05d042601b20dfc10b037e00b2588c2830ad512ee03e8381162112e625d80c309712c4e02e80e700d92c461fc842507c52c3e21383b0961b166c2e2465f8d16197a585c59b1613153c2e24b078b5216840c1818506192c161e8849696071a3c346445f88ba117c0164b01834a0a140f54aff8956116424848f78906122c47b48c78906122c4634afb95f60c741938afd8f5a12043d44afb95f60c7c456848111612bee3dc84810f792be618e83270f652bde480847f1215) (ReplayFast.packedGroup 6 0xd143514a7194e233da4e1c4c50996270a67bc07d029a08ac016869f8d3e0d143644a71829a04845384ae186461e224f5c91113cb0c6445b49ad935a27644e089eb13ca32dc4bc4aa7851215a2538ca71098a132c553846514c529c65388ae1098e2a9267ac48708f22222538c46514e2131c53043d3883a0f4a5ecc0cd17b133160c581309943170c65045dd83f2177261dc0dd18752d4606c8b5097d305fc5f44b1980ee2c6264bc5491989163e2a9858e98ab05ec64b4bdd81d231525c0c0e9170109ce0be8bdc844309cc110461781b2185a342c4190d091a0e13a86828d03016c34044bd830e12f265fc187197d32e601b8cb8969b0d2c5994b4b831a2d32092c057024919ee072867a8cd7032c335409f807a2d2a04ec54d0a8a152c675809f016e027404d8cef00320fa204fc54d0a8a152c67583e707ca33bc00c809e99d733ac04d8cf3802e006411b80c507c933c60a484a299df0524676c4a10b520ce2675c0b5016e08dc01583e499d30a441b94ce785aa0c2a672c29106e9338e26e86690cb60b942764ce18aa615d266fc027002a072a66ec5a9061d336e5dc813e99b306640f881d0992706746494cd7873213ba66ac345068e1fda590c339049a2c8258cc05d01be2c62669c19904ee0742668c7150e3a0e6438b4ccf88b61282666c37f161d332e27f8bd6964f06945934cc984ee0be43444cc781a6019a25ec42f093612f2385c54709ce0f7429e45678ace1c2c38781b70e391c2e0d981b50e65159e380870b03721c0a15ec2bd0a9a0b122b2c565018a159a662c22f04bd330e0248096998300641d8464189ea190264ec199193932fe24d814e8c7318e41d74cbd82fe049e23b81269977018c4fd4be380c6004400e8be3139932e60af80cd010532de17f866e800303540fb826b0bca2d5c2ea800100cd32d64fc83c913dd32ce0ce81ce96cf09c45b34cb18a9a171264ec1ef193932be0b881948b3f007c00885ad074914760a48c9a8a3314742cf8518995b00241d74cab8b661722654c3df0a79329e2a780950819329605f801f1949317e0bb8c5e994b152c2a283e4994707642fa812a99432f8c1314c9f802e07925f2c17317c9327613581ce99370b5419a4c998332190613c81d28c1b006400f80250056117c237455d850a06941288b270a8a0b020d3c1a703c90f4e1e9855d0c1a190264bc48f028532560bb80f1025502c605880af070201340164c9384e20762648c0ff0261323e22484d2991b0c8c4434c8b8cca194a644c05f00ba04da643c45d074532161cb8c8389ba13aa640c39509d5163e2568c810b22163c2978b470b9132062568c3318f131fe1ef840a98fb191c3314c7b8aa6137460d852e98f312b42484c778a9e02541304bbd80fa01ec5de46778cb619da018c0310d1d31d6155837482cb01dc03c816494af10fc2b94a399606172a51bc07d00ee00940098547146d05562a58154946f0e94205415982a61a6a0aac07d00ee111c204415380f628dc0a9815502b2295a0a9ca3700ee01ec510815314712a4e03e8079152531ce1e885349527116c2524a558062019a27bc4f70b5528de03b807b00f228dc549815f14a931c65df854098df13742764c6d962e0dd2635c07700f205a2634c6610d25319e14281a503cd319613f819f0406079a0d6c049013506ae0d581ad0b55318e0cf820703cd2e4620c837d075e2e441ea4c61883a0df427a83ae98bf03c45ab4c5d80ea106c2f24aa7898a132c5534c5b81c2093c04d4c598b72172a62bc435076d31562c08427089d13be26e84ee98a7313c06380790671314629683d2989f01ec14380c6989b151c29f4c4b81de03c450c4b5780ae2d5a624c04f0059311e27185c10b553116158854f188702341304c41818a02dc61fc1e7187b005c0364c3b8ae20a7261cc18301f604c2610c42d18412d6e0b88b5b025130de1a48c35843e0cca619c6550d2e194c33285530a5e16342e442c7865a2f1a15fc2c7016a0afa2adc34f05aa0cca259c4b30ab61722618c03f00d930be2aa868c89b7136c2764c2d8d22136c32f84ec9857044c1764c2982360bb2613c5530b95309622d846a984715142e24c21870e0ee260fc4d709a20dd460ecbc306e1306e2758c198cb619a21d3c04d07450e7e1cf8019074d305e071809a87430ff41c083a0982b116c2364c13859e0ce2608c45b08dd303e04a816a981b0b3c1764c0b85721612604c6650a69301e16682ee980b16bc2e24c03845e0ce2299c5530a6530061ef849e97ff05242504bfd895a12525fdc45b093d2e361518b8c97f3047c1774bf7822a11b25fac2b306e92fce117853e97e308bc1994bef8566161a5f6c4dd0a6918ee2a485c4892f115c24b463780b218ec31b85d10bce001c0e94beb87ce2db41f54a4984de09ec5244be980ae11dc34086390255020601b8057019a02040928be78bde177a040c15f01012f96136836506992f8e2d781ca97c3138429e40cf819e0fc401c868e97bf153c2054b8184222e025eec2fb03752f660408bb503212ec6072804317b10216068803907e60212286c4e91761141e283850d0b550e2e14082c287130e2c1c485aa97b71984328849097b308540364bd7886a0ee25eac2cd05d52f4e20a85e497a3017c0c480c6979f151c2a14bcd85fa06ea5e5c01300d92f2617c8b448aff)) (q (ReplayFast.packedGroup 6 0xd0429985530b66137433486650cce196c34a867509da32ac25985cb0ae615d425a877e8eef1df43bb477f81ba07ec1368b428efb1df43bf85330aa616cc33686650caa1a5424b8a5b0b951dfe23e887c8efb224c22b85330cda195424884b111111dde448889f08ae137429a866d0caa124425888868ecf229435088768ecb1d9c3bf8765090a0d143c1877d0f021ddc170c5330b66137422b866905c219823bfc76b0efe0d1424387888ecf21343b38ba1113a306623e887e97432e84243858f11252e86448889f161b2c342674a5b8692050419a46a38eb2296c35149a1867a23ba3acc75913412cae33082c906692b863338aa18cea15ca531c5b90aaa17223b3c86f10f2163c4384765868a1d943b3476b868a1daa3bfc3450efd1ce607482c48d471a8c35287390b1e29861a0885894bf0d5c1864a5b94b6268a52ec3450eb70cf43ad49eb86a60dc239cc72f0b1e1ce23b2c7650b1e1db24abc5530aae255a075c313088603aa495c3210fbd218e24388a0899f115c63c44438862110c2678587055e0dcc60c886292130c7c423486393460cc667a86a2831f137448484ea826f013c1d240eb862604dc075815787d60e04127807d055e0ad401480190242089c206857f0b3a01b419a8bd1026903ae1898137031e094c1f580190456072c00f8373044e01f407580c702ae0cf443183570661218e64d8331868a218a0abcba1109a0f3c10f837307d62e8401480190242055c03e822707d6007c063892b06ae0cc2495cc9b0661213643b86cd9132121c45240eb889603ac109858a831f0f3c1898b1f06e60fac00f838100520064090813704ca0fec03e8227011a031c26985e906ae19640c7833d12560b2c1a2873c831f27ac3ed8cfb031e1b343c44659843e19644d045e9843e0cd464d82c9109a17a419e892b8ea6268c1a287510eba1d5422b85b309ba2cac63c45e993d617a436889328bd317a4461892b15421daa426c84d0cb30cc40abc8590e4e216c32c84ad02ae056c531484d911e1cdc4308899154221320c7c107031e297c52e83bb14c1260619083230fc517a64c08ae0826f0c4c1f58029003204840a780b3030617a4157806d026d306619e834519ed302619188ee97d7137429a867f8cd2196c64245e986260dcc2f484cd899a0cf45d0867e899b2e840a08373043e0f3c2668beb0cb12a86256818f06962a825f5c3410e621214395465996b62152266cba107d60e041e78877111e1cdc4308899092e193c32c84cc9743111c5f544cd831e103421c84cc8bd30c4c1f58029029e060c059832f00320dcc1fd85e914e126b61a2833d0ea61d443aa8b0d17f917a626985870b1617145d085e90a0226b44e1875296b7216442e8497161b1374604865294e3161c2c584d30b8a2e842f48501135a270c3514373844e01f415989e507d6007c1c0837314e22c2e2e2840d0b3a112c5e2833494e30acc4f2807d011a031c2e283530b3a0cd21b9c32f06e5279622188fd8862161a189c8fd0625269e66d813c933b0ac41324909983214d247ec1491616128246ac6db12750c4e18988d3961a1282431c75d06321cf236dc32311d51b5e19189e48da70c8c47c46d18fb61ab635686a88d9b0c743a246ad88f21aae19188fc8d5311e44a346a58e720d0443146a188fa221234fc69516ed1a7633286950b950cc61a0899c862700c417ac32f0b8a165c19882f507ae087c03e83cf191e1b4402f806106261b0434f83450d521a9435586ad0d421a7426e85330b66115416586610cd11b0622384d285ef155462c42f587ae087c03e83cf06620cbc2e282f5191e1b4217ac59700be018436986d70db61b2418984dd0b661b04366853508aa19a433082f705ea269a3a9c345067a1d4a3edc95906462422351c7310682216a068c31911a5014e4ac831911a900c602985c5006221c41a28766806308ac197814d00a629c41eb83db00fa0fb411c80310d461b4401680c901d2039c225802f01a100c62cc859704560cbc0a6805314e20f5c1ed807d079e0fb411c840d07221a8c368802d0162013c0218265056a0ab41588aa70a5233f43ed803118ce0ec428a499980ae2d6a018c031020e1df463d8780806325fc4cc805900611f6e3ed8321121133f644a889918f6226a67dc323127933e660c84ec99ef1d7419287068f830c943e04a5b868a0cf43ad8755072e31ea3acc345067a1d62277c39709dd296642e83410e65268e4d18345067a1d324d1c72b068221524d0c737068221823a1c3190e85267639d899b863a1c924c0c107031e29641b08a5a8de30c6446146df81ea04820c0c3190e89018e431884f063a229a029ca7107ae0f6c03e83ed04720534198832f0456171402986d1005a0324017806301d2039c22580d184ca2a9c0e18529138a27b4503899313ce25ec505817504da0154211868e80c710340278265056a0ab429489c5140e132450140538b2e0fb4008805f00c2048418986df07f21bc4068806300c2017402989810302041c35683190d3906064d1899b133a26644cf8967030200e413b841f01961a3a4c0c06100be26244bf8981130e041c17f869c8de333d436446df8b3e1032068c6f106321b7a018c9a31342266c4cc8967082a03440c08277006129c61eb83db07fa0fec049808d14e201f435186d1844e052c06346a38da2) (q (ReplayFast.packedGroup 6 0x235a266c3130662060402385e9099a1d7423e874e899b0cf4266873a8bd30c4c1988181008e0d041a285e910c90f9619287bc811b0c8c17040478566196412f826107ca011c0158099016a038c5f7858b011a15b236fc6df0e8e1cea36fc341068a219236bccd70d9331f41fb46a3863e1e4a350c3230f81196621288fc85c7118c0a684a083030c4c0c086a305c6196415986c9127a1a8437846c9843e0cc41e784dd17da0d14334875f0d8f196c64041818d460b8c32c82b3043e0c4c19883cf0d8e1b243c486a103011b261a286588d8f2fb41a286690cda196c32386c70ec21a8418c873e8d470b8c32c82b306620d143c387430d430d3c1b746598626196435083cf043e21dc5f686690cb6137464088668d431a8c35046c78732335c1fb81b100fe0992351c21f079e2faa32cc87309122282171c3311346196410f831306620f3c3ac833d068a1d543a7874b0b7613745f684550cd2198432d82e319ad196619889a30d8e13341a085e988fa215a266c47d0e59110e3948733031f0e640c743fb85aa311a1edc387085a0f92198c14911a50c4e00f8cef00210bd618a88c485c30c843ee425b862a23420d1c7a3063621420abc14f178d0046360801081d70d044cd4011803e004405f89a306621d4c198833d068a121c3ae40bf8566097c13089e504b60fac2ce8029067200c61998185029d004600f8ced0062004436f8c88806301f400f83d719da052c0a683db171a00c405f825f04c2068c1fd8333051e161a05fcb8d005a024c130408d8a42072a018cb8d1886031a00fc031062602fc00f40318626007c075821f079e089c364873500621bcc3ad887d11161ba2018c6f50ddd007e075821f00fa0f3c1138031011a007c0ab842507f6111c22480c70ee60bd4170875885eb01bc2e28353132222bc4c4415789a600c2046c2f511a500c6075807100de02341fd803113061712018c031011a1d9421283eb0052053c1fd8373099902363c080310886055c1f5808d16d9055e35189030062007c11380eb00e2087c03e83cf0886055c1f580c70052006409085e906ae19644d686d70dfd17a61f58029003204841e785e88d47240c01883cf0f0a1bdc351478180621d9610f83cf0ec9133606184cc8def00c43c08903065e007c11380eb00e2087c03e83cf08860fac0638381030610341278a71135a1bdc37784870dfd1e160598784920700c41e7821f06e61d92018c03111a522be2e38994913f0c6419287b28f630c943d8489189621242422c98112211e160a780b700520faa3c0c0150032053c06183ea8eff093c1b646fd8cb6320a376c3270f291aa6243885a81d703ac18986db017d172e1918319115514ce18c88ae817f1aa405f8227012a007c10f83cf0efe172c10f86ed0dfa163c299878512611bf610f8939126a2fb4336865515fe2492376c92d108a24a22e5c095003e1dfc1e785cb0f022fb4299848712a5172e37685330cce19d42e5848712951bb6243894c8d5302fc1138095003e1aa41e7877f127e24bc2c789368d5302fc10f83cf0d521e0429a84dd0a662572354c3cf129e21144a840bf8d52089c04a801f0efe12242458932803f007c05f46a9927a089c04a86fd0efe1aa236dc31301d61b24113821f079e1bb439a86f30eb621f436d888b843e137429a833d0cd219b432d8655111623a42238ca7072213aa445caff11c921f639a83cf0f02121c5f683230d82241a3adc7350eb60cf4479475b879e1e045f684850d822552379c2270e6a1d6c379887d067a239a43ec6c1067a121c48147358eb60acc39a89e5003e0faa379c6f30e6a217e19e89048ddb0c4c07582270eb61b2437a86ed0e6a268237ac75b0d821aa424386f50e6a1f6a354c6a912b11d9e18e885e8d93087c1e786c90ece21f444586670f0219d443985cb10f1222e29a84dd0a66227a43ec88d1122211629987858b96195c3394781812a0f3c3368655092e05040b445cb8aa631ec2b983910872329a1a5c5bd0696172a350c6a111491dfe03e8c8f02d2134c0a28b5c8ef721ec3b6c855063a21021afc35f10b51d4618e88448d93089c10f83cf0ea21d6c3b6887310de1b2443d84dd0e6a14d442a86690cda199432d86550d2a1dec4388447194e1df61c88c828ef712b45fe8b39169a05041a48c9b10811db636083cf0eda115c3bc8487112a137429a866d0caa1244258887e8ef32284586889c8edb224c3b5c48711151da60f085188eb7025403e843107d6007c1c08ca70896031c0a281688ea31d4443b40bf817e0faa3a8c6c10d991cd604a807d05662fbc4f283f908962c2c0a280c68c97192c331472f8e6a0d0442f44b394c21cba1afc31d108d03ae075822706260f3c3b984b285c31a941af875b13460d1419e875105c21d523adc3450e8f0cf43ae435f934614cc2a986690cca199c34a86750d8e16cc2e583490e8e0d7c2ba474790ba21645ad84dd08ae050459546c78e760d0443246a594ba1a92259c21f0b8a167425986c70e8e1d6c1a2876919c614ca3adc489068a1dec2a98a0909621dd23a3c76b0e8e0d143b64747843e0d143ad87850ef216cc26e84570a6a19a433686610caa0b2c24b874702821dde1a78c9a8ee710c42b4476b868a1e2a363c76b096a0d1423e8772896b0d143c444b384721d9c3bb886f0e561b1c43c887b10e6) (ReplayFast.packedGroup 6 0x1c3c19f872682af0cf41a286da813b011c0ab854b07ce109426981570a9a1b341e7804702ae153404e854b07ce10c41f48381003200ac0e680c5046e091406185c304960b842ad84b3071e1bdc1a1871c871f0d0c38442e1805608dc1c7838d163e0b841fd83590666168c28a851f0a420792125c6f90e2909163688245113a21ac3fb88930ef212b41cc8241156d0916379876b0dee21a41cc824b17da09041228a408de71fc437b87ee8da3218c44a415782ae1a7e023867f8d3e134a0abc1570cfe1b3636686f30da22562379c4870dd30d0c41746d1890e1ab61a188388cff011c0ab867f00220acc356467f87ce10942188bef0cfd1ab60ab86d1109919fe1e7867f0fb61ab433fc88f10c2229433f88988d3f109434f46db86861c4a322c33d0db5133e19f875c82af055c36084ce8b2b0cfc43244cf82ae011c1f3842509a50b861e782e10b2a217c37984cf095a195434b818f067a243a2cac3cf05c2121c1a1864485c30b8422184cf095a121c32a88a309df1a5c0c744438886216a0c7c5570b7217220abc047079e055c27786e9031e1c54259c71f08ae16541a184b28b2b137432986550cca2fb41a1821f0ab6201416585bd0b291c7e1a188288e2b0d0c41a418f879e1be438a86f7068617142cb818f0e3b0c643ff4715868617142cb818f0e130c643fe46f9890e0d0c41546f58686209a374c3cf0dd22284449889d0ef2137422b84cf095a087c32886550ab61a5c4288b330b7a0d2437a86608dd30f3c374876b18321bde22b84dd0b66133c25686510ca6195433086650d2e0b245f68c3716711ba624388948d8f1e7418f884889df055c02383cf09de0cf436386db86862042363c4870d530d0c40544ef85c213bc354886489df13bc32cc33f0fed13be33f8443867e1fc2170c859067e1fba0abc04702ae0acc32c801107cd007e63b82270e690046008801f18ed055e0ab80470d8e1ba437b84430f06242c37c86db18ee0abc1704443808e0f3c008801f012a31dc13182af0362110c37e84cf0ca2196c27746fd920a0c843ec46f7890e004400f8c77055e0c8c1f246f585920cca374c3cf09121ba4379c33d12151ba636b885f099e1944329865b0cca2fb419e821f11c61ba466b46d7867a2432363c48919ea227233fc4cf095a195434b835d1671055e33f81570df91a7e22383e68cff011c0a8801107ce10942188bef02ae1d62259c829099e20c20abc34502ad110e495890c83570c8c3df415782a2011c2448157002233520aec5970b3214520abc15107ce0fa4212843100520064090815717de33520abc15107ce02dc1f4801901320e0401480c3018a0f3c0ab8a5882b70b2419c415782b6087c0ab415b82a22fb433684b30682195424b885302b605741cc8a2682af053c0ab833682c30d0c40d40478886011c2a6854b02c206ac33f854d0dfd19fe1a28443808e15342a5816103560b8e3f583470e5506ae023854b0a9a05840d586f70a9a1bf20d5c4430686110c023854d0a96058433f869f008e153439180470a9a170c652854b05c60cf438981ab0de91a7e1a284428cff15341e7867f09ba1b1c1cc83450d3e1c7a363c54b0a9a0d1438a467f8a9a0d1438e4443808e15342a58161079e110c24e867f0732092c5f6824504821b5a125c39904951ade00b8b7a8d3f306c1fb467f8a960d1c394449d868e1cca0d5c5c100fa1ddc2ad849d19e606ac1fd802c8b970d5c6274443808e15343fb80470a9a11f43f64331895e17220b0c6c719dd011e0b086c1079e110c023869f0cfe0cc43b7874d06320c943a085cb0e1119fe1e78443008e1a7c67d83cf0886011c34f8323062a1dbc49d8937118a052467784dd05aa249c10f867f0a691a7e43b872b10e621c40a48cef094221b410f85a917da19fe19a866506921a7a023c345008d172e1a782b906dd011e02386f30887172c221804706621d5439d45cb8cfe172c221804706620d0c38985c50b2e063c37a467f8646172e22181610d820cc42438730831f156c1a7818e8887011c0b083450b961d1c26e83d7079e0d1c3a185c50b361674250814b088619fc297444380fa1adc15483cf0aa2161c22580c717d60d4461a418f964e339a0b0c18f19de011c0b084430dfe1caa364c32311de156c378444382c2011c1a286f282c3011c0c78cef02c2110c36484430eab0d0c39146c986861b2239bc3230ea91b2667783230e26156c37a44438e1e0f3c39b87290e660e6426e844309d6091436447538632200a0b0c04702c21bf61a285ca82c30d140b046458646202a1fbc4df0aae14ba0b0c047079e17143a384dd0dfa0e6432283f702c20e7c4de46458e4219123a3c3470fe51d0e1a383410fcd1c8632d84ea8dfb0d1c3f446c799d605240b4418f808e063c37e86c706621bfe1a187168d8f087c1e7886710ee21cc26e8bed0d8e19a237ec345008e063c379c3470fd5063e023821f079e063c19886f706621bcc394870f0e660e645f6824b8cd219b432d864719ae092c1fb46f78e6e0d0c39046f586321c42379c6ef17da0d0c3348cd10df91bbe1a1871c831f011c10f83cf068a063c2e5c3470fe9063e1a387f3031e1fa2266c343101d0c4e1a08345068e1f9a17ac18110f60bd447941818b961db2023c313066213340c0804713451ba60d881b704be0abc3e245e9862a)))) (q (q (ReplayFast.packedGroup 6 0x12c422c8b790b910d4e0a4833506a20d4c221c71300a605241d38b29003a031c1eb84b719e1063e2248441018d03466458b0480a7014c0c7895508860b3c16a80d11129110e029818f10560d0c6158894831f122c0c7432d863222320c7c053106a200c167873a80a7063c16782d5065a110c02988988887063c2d48bf708860d0c0c784430ff60cb416a871c88871fec196818f05aa0b3c3f88847063e1e6c11e889b1676110a196c18f0a6a0cb42d8832d0a6a1ab2196c5bf0a6a063c16787f5067e218408a8167065a0dc22dfc535031e0b5416787fb090e1bc443b45b185aa0d0c3a9453589161fec26e818f05aa0b242d487350a6a201441188290b7e116433086510b621bca29ac18f05920b3c16a84dd0ff616a439a834310a222242df889308b2198432885348b630504598418f8fb6063c37484dd031e1c24407880b0db6156c10f8b270d8216c42e087ad103e209441684b10aae1fa42e447ad8e12203c3ed818f0db6156c59386c10b82168410f834f0f5a0454237816b06da012462d47ad8372137417089570f591b6e08a871e89db06e425884ed16d61b6a259c4b300591f6e0c787db185622623edc7db031e30ac3f8880f047a226c59d879b063e011c423480f9856063c22147ff890621fa3f7c39b08dd1f6e0c7873b11391ed602783a30056072239dc11f0ff5063e245818e8ca70c8c4044535822a1ed424944ef8902121c40b418f901e1234615881b0a6a156c3bb8b2702821b042e084ad09de063c32a83430de5063e34b83431072063c41b44ef895a229444488a309de124a29ac80f0ff630ac39d81410a6a1f6c1a188228a6b12b444486a909260d2432983330cca087c29a473b895a0cd419c8349043e1cec34886930cce14d41a18839100a208c26e84590ffd14d6452885109ba14d43f783d1104e229a3edc48d08b21f6a413c2e110d5206e615865882af055c408480f8ff630ac405880d90520d0c449480b88b61cd23ddc7bb063a1eaa403c7b7063a1e9a401c34311411fee3fd88310ef20d0c44e47ff859616f433047fb890a1fea2cac7790b2a19143fb45958ef219142ca47fd8a96103211ec55304791fee40e8779068621ea3f7c5530ede1fa65a385308ea30c8c439443d887a2272299c53306461d42299c53310b1096e40881570fed090612d8892847b08f433a865f0cce31bc12087848fcf1fac19188068fb71f6c26e86ac8fb70d0c37988050f7a19423e0ca390ce51aa62dd845909622de42e644438d52110a048c09102d51ef616585bf0cc11ed60a081668deb1bd44464247853215d211ec4dd0aea08f412387ad99f21e123c0c78110ba0cfc3f947918aa61e1234ec69d0f0b13742984781867a0d0c406473582922ffc25282bb0e69125e24b8c8b0a5d192e233864b19051dee0d88b1c87eb10fc1fa4779859e30aa277c65509dd1dce13e83328edf154c2de85c88edb0c54480476b83421bb20adc21f02b51966322865910c91a8e3b5831d0d451dae3c8832710791da624288d68ecb231418b87ce8ec30c9418c87a68ebf0c643d6475b891623a23a6c74d113a121443d474d89161224438474789122302377c6ef062a0c5c3e2474386460c9418c87a48e772ddc59988cc857702e415d4735885e12fa387c05d00be04f2384c70f090a122c384472b85ba0cca387c71509121c3a38fc167187204e238ac921090624da389c07900460e9a387c47b12851c2623f8926823f047c17641a383462192248c3d109211be619a833700f60b7237bc07900f60cda379c8290926208a16ec2db05ba00b2377c7b5064222ea376c27d046d1aa619e86a88db7154c655458f87a2163a368c05716c11b362d98c2e8d9304540b546c1869e339a34fc43d06320c8c458467f8a36145c2f4c43507610aee060818d0575124622c84b1186612421f4c4b10b910c2e22c8890808f0d3c1b84011808e0c2c1f48381071a11ac00844d38fea0cfc43044cd867a1332259c5c109ca16aa21ec5e912150fde25884ad1285096e12d890487cf0c9c3cb43a786720cd41438236871f0d14377437386320c943d7430b80220b862d68bba848b169c199416199aa1cea023c0110b5a17142a5845b008d055e18a8804813b055c122404788d630541c083a6803f153459e4011813a004443b8161013a004449e809d002221dc02382e1003e3022170c09d002224f4008809d05c221dc02383e900560f9c06282370d910b86023809d00220f9c218842510ee15345f789a0817f155c1fb8b4718b10046008809d008e0b841c7801f0cfe011c2a5801f013a12cc16a855b069e2c9c2e285970615007e2a5801f06e602fa00fc2b30a96007a1c7c2e1013a21ec360838e85c3004404e804707ce0fa40628425086200ac1708237087a134c170867f86862072269c42508620b842ad843d09670c641a187fa887b21ec269838f90e2120443642e18a9a2fba008c69f013a004402383cf071e137419e88e711e623a425682e111da12cc2a8843c896714bc5a38caa887b02740238b1f06320c9445587b70a421da21c7c09d11aa0046023867f013a21c4023886f095a21ec42a83cf05c221d41c78011067e1faa008c09d0a9a004415786ec871f011c04e886f095a0f9c1f48867084a0e343bd82d5188e10f450042e187ee2d1c0c7424b837206dc3c642458e86) (ReplayFast.packedGroup 6 0x2306460819691db16642cb85290a46082c28f46f392f61bcc50148e9899205d40ca48e596fe19aa3e5c3c313991e0e28f85228de70f0c4fd46a38de60c8c35147658af614a23b0c5ad0b5e1d843b2887a8ec316b43b085ad0b5e1dd6420831f0f29159e1928908890b16743fa446589161f2a130c9cf0b0227220a9c5af0345041e082813f020a041c09c85ad11ca054c38441078eea0414232809f02d6041c26b8b3f137a27d423281050b8616bc04f82610a5205ac08384d7167e16044e585671315041e2d685af0e9a041c24284890f05159e0af82650acd09862d78041039606840e385c3013e2c5c13048e78b0214a23bac775020a16b42d788e706ea04e458b821502a623bc4e848af939a0f0c4e7477591d222bc2d6839f020a1c243ba84d7080205aa474c8e911da27d2474c8e700d62c5447488ed139523c61e583cd13e523be173874c91db119447248e985ce16bc457888891cf041409f48e58b5a22bc49347758b5e1dd2457c5ad0ea616bc191848910d91b3e19186ce8eeb22242d68927020e1dd2422c5ad0e110a9e2d68af684370a9c0ef821a81bb0374422482f89c214fa413c22f046a07220d3c51f034e0c042d541a78516069a24cc38d09320faa3fdc0f700591fb611583388df7005c5b440df830e1fb201ec03d01bd1bae12882be8d97154c29846bf89c21fea35ec55f17c11aee29c823682b308140cf8303051607920a9c05f09ae13441ba8c1d02b2134426b842900be062c1aa8375162e2f542618c6b0982209c2cd80e7002601b41ff815286ab039c58780250032031c0368355105d05660ac83748d4f289c1de8a2882b3135c07384d1031610a402f81590042005406382a500d906d63ef87a303721e3a0d9c1b3036a22820acccc509a1054e03b835b041e085415588af02b2054c35386bb09121bec35f81b90db91aee36586bb03721baa353ca41077a290a0a9c3ed019a054c533415980ee239454c815382a61a9c12181b902b11a9e35d84890d7d054e35386bd0486054a472ca3b077a28f2066c0cd02be32e45da819683fb00cc0fe43ab80b60eac2f248d5804a0e8a469c50103cd23065b8806683fb07f403343ff8b8a0ffc45748b18c160652457c57f113303a422748958166030c2274891879e127a422c26f16822112447c17116fa06ea446c1a5050a0792445c0e504fe0b12176c2cd00960bb2443c009001a073a442c3df094920fe44288a9064620fa442c31d0632214a0e6c04f03990b46168802d02160bb22e6cc690b99202e2d7880a90ff10fc1ca85730cee13aa38ec6750d2215d438e8c268ee31dc43c1487d89c221de5f08b1b0a3d21d61a187308ee3120c3b842f7985a0bda29ac5530b660dc41a48c270d2a174c29a487395c214ba438c8db121e0c5445142338466089c029486f81ce01740c68b9890cf05fc5b2412599722f9c09248638a722a9a42fc2af0399216e270884c90b30f3c29e4855909a08bc122484d8a922fca346c5110d19212659a81ca908b09bc61d47fb8a8a1fea41ec18d163120e62a38c7e90630be466940038c2a176c033800303a50a8615882a1018d07060e08b1c905f0a941b6482d895a2cca415c089133920a603b807d0815209e03c807d09492096096830e903b16842d1810281bf037c04d481b901e23ca1afc69f06bd205e0ed81ae8a1f143c2d545bf8e8e16fa37cc02d028e1be2407c47b1201202e1668c468ea712243a9480989161e6a3fdc55f0a7d1fd603c807b06711fa603e87e88fdb063419a47e9870200b2111c52d04451d1e24587468fcf0a3c2b6476988ee317a3adc7cf090a1f723a1c5c105ae16aa1e9c52d07a51bce3ea832112010f9e1f388570d470c943dc42d185a20b4c01642d785ae1a8a378c04916911bbe418848510391ba60c5813c8d470b64016468d851a079a266c163027d000602c800087cf0c8c1f3408d811a1332329cad115ae0d9455740f981f223ca2e5c095081116fe3b488c48b631654479848512151656244875a81f31f3c190887a81ef03dc07c85aa87cb16cc2d8408d811a0f9448544cd913a1e6c193885a888702240b441a388061bbc0d1444190ca229c14c87a288071d0c351435386a22f12118c089056209820c0c5530d19007600e805309a216fc26b8441098205241a981690b3a100c2e2401d80a6007408fc44709ad00760c08231003a0b5408f84cc8463060400e85950462110c2e5848306461fb22e5c4831011110e16a8443047a0c8c276c483110d110e2d982bb037231bc32e8b030cae110c24188fe8887154c1d3c6f1184d0aee241885684630b5408f401d83022cdc2668181166e00742ca82310fce11f432987ec846308c423e8343047a221a118c231057608f437442bb89ba215447884ed11c908c637988e6803b0b54029814904622ca419c83a7066a110400e85ca8463052419c83a7057608c422141818db606023edc483110906063bc8595091206023d6c4890906205a3a9c48311c90aee02982bb09a9134e61c8166899b1334269473b908a22920dbc1b9036e1e3a39ac37f07691136222844d18a51ab626e852e86a705241a986ac8e3b0d24674471385020d62379c32310dd1bc661b87848dd30c8c43c46c18cbe2a82356c3a7067205a400b8c5b06e916fe0a282ba8b6316ec2de88cc8a6b33942ba44498b76)) (q (ReplayFast.packedGroup 6 0x6e412e8b5918ce10842808a328f4b1264511836d03f61a3c3d2495785f6285a2e3c5c7146525565878a2c92a7336450e41d9984228aa005c17d00ae0bfc00385e716de184c00581d8800f00140038ca283e7099c13f8281143e28940ce82ff03b217d464a41d38ade15c42288a2c8337066c13881f303a525461e18a2c929f10945168a31041a0f0c506494d8a0228c24a5c18d0a72129426049398a0a31041dc4935815e01b2499c05d01ca031a497c92f141924c65b983c9144d24be032813e925709ac1388a2317262882306c0e7027d0d561aa8b0f199a1834494c753103524961c18c4891df0c0c50f447388e628ba469c07514620eec5138bb11446069450d80db0826016c0ba85e511dd0696133826904d609bc5108a1f1466069410688d291df286c26481750776289c5188bb11446036c302836b032922be61e80b700560ee43e5c50514611e760cf820503cd13de20f84f7145d1afe1e08a2c8d1b1a3450f86bf078a283235fc3c1145a1ade1de8a27167e1a3e1068a308d1b09ac17e8cd90c2a140c1308a1a8d0f0ef4513466b993e01b224cc2090d6e01b2008c22f002210bc24c42b5856a289230dc32f1441183e0398cb28bc728841978a188b3f2ecc51841ef83de07dc5188a1d141a0f045d98a2c89fb0634214805d01ce313c1478bc100fa28c42bc8bbf089e151c2b444f78832104c5158a2d00fa21ba1d5c205174d017e038818900be0f145068a1b07820ef40b78a2d144e28c40738bb3167e10a45d88c4f143a07b41068a23144208ec50f826b01b22d445b383ab0c410f4e58b81f114390ad62e38a2e856713d41bc8421075d0a8e27e84f6811302240b5413b939e272c1f98984805f00bc151813b12d10a8e15a813b0b5e0abc15985e305460f4c4cb42b5855e0ad4618413b855e0ad409d859f054621122f1c2af056a167e6188138827704ec09e44cd8b5e067c0e5415380560ee209dc05f05660abc0178153025e04ec2d782a3125624bc4bc43d3811a16b42d7810711de11e407c42a380be135c2688445031604ea130c17108ea04a2079c019077100be017806501e616b42d782610c3604fa130c02f049e01942ce84cd0671095e21185e4835706ac3ce402f84ae00cc2d682af047200bc2c0857b0a4e13cc151898f140a032c13089d90a0a27e41df89f3073e0fb433585e30bb2167a130c0cb04c10a8e157802f0a4e15ec12b80d707860a8c1e980330b3f07fc03343d387860f242d682390bae178433583ed07de0e7c4f88b1b13dd0a8e2798995131a14144c3826183e62d8c3078c9884af0abc2a6825704c20a8c21c802f079215ec1e9852685470abc12b8261049a15343478261049a095c157854d0ade00bc29385810af613cc35f83d3131e27842068a05077e09d415189f884c3095c4c280cb00de153413180550b5a0abc15a8291047200bc29385810af609844e983c90786105c4e589cd17c60e7c28283ed0812271c335842d04f2177c5c7816d0bc9095e12b859f0d0e0f2449689ca8d0f167c12b87ca8c37011409043a1809216b41d0459f84ae0a44130802e87a7166411c824d125214fc4f9840d13ba27dc1e1827513de249428283db0bbe27544f8861b033a088a187c04d02410a8e1ed89fd06f60fc41e9413b8b5e0ad42a68b8d171e01dc42f826281e724cc1518027055e165c2ce813b01e60acc2d781a3061e079c17980f50b3e337c01480150b5a1534343868d115e00cc0ff83a5126a0f24498493593660c444d449338b3e035c069868713811a3634685050b0524c61df89f88277167c03282af056604ea495c5ad088a1c2209dc5af125604ea497c4cb0119167e1578015056a01b42cf492b825a068a2cfc59f12f21a1e2c0802e8b3f0acc157801502a604b401485970b3a16b42cf83a50a4e25cc1dd89750a0a0c3a017c59f005e280a1abc04300d900be34389f5005e0abc59f83568d1f16b4131892f026d0d5e4bd83c513f500be49586870b3e16b415782a3056608e44fa8a0312f6054c1cf82a7125a15f402a83ed07f2004c0178993141627fc33880cb083a05b4347835704f627b2343c9310b3e280c2be8a0b077e27ec15982af02a632ec2cb859d054624d44d7830d126601dc12782571786278c4e889c5140e01cc13a81ff08461a1a49ac427025e0ec40128670926724c44c980cb05660abc0a982f30b3e280c1df89fb084e32ec01a85970b3a0ad44d7830d126624bc5874933849a2e3c4e8818503fe0c444db493192f624ac1de89fa925f00ac00c8ca09257167c15782b500da00645878a028b3f0abc15a854d0872160c2cf83bb079227ec4bd806d003217a22cfc2af0b3e027c49589f5125b0124153492b88721bca2cfc54d0872160c2ce85ad0b5e0ad44fa839f1252102413185390b3e10c45c780df002124a62d6839f009e249e20483810749249621c840d131627bc1ed866b07de27c2490c339030a0cca484c5a70a6e0ce2125c79304961efa358c01700560e9234dc3230d611a6634d83450d311a6e34d83470d711a661a1869890bf004c011885f0395241e2a48bbc9207168c2d3851491fb02ec05c807b00f21a041ac83368feb02bc5e5468185aa1fd231ac07b00f2304a25bc6810c6a31521ebc3d7096e127a413c22f192e026613180e10131012e58e8c0d0096209a477c481020d) (q (ReplayFast.packedGroup 6 0x18cc1ea837d0bd228a2007ca1f04f228cc2188a2b086a28a41be8437145e006c0ea8a2d04e228841358a2304ee289405580a7014a03b4014801500420b741978a19091e31542fe86030c660f542958b21143a0664007803303b3234c50641d584f228cc000842b1255074e02b805911de285a0dcc97f0792289c1c183c3145228c428283b48013287c0cc8a290c821864309863d001211cc093818b945a0f045144009884209e427a805905660ebc51380090086062c51781270d7d062e50d81750bce032406c806d144608545184187842a239a0c1c28316e905ce13a8222824f28c40918a29024e288c0b6cbb10d0d049e5d98a1d01ce10a40918a29143603640d28127167e07b41068a1f06d605b451984fd0af2289422881731062130c458861482db286c1b5819901b2017400086410c2a184c3058625130a0a7451081d3189e130c51281730329049e3538123943601740008433170a00a400c8a310cf6288c091813906d60d54098412386fe289c1e38a2c80ab0004133826f1266288a001c5d1192500060b68055143e000451680c11436000c517818b031a061c50b8a251432312c13b82ff00e218a421d81b8800700045168a1b099210540608055143e01640b68003142e06240c18a25143209dc03880ad0c16049a001c001145a10540ec8a0d000628a406181d5030a2894125812283ab015450f81d9141a07a41358a23162e28740cc8a19000628a406182fd170607c42fb85d103aa092e27983b683d328640388c4b000228b420a80c100aa287c0b682fd0c5107660008a2d000628a4061893083730d8c447412786c60652091c055143e000451680c1024605b413b800314520bfc34481ed1305048e0018a29018601d451583870761030606d8a1a800b13cc2b540038d7e00065188001141a286c02a8a1f12fe0014511826b01b2000a002c0b3018208542c082c116122252001c055143e07645178123024e01c40028a190306061450b8a2500060bfc0dc41d983b2062c50b41d9830e28640c68a2500aa287c17f84ab037317d40dc4123883e048c51441b980aa287c0008a0d1766254a093c001141a2ecc50e8055143e01640b680ad0bd6140c2e881b9024e285a0dcc055143e062451282f919b1049e0008a0d1766287402a8a1f00b205b40018c4b030a092c512400380aa287c0b68bcc8003015450f8003144a06240c28a17143200042818b82800328c40018a25031a28bc0c28a1b01a600045148123143201c402a8a1f00b205b42ed8b63143a049c05641238846106c51981231455049e02a8a1f018209c413581b88003000c5128185143201c450d80d3031a28bc0c48a17189628c402a8a1f02da030420f8477197a00043b48503144609c42ed8a2116c6049c50e40039462015450f816d018602cc13b81d9142e060c0c58a19145e286c03880d30006288c2c0836303d218140ca84c308a107a602a8a1f00b205b462e85e51456108c20f8a331452048e1c38cca8007076450b8a1b01a6060c50c8071031628bc5188055143e05b406180b303ee0d9400181950986114402a8a1f04ee01640b6856f0af2185c51982570c41000e0ec8a171436034c0c18a1900e2062c5178055143e09dc02c816d0c0a182c2f28003083e13cc0918a2883b3015450f827702da286c06985dc837328845118127849a2e02091c41b03b101560dc816d024e288c1048a0d03d225a402a895d144a28bc2ed85d90c16286c0698363032a048c35984c3142e28b40c18a1900e209742be8a3311d2108c2f3425d818602cc2284127824e087606c8a1a83d306e40c48939142d049e093815386d6286a093c9870bde05b410e86270c16286c0ca812702a628a2093c127144a09740f48a2e84bb062c0c38a17189609ca0f4c4c71435054e0dc81e902a6144451989390569054e06180c102a607aa10ec29103d206e412e898105f628a44578a1d043a14145808a2104d21a2a17dc981130e17bc0dc825d024e2894136829b115e0a444c3862d03d206e40b68a1d043a0d3411d82fb1442285c580818b0a02171c517412782da06240c2818d142e312c0938a2e930f17544ae898114192616134823b16a1260634781b892bb06e4518820b040e288c50e80d503f922be1038a308f27082c518434d86c209b41a641e9825e285c49c81b983d225745188793130228cc50b81b9018222bc28281e693032604059801700da25724c1c0c301663304036479381660304335425d83da097450b81e98312062c5128a2f03d2171a12ec98304ba1e4a4c1c1ed0182079400b80b300da1e4a12ec98303da28c42808505146606e6514842101660d5c51382f3077628b45d98a1d04ba06e4512498383da02cc0608c3e8f2703045068a311306318c3c94983946214045198123056b285c0c4818b05692606060894d03cd25a60c5895d8246285a0f4c0c1025e25340f449398d1e048e091813491d309ec5128189026921be0368a0c8feb14445eb47a5831204c23c9c1ff14391ace06b88e88c7328c41058a2286f3083449c425d8516039c50d81710fea2cfc036886f144e005c517837903ce11dc27986390251092e17d819903e209dc0e886150c26140c2f38005037506e607382fb14360d8c1a481b102e21e946038a31041a2e8c511836d04da288c0fd87930d6606c402d824b0f7e) (ReplayFast.packedGroup 6 0x3563e580d481b3003450b801b0042000406c40d5805203541dc40d9978603a45128b8b05fe287a06ac0a305e6003450b8027018a07ac053c2fd143d028e0dc8433145e003450b840f02fe109c51680c101da003c2168a2b00ea18a202cc5f519250156006895680231804318861f0bfa184c0ce82ff044207441498178801b00a402a8a33014e06a4006805514660a0c511828d143e07d41478a25051228845e4800d00aa28cc1468a1f00b203ec50c8289144206741418a23043a00440628071001e03b401486110c2618742fd85e7044a050c20c852b0145029e02a8a3301fe03f44bf81d480ab003402a8a23050209f413f8a251442287c053861101aa13cc17c8c9281ab029c308800d00aa288c13f8a1f0502289413e8a2101aa28a417c868281ab003406283b2814f03ec50c800d00aa288c13e8a2104fe287c0ce8011018a003c07680290c3a17ec11281430a5614b4051c48d07d628aa02ac0fb001a015450f828b050a03f419d4055801a02d400a805503da07dc437405f843a13d464e8a1d0782167c51640558052028c02c821d0022003407d8a1900e203fc07e800f005217ac2e88055144a004407d8a1900e200340628029076228a427a8cc880ab03141438a21033a190402a8a28802303ec0088a1880ab25fc27c8a30801b00a406c800d076228a2006c0a7146607a4010801b0002036406380c901aa289402a8a1f00b203ec50c8071001e03b427a8421143605bc056805f0c6e073c2ff8a2f001a0ebc2588142814f03ec07f80fd12fe083c05389090b55029e06c817b0ad615bc00080fb01fa0354512820f049628ac0f480210036031c0648a19001e03b4183833906b20d6c1548a23053a188c2fd8c55014d05ee4bf80fb01fa03fc107824b1456141c0bd8a28849714e419c420f81b2035451280ff01fa25fc0ea87e682f7008400d800101b2031c06480d5144a015450f80fb1432003c076841902f628bc008805f80b201c42f585d100bd05ee02c807102f602b42ff8c5483d3036407f80fd005225fc51881e909f228a20f4c0210002036402a8a1f03de288c49981e883b3076451641e983f2283206cc1e900aa287c07d80ff018205b451684270852109451484a70496036450680d31435036650c80c1145a10945158429145e123c2138a3314360364511820f030e1462107ca1b01b2288c50f80c1145a109c51484f50fae083c0048a1c849707bc51181f907a628320f4c0fb143200440f4842d084a062a0f4c0fb143201c4007840f00aa287c02c80ad0bfe17ac2e880d5144a03b45158c55145e10cc02f8a2883ab0a8c51841a997ae28a20b6c01b0042000406480c1018e10ac51640d581f60d2407e83348147105c2108a2d161e28a202ac12d01fe03f4013897f03d60154514805b8a16144c2d5405581fe03f401381eb03ca03ec50c800f01461a3c506805b00aa05ec517842912a1016e06a863880ab25fc0f4868f141a28cc210805b03da01c402a40a3804e0794051868f1419028e010801b0002031c064897f01fe03f401381eb03d228cc210805b03ca07b407d8a1900e2003c00880558cf200cc5188207143900460b78a1a801f099c0b68a33004e003c008894d03d500460b68a33001e253416c82f302da28cc02a8a290022003c0518267004e25fc0f381ed0f26288c134826d1442289429b8303060a16ac50b8101143206a450682050d1a28720d4c311006628746318a3082db00440078267004e154413d827504de28945108a2302da06a40ea82238f26079a0eacbe103c215141a786ea82db09bc511800f04ce009c0d4801104ea288429d826f144609ec512855100aa28a400780a304ce009c4bf82f305b20c0c18285ab142e118c0808a1903aa1454111816d1419088e1df8a27097625420eac1e718ca07b41048a1d141a00cc188405580aa28ac21681b980520ec202ac1b900aa28920dcc00f005209ec111405583aa0bcc00780a901da0c0c50b81b9141a06ec2f885fb00aa10d42198a33145e09d462a85e280ab003c014802100aa28cc28883b8837300a44aa81d5001e0c1416c81b884471fd451941b98372003a0eac00f04ce009c3e581ea8023003c133802703aa28cc1378a23002206a63c981e48023003c0ea8a3304ea288413d8a25065e286401480210036005416e80ed00020bcc1818a170206118c0088a2903522c7c5178a2b18aa17f42f98b52802300a4010801b002a003c0ea8a3304ea288416e827b144a0cbc181810308c60d3c1378a23164e09341778267044628ac1f58011016e253c16242238052008400d8015001e0754519827514420b7413d8a25065e0c0c0818463004e117c50b82f3143209bc5118b2704a2099c0768001079e088c5178b9b081228b41dd8b23144d088e247847717d215644a041d583aa10ac21a8437086228b451481d9945e28ac1e181d883ab0084133801b001e00a400a897f05ba07542b681e98a12143a0eac029001e099c076800101fe118c0808a1707d62864515856d09e6144451484b7014b1304517400f84ce006c01080270002287c13c826b04e228cc5118a21001e029411b8b8d0ad1029650f8271144209dc512832f001e09e45198001014a029e517894b08c61302052ca1f04e2288413c8a330a7228ac2958277144a0cbc50c80ab01da00a42478c550c06))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6c0988a2b18ba074c1b686e68017132c50d4005801628c43068a230af210ac000800f1912031c03d8a21000a287c280856a800b07d40078579085600140a9800c800b00145b3400d83ea09ac10e800c801f0874133828f05120a345128a21143e0be41b081f5168a00363098625053608ec50e8bb3141a0f2c1e28a2714520dfc665400b946210ac4bf800b030e13fc5068a29077e0ffc513400b946210ac2bc8b10800f03a40c140038002008400d8029001a285c0518a2900222864001840f0842107c20c8413146628bc5158a2d09360f8c25e8a1b031e0a34141828f143e288c5128127196e2832001c003000e28bc0058a33014a0154053800d142e003c0768a1b02e22d5a005c007145e000c02a80a7002228640518a29001a285c00780ed00360084000800b14462eb45168a1b02e20f0c5068933085e28ac03a8b568017028c5148027143e13d40038a2f00060154053800d142e003c0f7807300bd000e0538027143e028c514800d142e003c02c8003015a28cc27a800b144a0a041438a23144207bc1e08b67145a186431e8c61056628ac25d8a26800703140538027143e001c51780a31452003450b80ed0142030410e8a2d14460364141827d025628cc51085f709ea000a056c0a7004e287c0068a17001e03b41478289144a28840be82ff172901660538027143e001c51780111432003450b800f01da126c515807500b202b4519828f144a05f45c340ad80b2004450c8007145e126c515848d014e009c50f80a31452003450b800f09ea002c5c88a250a5a0a1c5104059818a029c0038a2f001a285c07680a1018208745168a2301b20a0c13e812b146628842f8863f00b1029e0518a29001a11d450b407382e2286a013c007145e009c1428a21051a28cc039800f04fe288c10e800d142e015c1458a2502fa17b431980590bca1814062800114360d940be8b9e80b3004450c80a31452123424d86851455009e02c8a0d002228640808029002a006c010802712fe1a3c0f281e70e8613ec5184059814628a41e18007145e01540518a29001a285c00d8021000228b42148a1b018e05c40738a0d08ea001c51780111432028c514800d142e003c0768b5700ea0efc5158a27093612ea02ac01b0042000406480c1018e10a45164007804e001c50f80550516016417981e5014e087431c40a78022286402a832f144201cc0068a1702fe028c5148477001e03b45ab4059800e287c02a828b001a285c0bf80a3145211dc0088a19001e03b402c8b6f00e6186a02cc027043a03540538a2280ab001c50f8027144a015402c821d144609fc06a80a789e6088a02cca25014628a4076800d142e01540bf8477001e2dbc05285c6800f029c0568a23014628a407d8a3309ea01640068a1702fe11dc00780ed01aa001c5b74059814628a40068a1701da09f41408a21144a0bfc02c886681f702b4511800d142e05fc0518a2908ee003c076828302da2d5c052c011143200a403980751442029451540ad801a285c0bf80a3145211dc00780ed043a286c5ab80731442004450c80a31452003450b80ed065e289417f88670c5e2f92052c4310a7205341f5405f8c6e221c1d740118022017c51980ad143e003450b8177001e0084000828302da029449985dd1419029602f8a33014628a4218843708560762008c00d142e02b450f82fd144600440568a1f014628a40068a17014a289407d84f7141a19bc50d40fb9446087407f40a5802208740568a1f01fe028c514800d142e006c0108001081e104c0638a2d01ce283465b8a1a8023087402f8a33015a287c0068a1702ee028c514800f01da0004062828f0512289451082ff002203fc0a1841f091a029202fc0ad143e003450b817700e2028c514800f09ea108408181791446087402f816f141a0bfc07d8a2482f3040c0518a29015a287c27a800d142e09f4510847503e5040e0518a29015a287c27a800d142e040c17e80d48207003450b80ad143e0bf40b740d5814628a40068a1701da006c0108001019203040638a2d085210945178be9145502b601380d5015a0874511827f044502b60a080d50206003450b8179051602b4512417980e2003450b8177001e050406a8103014628a4076802703d60bcc23a8b6e8207028c514800d003600840138001081e108420f8a33145e0a340f580c705b2040c2318ba481ab05040518a29001a006c0108027000205e4145817b01aa079417982d90206118c07f840f083e031c5d28a2e81ab0674511814102f20a2c0bd800d142e05dc03880a31452015c007894d146603543478421040e28342f28a1d0baa07f20cec027033a1e4c5bd419d80e2003450b8177001e05040bc828b02f6028c514819d145a104c07682f30c5106760a08179051605ec03880a31452003450b800f0036008400080e91786031c517840f0ed105ee27980a31452003450b80ed0036008401380010192030410e816d018e28b451180d5085210941058b7b145e28ac1798be882f300340a0881d004e28c40bc821d1446082c5bd82d9061905e65128a310a0228cc02a816f814628a421080ff801a285c038817701da003c31440ad82ee01c402b800f01da02b428180550375035640e89030a2a169408140a7801a0bf450b40a38146003450b80d5014d03ee14082871446288410e81f70c1d) (ReplayFast.packedGroup 6 0x2d43ce8509033e079426681cb0b82039c057805d059a099c05485aa801b067c020820503ca01b405a879d0b82039c057805d047e13ec01b804f052600341e08039077a2a9201cc4f305e6032401c847504c217e431e8061084232b44cc4061877a2b9201cc3bd15090036020820500da039c05b80b3001a2aac01c84c3098e12fc5764039840a010403680e7001a2bc45558b171596017405a879d015e067c0f2823f05262a2427d82f3019202dc0598039084610745768ae901562b5426083650936223c0788a9480730174020820500da02d43ce80af033e079411f829301ce00345448aab02e2027c527806f00ae00dc27d85c105e6032458b84cd1332179431480710c0a03bc54a8191195e29b40a882230602069a006c05d0082081403680b50f3a02bc0cf81e5047e027c2e084fb009e00341e38a4c801b0174020820500da02d43ce80af033e079411f82930b8213ec027800d078e2a0a006c041040a067c0f2806d016a1e742e0805d015e08fc27d804f001a0f1c551400d80ae01bc0208205013e067c0f28b1700da02d43ce85c100ba02bc11f84fb009e00dc17980c9099a05c42658061010a0a1c1128add14de00e407b836b04fe32bc07886070c0a2a5c2f085e5001a020c11d826d15e50216102804100da032401b84cb02e2015c03784170bca177c3028caf008208140cf81e5162e01b405a879d0b820174057823f09f6013c0dd8239010a0dac563406182e201bc07781250c52105c142404f899a067c03081ca806f2c5c01b8205008201b405a879d00ba067c0f281bb01ce027c094819f099a09a411c85c10396013c13580cf15e20f1c56e40cf84de033c1e38ac6825300dc0208205033e079458b884902662a2c1378a7a8157067c020820503ca01b405a879d0b8213340ac8301051204e2054c45f0e122e9426a403783760174020820500da02d43ce80af033e07942798037015602a41798475025217e431e83af06ee03040e54037851a09bc020820500da08e40738b17006e0f0453e403784de09ec0548205008201b40738b17013e05640998a49158a2a7453484cb006e057c5ec428d808208140cf81e5051a0814020806d01ce0f045474293840a01040cf81e5051b04cc424426984d22b3413a8abe84d309a41378ac2834f0a040d3407180e21b42144c07d0b560e34087428787820a1656e83f314a10a0603c8b0704ce03ea067c0cf15b1002e31f800a84ff0dac44740cf80ae2b2c5278ae9155609bc20e8171019d09e62b88aac84ef0a4c14c883a84e709cc13b8901063e1ee213bc31d06361f52139c7a9119a0c9c456426d82a232fa135c07d04960302133c5ab04cb118c230802c84bb097446c87af064e22ca12ec25d0fbe0c6c486425d863e0c743df425784ae097439e831f0eb9097618d83270e91095e382870d063a1c1a128c0410395092e1c6880a848311f424387d0847f17040cf85150396138c060423b8826105c2088aea844b0f045664223844611d41b28aca84472a0423a8ad484431f943c782970f8907fe0ff8cc6841b017c218884c83cf079c19e83450e95079e42983410e51000e10683790a0a00ac00180b503cd087627384e903a5083e26384c51559079603680b503c9043e02e803f0ff5033653a8ae7155e294c57a84cb07e60332030c2cd166a16ac2348b9c809f013c0cf81cb00c201ec44682cd166a24940878b9c840f03a422841fd8812330c20241f7845a13a440b41f380262352090c029003204820f8c1bd038600b20f7c0cb14a907ae3ef890d064222820f4c4470b150766244887883ab122c42341d3821a04640164183975e060a0e8c5bb0661040e13f8102839f039424c41bb80820eaa007c0e9001d06e6104888a835b10c443141a983e220c20d2c5450d79067658d8ccd0811065629982408317168466e4187830e0f141e083bd1421061e0c383cb078e284a0c3cad9079a283a0c1cb0900a505fe15b837482fb045409f417b8fb622920bcc39f074a012420441778e761a843cf832710c1018e031817711720c8c46f4177862a0c64489417582ea25842ab896282eb154c2aa895e81830304168416f8aa61b04641416d8a8614f4144856a82a71f042b940d187a20344297414f807a04d20a1c50d172d04be5338a99148a29e455c8abb07de0492095c18d02d210dc0a484c080171074005412787e60fc456741238ede04765b58c82820708240f341018732192a07fc2cd101612ca07dc0f5029d03ce1af843c81db151c65440e389d2009a06dc549045e098a051c11d0145036609782d514bd03561ce846e81830bb45ea40ad859a045c17740a7823a0bba052c54f04c9028e0e282f0802300445258a450476291a03ac3d118661252039c4d30269017e2a4822f0a85016641c839b00ab00b42748235004f0f7c5e7402181c6025a00dc54f0b9500460088ac104862ad2008c249047e2aca007c2830afa0b0a006c0db17a5002e1bd8c50801315942b584310a8500161fe81ac80030004497400380da31040794001946204e4000818b000228a45d98005143a28cc0018a2303f61adc004400397621a9a000c003000204c450d805d024628bc0ba800b145a109c1aa836b030e288a005c00b14462ec41e38a268017002c0d282911436030421c800300020f04514836b0246065451784d50c0a)) (q (ReplayFast.packedGroup 6 0xc1e245889a860b122c434430389160a5443a871a852b0d1c14a42a18916225a14ac3450fe109de463831903fb122c3ff41ef91ca07ba0b6c75306460a82024c2850092036a05ac3df01da05b405a842b03f908864038327063e22aa0a7c277044103fe0a780fe84ef09dc4898277052903061ec80c0809707040254193832631ba180c8e312220f4448242ff8636236a14ac29510210bee18f874685e302cc23642ef926e0e6448c42ed845e03ea099c13306110b9e142804501b50b760098025074a20a215ec54716790ad615a8811056a0af216cc33312420d6216bc42711310b4e074838b0ee60b0a168c91106821e22149cc57176e160a141c6e9134d07063bc81c0816b02d405b856a84270a0c1614187830e084c15d41c1965a0704146892905260cfc15ec3410e450aee15d8ae307822b6a15dc3c7077a2bba12fc553127d026604c825e856f0adc49d8393072e246a15bc395072e245215ac347099d0ace1ee8bce855b08fc3ad42a98a8a157c43b42a7815e02ec160429b8a7e150403e8060852f01341d2428d851a31b458e428d808e08aa126c24d0ed5081e213820683f307e455e42818aa6054a089c115052d04162da85b711f5040614d8101116e04141a08744820b040414d88cb0db611f4461410184a20a04080825105520a6c156827b051a0a9c23e88ac8203094414d810111660cfc153880082030a6c12882a9022609ec14682a7181a22b4454810508aa0402089c1130e3d0ab6054801c85532cb4128c29b09060942153c3410ef2070412b428d91560d043a0427b851a09ea151c65f0c9213ac2c8846685370c7414d429386820cfc149847d0e310a86244848310d90a7e2418762853b154c52b42818502097214dc29d05360a7c23e828104e50a7e18f82810f6d0a76596829a81f70ce449080fa85370c6415d429782d6023c6078bf7190e11c2149c341067e1c5a146c341067e1c42055c63501550a2622387fc83ff00cc0ff428788ba1fba07fc5af01fd034e06988c080b32a4c02c42858a92209a133c26710e1000e00186ee824f1bdc093428183822cb413fc753067e1eb213dc73d068e1fe213cc489090622fa136c5530e39077618f826c835f07740d7426f8aa60742136c89f109d08ae1b88189934e062409e41af845606ba135c72f068a0cf43ab40df829609ac25185a901bd09ae0a584a484d30984383833f0e01099e13383190ecd099e45a83231095099619188ac84c7153c59e4037822a00da112c22509ad09861a383410f19094645683231085092624184891245091601e816a83f702cc0fd4241895222420c5c133031508fe1208464847716b408a847109ae32c4112c6f102d5088e1918882843b083c236846b073604b2107c45d016604b41ce8470840b13942d284e303f704b423641f1991a23fa0f4c2d910490796369888083c71cdc39941d386820d1442e40c7859a2cd406382ea83971d3418c85be837f0f8402f40ab859e028c6018147015506ee2af8c0a8373152c0f441a798d603320cfc5610ac603020cbc2b7054a03020c9c65d0cae1e120c8c11b180d063e08d8b3482e30a7c15680c082bf051409241598e1e0a020a7c70f04c9050e387821c825f1c3c0f8412d8e1e074a07fc70f01fd04a63878b5e800f1c3c00341278e1e1caa092c70f0541043e38786f881fb1c3c3f440f78e1e0d4a078c70f031d03be387844c81bb1c3c16b40cf8e1e0b72066c70f183d03263878bc2818f1c3c0df40c18e1e031a016c70f005902ce387845e815b1dec63740ab80c22132054c113181d02962d78bba8143153c04a8262810f0e6c1ce8054810b16b461140838e1e22140a68c0107be151419781430a822f04225808708110206117824500bd01663878059073a20e2013c027065e2212013c54707be009c2a084e116a901be60085a500dd01c60d8810505e101be1ef8027065e128a02ac70f074622140a6805480c31c3c286405d873611aa02dc1970142064a02bc0950149013e2a68c0480830e3c24e87f2807f046c1788c2905a60dd458b8b35026a1e941b8403997ea14a201bc16702d630e40a7400389de207c23e88188003000458783b1018a02dc28880030b1208240e785830aba156c15e40018762000421984270186078401b80390266324426a846f0e1100e6213800103ba10cc05e850b0a2604e408784d5108900060208001008e06e2000c03900820c040f1850b0a260034001803f05de000201fc03f009e01b42d6837501ce135c4e289e706d616c2000c0410072027c01b8003001a2c3c181851105e6016c0008057153e29ac53f8ac91636049c092405b963604ba02bc1fb00b6015c5468a91150e2c6c1f98571080e1f1a02dc1fb14ca2ac413c82e70f41015e02b824903f601bc1b58171010229cc53b841701b900065258001147e291451a836b02e207ec1944039801a01041d880b700da02b401f8433161e00dc04f800306de135401c820f0119013e01f8935021d01061d880c5016e19aa01cc653019900de1bf804300ba00dc39a803903c2078c03680af025a00b201cc04306fe00dc39a82a70762030c09880fd1922016a01bc73500860dfc02e83a516e602f405b806d03ba074c09c400d8082067c10284cd00da079405a879d001a1704057805d04a20b341c480c0801b0814020806d001a) (q (ReplayFast.packedGroup 6 0x1660e0823e80af063c002c16d003e02740488057003e04545fb817d043a11c42d2806b02d6001400e8235179d015e00f827f003e015c0e0819102361ed42384057803e014c00a805302be11ac2388c250b52117409681a101f5014e08a824502f9007e00f828d003e2cdc0498b2d003f011c00f4025813e01b4021840c803f0244044801f02da00943408058804b015c037401f81220ca4012801f055e06e4029823b19620e7c4e289f513ce0dac043405382da0ca400f8025055e06e400a81c3037a15342c584450b0a02142b687e70176086c0ef813305e100960448091004a014624186cf0dc90096012816d00a6070c0284053803e01740fd80dd03b606f40fb821704320a44029839109060c24641865f0cea33840f8405388d6062c2384025802a06f40e1805300d2009405780bd03e60ee4227818680d302cc17881fb08d6043407e838500be0412028c06900a1007e045804f003d024e3a9834109120a7a01cc24b0349007e00f8039003e024624183e6811714a400fcc75003e0704044c11302d9021e1cb839511c1007e63a81c1003e05b2037c1c102d9007e00f826300ad016602e81e10b8207a42d68205025e0b54037820f0b55015e3408015038606f40f085c103d216b409780b307f501460498119073a014200fc01f0a45014e0e080150362268c352826b08fa0bdc1ae82228097151c204840d009605aa026c0950a8e028402b8c0f02d208a4116873901ea0b1420480b10819009e14680098042069c0048021039604543648b31011230e4047813518ea01b2004c021034e0084004803703950026010809105c2069c0488021022a1b2402a828702ca059c04580530a8e021c013814500c201641978351009a0022048c021034e072a043c1470212059a029c053004101663858c4d046a00b2026c19f009901560888090809b151c626853d04660302025c04d07ba0e92024c23101ed009e093810e80430084013810102860944013c28d00920c6401381fc8093231c013c28d004e03ac2d98049063205ec26884d7023e12a421c81810db20332024c4830dc60332013c0eb057a0a3415981c10396070401380eb023e012418c817b03b208f463a84890fd5012606684890dc1009e0e081cb01d628dc066402181d6009c080804b016a2a4c22d8049110a0154043814d0232008402c404b8202100c31a8b1d181a012c08b804901c6072205ac027038204040758a3700920272013c28d004e2a4c05a80cd03a902d60758027057a116c54982e1038202d406a831902f63094183839118f6090409140d581d6009c549845b118e02d60bf83d7014b03dc1b84027816a0294013828d03ba0a0429a831901a9009e07580b5014a151c2e283710b36009a052c0eb0a9602942e28761023e121c18640d58f6205ea05ac0b51676070413c831902f614d40ec40b581d62cec1ef80df0a8e28dc2e281bb02fe166405a819f01d90156143845b1822035402a41cd845e0b62093c235024d021e22d8087164906ee2a78a370b8a16742cc81ba80930f7c02f80810b4a01220ddc22f17e2083462280f681d703ac0e08015037604040e681c50a920b3c5f88c03045e303407a82d9051e0a6a0e6c25704f60c7c13041bb851a03aa0a1cc0d00960b3c07d40eb828603ac18c83450e7d050e075883f01d60c1407586c5019903ae0a1832301d6050a0afc6fb0399050e188815f068a1b0c00a840302020c4c0e181bd09120bd417880b30286043423580fd00bd057e1888345002a057c0bd81bb036231bc32f8675053a0c0c5fa8306837700540d88c6f0cbe16cc1368285019a0dd442f81dc82bf0c441a2815f052a07542a4815f054e00540d8839509e20a84331865f09c206ec323867503ce0c1a14ac48b05290a9e18180150362136c32f867509160a9c5fa889a82bf00540af8331050a071a0afc15f09120b8c63a879486230c7418c873d06320c943828c7506210c763938725063e1c0c142848b0e610b9e1e78c7885b711f43e640e780320cea00ac01517aa039c19e834109061cb2073c0e70906088e42b83450e9d005658e80e70202027400a822284cb0b6c18c826485b7215c18e884281cf011c14680e703aa122c16d80e7068a1dc216dc0e7038207f20ddc5450a4206ea073c04701cd0ace159832506321ea423e87a6856712243ba41af86e61b1a073c1af09ae134421480e705050a1663a81c10d320332140c53502f5039e073844e835f2fd458e8b3b05020b8a0afc325063e1224420406f89ca01ba0acc4e70565017622e805c810716a40ac406f85b606ba024c083004f009c03740118a520042018c549192e036c4158077011e057c07b820d0b4e01840a38c02802b08bc142804905ce005400c8c110676169c0188c028677017c10683e2866316b431d415f845e020419b88550862057a153c55514ad0a0626b85ad019a0dd42bf82a683cf295c1fa855110b10416082875903ce09ac352843f0aae137c24182810d9a21cc1ae84a9079e0f445fd88f4865323dc19181fc86430c84193869a86431b0c19286b486131aac0bd42238912268a082c5b70b6a088c082423f8b2a0c9c11f41dd83ba0c22188c34506861c42171c48905c50c362b3875f0f3507560ea832506322bf20eac809063e0752184c7b306321e8214ac2950e610b8e17183450dfd) (ReplayFast.packedGroup 6 0x2cb4025831f0636206a025c04b03da0b7c02e828d0ef20372057c1ed015e012c18b831f01d611ec43d40eb83da0014075804b062e07b4057847f01f9012e0f680af03da0014004847f08f6012c46280eb89a2046426b40df800a0c9418c87aa81671f6400280eb11a102c608280f501bd02be05980b1015d02ce00280b30f51042e02a8397016903e60e085210572020a067c20d00931524117804881930b3c06440bb800a009c05d81c1021502ee002802701f21204050407b80f601f405d80bd18e101560098054809b1b7c010804c805b00b406787ec8113208c0138820807f022401f808509a2135c06680b915262e2208cc283167e11c408c8b128113022412441098382042208dc88106320014464403f807e001413b403f8382046c01f810a82370704156800505f5045e15588328223035400280270105043e4008027100902ce00280b311990436015870b0dd902ae2a880aa80e3197c151807109e1042e0028afa81bb001406e4109800a09ca048c0050d3d00260048090820b13b445340ff800a065206fc7e501be1f0c0028af881bf0a3406f87e481e7001407940fd8ffe227207dc55302f503e6002802701e503d6002831711bd01de489806305be070403b87e481df25ec076c9fb077e27d2075c317112501de18d805d800a21443bc874900ee001402e40e3833e216a06fc00503b9018e002806281bb008412e404b913a012c3ee4009800a00240d740db800a0bd40e0822081b311ec05040d581aa001413380d903821f8206cc0d501b2243a06ac0d501b6001446d8c75062e1f8206dc8370686035206cc00505fd035614688a2819307345f8828f0155031e002825c818316ec2a983e8816b001417a40b3864a210a058c317063e2222057c7d506321e5a050c00504ca22243b688cc80e701cc05080af06e102860588073042a028415582bb016600f4364839e816701cc10a80b1034e02cc501818281670ae405081a7078202cc0c140a188660dc40c680a080e70dc40c6800500e604f2059c8ed13f502c61b88c6b019102be41e812a814331ac0cb4073977201ca04ec48d0971025648e8a63123d024e0e389d1011f06d404781b3036e1fda047c7df036620d2035c06b02c1023622c84b117b5022e00281a281130014043c027020102160028100810700141334077868222ea02fcc030b4e017a037c4dd160a1c843284069872a295c33b84f080bb0a34428405996362edc39a8404809f0454238404b862e235a023c4ff18ad007e12c82be802319c428f400580222cdc00880470382001459a811b003e012c19388f908fa23aa025c0050f0e0d04486401f8fa60b6c3ef401180220014023801f03d5004e241804a8023013c008800518ea012c089805908fa004a02cc00518ea015636b88a0809f00140088c75009b1b7c0e981e2809707944a2403981ca0d5a00fc1ab064e0c9442e40138ea223aa008c005008e1e02006c0fd08110016009863500262cdc02e82cd0b5e001400685c100b22cd4063810b022e2f5401584e3036203fc14680110a9a00e41fd80fb01b2020c10f824d044e0cd407785870aa2064c16840118022004c0068059051a2cdc0028b350236042c08b80c7005603fc5ea85c1059a16bc00f805501f60ba4125824d0a520adc5648adf06ce0c0200fcb37166a046c0858117018e00ac07f8bd50b820b342d780fb05d2092c1298bde801b004c02c804f000a004c008801f009a01640348b370aca05d4292805b00de00346328a150402012a037c56502ea2af40fc81f5142a2c5c0254069966a031c59b82cd00a901760098b3502361c2202ac4e700a9016e3e283410e19016600f800500262cdc15a4055837e0bb2025c565009501365ea8012809705d4569401f851a004e002805d0022004c037801f022621ec1cb805910ca012c02a839f06d226f4658404b90ca21ec1cb8529114e1104025839f06d22aa2025c095009619d432f84f1190606c4026817a809715d42bb85530872012c0bd405980ba00140378013003e044c43d839702a2004426182f306b60dc45fa832b069214a4453862b111218242dd805b00b2271431d817a80bb004c00f804700d208ec002801100b901562a6823b012a111c02a8927051101a600f8011008e0014034811300bb017407c4069836e071c0344013808e01dc0378011011a001400f82d510ca22240098177010a11e443d4085822a0d745bb869108e2197c3be401398062fc40a081490692004a03bc011008e023400f807702ee021c04286a2810f19741728c6e810b0b540088005160619345bb8349066a14740a084930df901de00f8047002201bc00282d518062fc40a0814906921bf435486a2803f011c00f406f800a011c32c406b99aa1d52034c2bf029e14a455a402389ce051c030812f011e036a008c047000a07040088023000a017423d888880bb0cf44074059823a309a02bc2d517e1014658d819d0815008e479833d10f5004602380050022070408986de803f001436f401391121aa4449401183821964002c005017602bc03b801300f6008c00f80510392015c5ea805918d600540aa82c10021015e02b800500f21dda02cc6af064a1ae202bc01f000a004c011805103920c840c8805880a3001403c8777000a07040284005808e015c3a9801f000a070459b832704d1)))) (q (q (ReplayFast.packedGroup 6 0x24007867f12f600645d440098002001c62b852713f625ec04f800d0afa10ac5884001800e16bc00080110a4e25ec50580e500da005c00c8103076a276c4fd84f500120352008c0070022082c00a4011800216642e18011042a009458d82930a7a00ac09e402580220854000800b0b5e27ec50589db09ea020c08881168023000400385990b860044015853d163604b44bd80f90a45004600080070b860354008805902590006003800b0b2e170c2798001004a07b4108820b042a148406e887d12fa25ac4b68b1b033232644bb86110c3a05cc4b7802b00220144496824f080a0434587402b800a002c2d78101010e0aac09140258002003e00385af11ce14a401781c700e616bc0e380e50072027c012800e803b00140e74001800e16642cb851702ba0074000897a8023001c2d68010800303940368019000100760038015841225ea008c39f056e25ca003c0070b860054028892d163600740088485080a109c0b8859d049e248200ec0070b862c6c00a8051125a1014587807f002216bc3218034802b16b41cf8007002a2f7447840158b5a0e7c003801d05ae005200ec011000e2c6c2e185af005e0ae414981a5010a1962008c0070022333447380448023001c58d85c30022023c0284011802216b41cf80158266280a008c5af0021003e00781350275003e00585ad1026122440a4007801e001c1e689f8800f003c00385af0786280c008c529005e071c020400f800e239c0258010800f002c24281ed0022084410583c5139a275c00a85810a4623b42798007112a0fb44df81ef03fe003c4c685d5049e2d3c0cd89de802b07b40088211078a273410589d7033216bc0028033001616b42e189f9196a035c1cf8bab00ce0fb42ea85d703de17bc5a785cf131a06a401d83a113d2267c0bc87a50242058c4d58b8313690046032800b0b5a03b41cf83ed0de610040f78992801716642cb85ad0b5e08e40058643038e2c5c09b8211040619fc1da80ee801708e4008801503da00ac00e800f161e2c6c6668bb7003213cc01a896512d625cc4bb8c1707da25ec105804712da25f40868c9912de002c3084035801e333401a803d008b0f2c4fa403d976e13cc5878019084e03a42e1820b0b02011c5ee8207021a014404b8151098603a40f68485008a022c1528371032e2f440c2803c8117167416940458b3a034c1ad82d2806b00d401989ca807b26ec4dc811d134a075c4d8400f803a03a4242803d0b0223b4007842b014900f64c986f101dd007610a801d132627ec3788106803b082410a80e9090a16642cb8427176e007428b402b802a00f40158215140500ae01e8011002a00ac11c804512f20f144fc403d802a08e4008802b007a16bc002822b09ae0a0c4e180f2808b03842e18b1b125a101404d8045027d00f62e1803d01162c6c047c92d0809022e10a83c113f5010e1d68082805716b42e1898f0056262c1cf8051081226341c083c3074a010c4b2402b8792264c10a8964802b004400a802b01162ec404f898b078e263a045c239002a01042d78073826a25aa020c5af079a023a015ca031326027c379897b125a04ca00ac23911ce0052008c011090a16b42d7808b019a1c2200ac5af0012024a008c015047201cc03f80b7005627ec0208391002100ae13e84850b8601445878b1b0ce22edc0158895034a08da008c27d0b86082c2c0852300222254028840b035a23b205bc07300fe16b42e180b7140627ec028839f078e27d205bc0730416085405b88f112f20f1c4b940b780fe16b42e1839f07da01442048975139a275c1c080cb16c60a5c2eb899f0bc232e44df407383da09f403f85ad0b860ea4039806501960efc1e180410de627cc4e7820b073e27642048b63070217541d28b4f002e1aec062404184fa121407480b7008227d2039c3a900fe01cc0618041020f0ef44fa40c381d209f424280b78b020b0c47689eb000d01ce1d4827d0b5a170c006821512f20eec4b9839f08120e0414b83a512ce005c0838237075a14e407c88ec801b16b42e18a0312f60eec4fa839f17561ac4021800c808303a413e84850b3216b42e1839f0d620fe411b853d016e0076052800e802b01fc00e8014807f036405a401d807e16bc4018005007e01042d68bab047216742d7801d061e24840988138803b16b400e839e808316b41cf82390b5e056414b816b00d500fe00285ad073e08e42d7803f02b20a5c0b580210081005603f85c3025200540288143025d005603f82390b3216b42e185af0b360adc1de8015025e2c6c2a180c3000a040404380730236127c0b4837102820d2435486f4818716b406182b682870ef4094412f939a090c4ef41299396090c4ee40c593b204bc64c8a04818716bc00440b7818602dc06285990b86001c094408f8012023c4e740258b86009205ec5af04b500462d685c301d2004405e82dd089d00462cc8597000e0042049c5af012504f62b28175141504a6094853c826b00240474133879227d2097c9d9140a13d44fc412d92da25d427a897c814f0714053412b8aa619a434983a680930124270820c824f012c3ef4123965e043a08fcc75001101ce0398374817302e405e84be823b09c413a8a9a82331a542e9824681eb070405a40eb816a070402587b681bb16643c140af89c20aa202ec82f01a9012e057828d015e) (ReplayFast.packedGroup 6 0x5040058017034e00840078bf1066600ac10f822709ba001c00d81c10152005433686670caa19d458280850112024c2ba401b80421374009806d028a050400581a711fa005c01980b5067a020c068849701160f3c078801a800f00ac22b80eb007e001c3c886670cea091c07a8040801f003c005401d812600f200ac53118e6024a009c1690016004c007c2cf001d004e005833904a60bac007c0250065002e00c80170042000401584dd001e01b4005877707ca004c1a4801500fe01cc25480b908a616a403480670b9a0ce4016821f014e1a7401982cb00750056009800f00da002c221807d01ee10bc01787088027002c007806d0dee0cd42d480988017003c03680150016004c19b400b8002003c036800b002709540b4400b869200ac03683390b52168c2d382d500e6002c1e783db012a2d2c05f828b0a3e02f2007c013001e0074117805f18060cdc03e85a7059e005c0678062803b005c010802b0032003c009805d01120f4400e805905aa0ce410f8bed0cda1954046401d81120f4401084dd0072164c1648c79066a19541a486971059003e00c8013001e00ac00e80870922028200ec02b004213742c7808f0b1e15bc22c85bb00a21a44333867d02b61b2a007c56f002615241178c0300f60cdc00785a7059e0b5406780330d3e00a400e401380f2050400b801300ba007c02580610556006404380310056008c067836c806302cc03a401f802e004c02e8141013e0034018803303820b3c0308299006a2cf45fc809d016614a400f8ad0806b00840e08061010e02ec38a845700e201bc33a802b0156091a018c0910027005c0a08021000a00d401980310056137400c802b00260b2c01c858f0aa61124047403981120f4402b80a4806300d40198005095a05140a08549045e00c40408855079e15445fe8655067a1a5c2e485b90b7a02f40328231007100c600b8019006a00cc19e80310186022a018c34900f200840188049019e06c405e802305ee02c201ac005002e051c0a08079059e028c05780c9006a2fc2057c00d0056004c06286910c9e124c057808e818b12b45a6876f051a026a061c0630002163c01540af87a22ff418580a08133110c039800b085e05a407b877f066d020e2a98082812b0ce419b818d058d0216044808b0532015203fc06d00fd01360268c750382069c035404d8096069c0428345051a0132049c5530111020e0828063068a069c041408d80ba2bfc052400b8942002a03fc4a3001501ce252800a80db0524005406988c2002a033c4630015015e2dd808c8093241c0244039920e038a011c079004500ce02b8033001a024a019c3ed0072024c01080bd0aaa00ca01cc0930ade0084019855110b600e202bc017020900ce21f887f14ae19cc581839502de00ac03481b109b2019c1f680af00ae01fc2a4822f192e0834018803301ce026202bc3490696015c0394067887e21fc2c6815280a3022425781d104de02542a8885b005501160258084804f009c028403d81160d2c04b402b800a019c01e806d00960c5402281c102f5004e009802a800f004c003402580260092013c013004d00860098020801f004c00740b1802602c203bc01300ed02f600980d4812b004c04a406b802601aa02dc01300b502ee00982ee816f004c32c40b380260fda057c0130db9029600989488143004c4a1409f8026242a04dc0131225025e00988bc8127004c435408f8026245a045c01311c50226009891e810f004c48c408580261c32041c0130f1501fe009886480e7004c428406d80262442033c01311b9019600988ba80c3004c3ee405d8026256a02cc01311bd015600987c880a3004c3fb404f80261e3a026c0130f45011e00987c4808b004c3f1404380261d22020c0130f9d00fe009893e807b004c01e81a712b211fc4a3403d802600f425a817a807b004c0e0804b0fc500ee00988dd0aa6237a01cc0fb020900d603080ce80670ac409280f702960cda009c005002500be667800a8057237c46e858f117900960d3802505be00ac08980b480570b7c06c4027800a055a012c1a70c8900860108835004a200a010c021004e2432014c45903a2112434881410c9e0b9c02f4027809631d43ef40258382049a010c35b018e070402a401d82120282000c0010c7500660008182802f0004658401580021712009c013002a122406d40138026008408a80130176008402781130449004e00a80130382031a00ac015002e0d0c18c810e802f0a3408f4015851a009c36a848b019a03f2008c1190695002e00580050022005401388ce802b00540e08005004e0cb200ac04b01be0a343cc40118096001400580ff03821eea005c00b002203fc63a80b28023002c406400f8aa2155402e400d80022c22005c1c100961f62000c5ad0b5e000401f4009800a0132003c25f127900061ba80010012001c1058764800f0024003801d12f50026000800b0b5e00240068c57001e27ec0028011055602241d68111106500462d780430141003e000857b0a45003600480070016003410a896d000a003c155810f05f206244b8400f8b5a16bc01f400d801216642cb85ad0b5e146c33f89db00520dfc4fa800d001e0aac085400f800a001c4bd80e50002002c109810f05fa0dc43d289ae801b00140058597005e0ae405781010179002600385990b2e)) (q (ReplayFast.packedGroup 3 0x1de43a6400d8032002e0038779009a02da001c003000e002c0e080268007069c0068007000500360038005003200da005c0070096013a003c01b0026002c0d38007065e0d240368145002e0084002871318ee00341f2800f07a2154c6138b470d59003e26e801d012e023c04580930d26004422c87bd00aa0704019400d8026001c00b834900da050435480a4800f001c006845317ed003600581a7002601b40a080170042003c19982c905aa0f94006801500370004015401589ba19843288693160a0072007c01300da050400b8021043e08bc01584dd001a005433686650caa1a54582808f01820222003c01300da) (q (ReplayFast.packedGroup 2 0x161468001800a000401980b680030004001c003001d00160e0804b008e000419f804e8003005c00080770056001c00280090382154c02d800d06820044021400d8042001c00482cf0056003432d80ac801b026c0068064801f0b7c035400d8b7a04aa005c06b0007000c1a1800d0016001c029400b8016) (ReplayFast.packedGroup 0 0x14005800100060a3401940038002000c63a8007068a0112003c0070005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19652 : (runProg 6 (evenMask 217) (s19652,get4 s19652 0) p19652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h107 h110 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19652 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5216 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z987 28),Z6678,(R u28 Z987 28),(R u28 Z987 28)⟩,Z1963,Z3447⟩,⟨⟨Z268,(R (R Z5384 u107 107) u114 114),Z268,Z268⟩,⟨(R u71 Z1163 71),Z7260,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u44 Z2248 44),Z3840⟩,⟨⟨(R u65 Z431 65),(R (R Z5623 u107 107) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1378,Z2646,Z4904⟩,⟨⟨(R u7 Z725 7),Z6034,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1692 65),Z2923,Z5039⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5279 u107 107) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u29 29),Z6889,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u7 Z1996 7),Z3545⟩,⟨⟨(R u7 Z304 7),(R (R Z5406 u114 114) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z7458 u80 80),Z1210,Z1210⟩,(R (R Z2344 u110 110) u125 125),(R Z4086 u107 107)⟩,⟨⟨Z491,(R Z5754 u107 107),Z491,Z491⟩,(R u28 Z1405 28),Z2699,Z4933⟩,⟨⟨(R u65 Z843 65),Z6150,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1760 u100 100),(R u121 Z2956 121),Z5085⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5317,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 Z1081 30),Z6951,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2058,Z3668⟩,⟨⟨(R u71 Z330 71),Z5466,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1231,(R Z7641 u52 52),Z1231,Z1231⟩,(R (R Z2453 u107 107) u127 127),Z4254⟩,⟨⟨Z599,(R Z5792 u107 107),Z599,Z599⟩,(R u62 (R u30 Z1516 30) 62),(R Z2769 u125 125),Z4956⟩,⟨⟨Z901,(R Z6330 u80 80),Z901,Z901⟩,(R u44 (R u36 Z1823 36) 44),(R u121 Z3059 121),Z5123⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5348,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R Z7077 u80 80),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2126 121),Z3778⟩,⟨⟨(R u71 Z363 71),Z5598,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 (R u28 Z1289 28) 30),Z7809,(R u30 (R u28 Z1289 28) 30),(R u30 (R u28 Z1289 28) 30)⟩,(R u121 Z2544 121),Z4332⟩,⟨⟨(R u30 Z666 30),(R Z5866 u124 124),(R u30 Z666 30),(R u30 Z666 30)⟩,(R u28 Z1611 28),Z2863,(R Z5010 u124 124)⟩,⟨⟨Z952,Z6474,Z952,Z952⟩,Z1914,Z3373,(R Z5185 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5238 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1002,Z6706,Z1002,Z1002⟩,(R Z1974 u110 110),Z3471⟩,⟨⟨Z287,(R (R Z5388 u107 107) u124 124),Z287,Z287⟩,⟨(R u71 Z1171 71),Z7273,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u44 (R u36 Z2256 36) 44),Z3868⟩,⟨⟨(R u76 Z467 76),Z5634,(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1388 u92 92),Z2652,Z4911⟩,⟨⟨(R u71 Z748 71),Z6066,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u65 Z1700 65),(R Z2929 u128 128),(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5290 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1053,Z6894,Z1053,Z1053⟩,(R u71 Z2012 71),Z3581⟩,⟨⟨(R u7 Z314 7),Z5432,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1217,(R (R Z7466 u52 52) u80 80),Z1217,Z1217⟩,Z2401,Z4106⟩,⟨⟨(R Z518 u12 12),(R Z5762 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u28 (R Z1415 u12 12) 28),(R (R (R Z2718 u100 100) u114 114) u124 124),Z4941⟩,⟨⟨(R u65 Z853 65),Z6202,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1765,(R u121 Z2963 121),(R Z5093 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5321 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z6983,Z1088,Z1088⟩,Z2071,Z3708⟩,⟨⟨Z334,(R (R Z5475 u107 107) u114 114),Z334,Z334⟩,⟨Z1235,(R Z7710 u52 52),Z1235,Z1235⟩,Z2463,Z4274⟩,⟨⟨(R u93 Z635 93),(R (R Z5814 u107 107) u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1553,(R u126 Z2807 126),(R Z4964 u124 124)⟩,⟨⟨(R Z913 u114 114),Z6358,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u36 Z1831 36),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5146 u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5366,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1132 7),Z7119,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2171,Z3805⟩,⟨⟨(R u71 Z370 71),Z5610,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1322,Z7818,Z1322,Z1322⟩,(R u121 Z2551 121),(R Z4567 u114 114)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5970 u80 80),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R u30 (R u28 Z1618 28) 30),(R Z2875 u127 127),(R Z5015 u114 114)⟩,⟨⟨Z968,Z6574,Z968,Z968⟩,Z1922,Z3386,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5245 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,Z6858,Z1009,Z1009⟩,(R u7 Z1981 7),Z3500⟩,⟨⟨Z291,Z5394,Z291,Z291⟩,⟨Z1182,(R Z7292 u52 52),Z1182,Z1182⟩,(R (R Z2316 u46 46) u61 61),Z3882⟩,⟨⟨(R u76 Z477 76),(R Z5648 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,(R Z1392 u92 92),Z2658,Z4922⟩,⟨⟨(R Z780 u12 12),Z6090,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1712,(R u57 Z2945 57),Z5073⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5296 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1060 93),(R Z6899 u52 52),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u71 Z2019 71),Z3611⟩,⟨⟨(R u71 Z319 71),Z5436,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R (R Z7488 u52 52) u80 80),Z1222,Z1222⟩,(R u63 Z2413 63),Z4128⟩,⟨⟨(R Z545 u107 107),(R Z5768 u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u93 Z1490 93),(R (R Z2741 u54 54) u61 61),Z4945⟩,⟨⟨Z864,(R Z6234 u80 80),Z864,Z864⟩,(R (R Z1813 u100 100) u107 107),Z3018,Z5098⟩⟩,⟨⟨⟨Z87,(R Z5325 u124 124),Z87,Z87⟩,⟨Z1106,Z7021,Z1106,Z1106⟩,(R Z2081 u100 100),Z3737⟩,⟨⟨(R u7 Z338 7),(R Z5486 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z7730 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R (R Z2503 u80 80) u108 108) u110 110) u128 128),Z4286⟩,⟨⟨Z652,(R Z5835 u124 124),Z652,Z652⟩,(R u93 Z1581 93),Z2825,Z4983⟩,⟨⟨Z938,(R Z6394 u52 52),Z938,Z938⟩,Z1879,Z3326,(R Z5158 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5375,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z7164,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2188 u108 108) u110 110),Z3824⟩,⟨⟨(R u1 Z398 1),Z5614,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z7826,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4582 u124 124)⟩,⟨⟨(R u7 Z710 7),Z5994,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z2888,(R Z5022 u107 107)⟩,⟨⟨(R u28 Z972 28),Z6606,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1931,Z3424,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5270,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1020 u92 92),Z6885,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u7 Z1990 7),Z3506⟩,⟨⟨Z295,Z5399,Z295,Z295⟩,⟨Z1200,(R (R Z7409 u52 52) u80 80),Z1200,Z1200⟩,Z2332,Z4056⟩,⟨⟨(R u76 Z481 76),(R Z5736 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u28 Z1398 28),Z2662,(R Z4928 u107 107)⟩,⟨⟨(R u1 Z814 1),Z6118,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1729,(R u121 Z2951 121),Z5080⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5308 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z6934 u80 80),Z1076,Z1076⟩,Z2030,Z3647⟩,⟨⟨(R u71 Z324 71),Z5440,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1226,(R Z7555 u52 52),Z1226,Z1226⟩,(R (R Z2448 u107 107) u127 127),Z4192⟩,⟨⟨(R (R (R (R u76 Z595 76) u80 80) u92 92) u108 108),(R Z5776 u114 114),(R (R (R (R u76 Z595 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z595 76) u80 80) u92 92) u108 108)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2761,Z4949⟩,⟨⟨Z882,(R Z6298 u80 80),Z882,Z882⟩,(R Z1817 u107 107),(R u63 (R u57 Z3029 57) 63),(R Z5118 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5344,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R Z7071 u80 80),Z1115,Z1115⟩,(R u57 Z2095 57),Z3759⟩,⟨⟨(R u7 Z342 7),(R (R Z5497 u114 114) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z7798,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2507,Z4304⟩,⟨⟨Z657,(R Z5848 u124 124),Z657,Z657⟩,(R Z1604 u127 127),Z2838,Z4987⟩,⟨⟨Z943,Z6430,Z943,Z943⟩,Z1900,Z3353,(R Z5170 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5379,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z7213 u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u44 Z2243 44),Z3829⟩,⟨⟨(R u65 Z422 65),(R (R Z5619 u107 107) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u28 Z1346 28),Z2642,(R Z4667 u124 124)⟩,⟨⟨(R u7 Z719 7),Z6010,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u1 Z1663 1),Z2910,Z5033⟩,⟨⟨(R u28 Z978 28),Z6634,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1951,Z3430,Z5209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5218,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z997,(R Z6682 u52 52),Z997,Z997⟩,Z1966,Z3449⟩,⟨⟨Z269,(R Z5385 u107 107),Z269,Z269⟩,⟨(R u71 Z1165 71),Z7265,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u44 (R u36 Z2250 36) 44),Z3854⟩,⟨⟨Z436,Z5625,Z436,Z436⟩,Z1384,Z2647,Z4905⟩,⟨⟨(R u71 Z742 71),Z6038,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u65 Z1694 65),(R Z2925 u128 128),(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5283 u107 107) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z6890,Z1046,Z1046⟩,(R u7 Z1997 7),Z3546⟩,⟨⟨(R u7 Z305 7),(R Z5410 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1212,(R Z7461 u80 80),Z1212,Z1212⟩,(R (R Z2345 u110 110) u125 125),Z4094⟩,⟨⟨Z493,(R (R Z5755 u107 107) u114 114),Z493,Z493⟩,(R u28 Z1407 28),(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z4935 u124 124)⟩,⟨⟨(R u65 Z845 65),Z6158,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1761 u100 100) u114 114),(R u121 Z2957 121),(R Z5086 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5318 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z6952,Z1082,Z1082⟩,Z2059,Z3670⟩,⟨⟨(R u71 Z331 71),Z5469,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,Z7672,Z1232,Z1232⟩,Z2454,Z4264⟩,⟨⟨(R Z625 u29 29),(R (R Z5800 u107 107) u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u62 (R u30 Z1518 30) 62),(R Z2770 u125 125),(R Z4960 u114 114)⟩,⟨⟨Z902,(R Z6338 u80 80),Z902,Z902⟩,(R u36 Z1825 36),(R u126 Z3204 126),Z5124⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5349,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),(R Z7079 u80 80),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 Z2128 121),Z3782⟩,⟨⟨(R u71 Z364 71),(R Z5606 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1293 30),(R Z7810 u52 52),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u121 Z2547 121),(R Z4336 u107 107)⟩,⟨⟨Z683,(R Z5869 u124 124),Z683,Z683⟩,(R u28 Z1612 28),Z2864,(R Z5012 u107 107)⟩,⟨⟨Z958,(R Z6486 u52 52),Z958,Z958⟩,Z1919,Z3375,(R Z5188 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5240,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1003,(R Z6710 u52 52),Z1003,Z1003⟩,(R Z1975 u110 110),Z3472⟩,⟨⟨Z288,Z5390,Z288,Z288⟩,⟨(R u71 Z1172 71),Z7277,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u44 (R u36 Z2259 36) 44),Z3875⟩,⟨⟨(R u76 Z469 76),(R Z5636 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,(R Z1389 u92 92),Z2655,(R Z4915 u114 114)⟩,⟨⟨(R u71 Z749 71),Z6070,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u65 Z1701 65),(R Z2930 u128 128),(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5292 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1054 93),Z6895,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u71 Z2013 71),Z3583⟩,⟨⟨(R u7 Z316 7),Z5433,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1219,(R Z7469 u80 80),Z1219,Z1219⟩,Z2402,Z4110⟩,⟨⟨Z519,Z5764,Z519,Z519⟩,(R u28 (R Z1417 u12 12) 28),Z2719,Z4942⟩,⟨⟨(R u65 Z854 65),Z6206,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u36 Z1771 36),(R (R u121 Z2964 121) u125 125),Z5094⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1093 30),(R Z6990 u52 52),(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2072,Z3713⟩,⟨⟨(R u7 Z335 7),(R Z5477 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z7713,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u44 Z2472 44),Z4276⟩,⟨⟨(R u93 Z641 93),(R Z5817 u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u63 Z1560 63),(R u126 Z2812 126),Z4980⟩,⟨⟨(R Z914 u114 114),Z6370,(R Z914 u114 114),(R Z914 u114 114)⟩,(R u44 (R u36 Z1833 36) 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5150⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5371 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1135 7),(R Z7126 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2183 u108 108) u110 110),Z3806⟩,⟨⟨(R Z386 u80 80),(R Z5611 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1336 u92 92) u94 94),Z7822,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4568 u114 114)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5974,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,(R u28 Z1623 28),(R Z2876 u127 127),Z5017⟩,⟨⟨Z969,Z6582,Z969,Z969⟩,Z1923,Z3388,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5258,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1012,Z6864,Z1012,Z1012⟩,(R u7 Z1984 7),Z3501⟩,⟨⟨Z292,(R Z5395 u124 124),Z292,Z292⟩,⟨Z1193,(R Z7295 u80 80),Z1193,Z1193⟩,(R (R Z2318 u46 46) u61 61),Z3883⟩,⟨⟨(R u76 Z478 76),(R Z5650 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1393,Z2659,Z4924⟩,⟨⟨(R Z781 u12 12),(R Z6094 u52 52),(R Z781 u12 12),(R Z781 u12 12)⟩,(R u36 Z1723 36),(R u57 Z2947 57),Z5075⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5298 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1064 93),Z6900,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u71 Z2021 71),Z3613⟩,⟨⟨(R u71 Z320 71),(R Z5437 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,(R Z7510 u52 52),Z1223,Z1223⟩,(R u63 Z2415 63),Z4139⟩,⟨⟨(R u76 Z574 76),Z5770,(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z2743 u54 54) u61 61),(R Z4946 u114 114)⟩,⟨⟨Z875,Z6262,Z875,Z875⟩,(R Z1814 u100 100),(R u63 (R u57 Z3019 57) 63),Z5099⟩⟩,⟨⟨⟨Z88,Z5341,Z88,Z88⟩,⟨Z1108,(R Z7034 u52 52),Z1108,Z1108⟩,Z2083,Z3738⟩,⟨⟨(R u7 Z339 7),(R Z5488 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R Z7732 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2504 u80 80) u110 110) u128 128),(R Z4290 u114 114)⟩,⟨⟨Z653,(R Z5840 u114 114),Z653,Z653⟩,(R u93 Z1582 93),(R u63 Z2827 63),Z4984⟩,⟨⟨Z940,Z6398,Z940,Z940⟩,Z1894,Z3335,(R (R Z5159 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5376 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z7165 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 Z2194 44),Z3826⟩,⟨⟨(R u65 Z415 65),(R Z5615 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z7831,Z1341,Z1341⟩,Z2613,(R Z4642 u124 124)⟩,⟨⟨(R u7 Z713 7),Z5998,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5025 u107 107)⟩,⟨⟨Z973,Z6610,Z973,Z973⟩,Z1937,Z3425,(R Z5202 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5273,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1021 u92 92),(R Z6886 u80 80),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u7 Z1992 7),Z3517⟩,⟨⟨Z296,Z5400,Z296,Z296⟩,⟨Z1203,(R Z7422 u80 80),Z1203,Z1203⟩,Z2336,Z4060⟩,⟨⟨(R u76 Z482 76),(R (R Z5741 u114 114) u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,(R u28 Z1399 28),Z2663,Z4930⟩,⟨⟨(R u1 Z817 1),Z6134,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1743,(R u121 Z2952 121),Z5081⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5310 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z6938 u80 80),Z1077,Z1077⟩,(R u36 Z2035 36),Z3649⟩,⟨⟨(R u71 Z325 71),(R Z5441 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R Z7559 u52 52),Z1228,Z1228⟩,(R (R Z2450 u107 107) u127 127),Z4216⟩,⟨⟨(R (R (R u76 Z596 76) u92 92) u108 108),(R (R Z5777 u114 114) u124 124),(R (R (R u76 Z596 76) u92 92) u108 108),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,(R (R u93 Z1499 93) u125 125),Z2764,(R Z4950 u124 124)⟩,⟨⟨Z885,(R Z6302 u80 80),Z885,Z885⟩,(R u36 Z1819 36),(R u63 (R u57 Z3030 57) 63),Z5119⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5345,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,(R Z7073 u80 80),Z1121,Z1121⟩,(R u121 Z2115 121),Z3763⟩,⟨⟨(R u7 Z343 7),(R Z5501 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7801 u52 52),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u57 Z2509 57),(R Z4306 u124 124)⟩,⟨⟨(R u30 Z658 30),(R Z5850 u124 124),(R u30 Z658 30),(R u30 Z658 30)⟩,Z1606,(R u63 Z2839 63),Z4988⟩,⟨⟨Z945,(R Z6442 u52 52),Z945,Z945⟩,Z1902,Z3355,Z5174⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5380 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z7241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u44 (R u36 Z2244 36) 44),Z3830⟩,⟨⟨(R u65 Z424 65),(R Z5620 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1347 28),Z2643,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z6022 u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u1 Z1666 1),Z2911,(R Z5034 u124 124)⟩,⟨⟨(R u28 Z981 28),(R Z6646 u52 52),(R u28 Z981 28),(R u28 Z981 28)⟩,Z1954,Z3443,Z5212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5220 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z999,Z6686,Z999,Z999⟩,(R Z1971 u110 110),Z3469⟩,⟨⟨Z270,(R Z5386 u107 107),Z270,Z270⟩,⟨(R u71 Z1167 71),Z7267,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u44 (R u36 Z2253 36) 44),Z3861⟩,⟨⟨Z440,(R Z5630 u124 124),Z440,Z440⟩,Z1385,Z2649,Z4906⟩,⟨⟨(R u71 Z745 71),Z6046,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u65 Z1695 65),(R Z2926 u128 128),(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5285,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u29 29),Z6892,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u71 Z2007 71),Z3547⟩,⟨⟨(R u7 Z309 7),(R Z5413 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1213,(R Z7463 u80 80),Z1213,Z1213⟩,(R (R Z2346 u110 110) u125 125),(R Z4098 u114 114)⟩,⟨⟨(R Z514 u12 12),(R Z5758 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u28 Z1409 28),(R (R Z2714 u114 114) u124 124),Z4937⟩,⟨⟨(R u65 Z849 65),(R Z6174 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1762 u100 100) u114 114),(R u121 Z2961 121),Z5089⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5319,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1084 30),(R Z6957 u52 52),(R u30 Z1084 30),(R u30 Z1084 30)⟩,Z2064,Z3674⟩,⟨⟨(R u71 Z332 71),(R Z5471 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1233,Z7700,Z1233,Z1233⟩,(R u44 Z2459 44),Z4272⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u93 Z628 93),(R u93 Z628 93)⟩,(R u62 (R u30 Z1519 30) 62),(R u126 Z2800 126),Z4962⟩,⟨⟨Z907,(R (R Z6342 u52 52) u80 80),Z907,Z907⟩,(R u44 (R u36 Z1827 36) 44),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z5125 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5350 u124 124),Z141,Z141⟩,⟨(R Z1128 u94 94),(R (R Z7080 u52 52) u80 80),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u44 Z2151 44),Z3801⟩,⟨⟨(R u71 Z366 71),(R Z5608 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 (R u28 Z1299 28) 30),Z7811,(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,(R u121 Z2548 121),(R Z4436 u107 107)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5954,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1614,(R Z2872 u127 127),Z5013⟩,⟨⟨Z964,Z6514,Z964,Z964⟩,Z1920,Z3382,(R Z5190 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5241 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,Z6713,Z1006,Z1006⟩,(R Z1976 u110 110),Z3489⟩,⟨⟨Z289,(R Z5391 u114 114),Z289,Z289⟩,⟨(R u71 Z1174 71),(R Z7285 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2295,Z3880⟩,⟨⟨(R u76 Z470 76),(R (R Z5641 u114 114) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1390 u92 92),Z2656,(R Z4919 u124 124)⟩,⟨⟨(R u71 Z751 71),Z6074,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u65 Z1703 65),(R u57 Z2939 57),Z5060⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5293,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,Z6896,Z1056,Z1056⟩,(R u71 Z2016 71),Z3606⟩,⟨⟨(R u7 Z317 7),(R Z5434 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1220,(R (R Z7481 u52 52) u80 80),Z1220,Z1220⟩,(R u63 Z2404 63),(R Z4114 u124 124)⟩,⟨⟨(R u76 Z522 76),Z5765,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u93 Z1485 93),Z2735,(R Z4943 u107 107)⟩,⟨⟨(R u65 Z856 65),Z6214,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u36 Z1773 36),(R u126 (R u121 Z2997 121) 126),Z5095⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5323,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z7009,Z1103,Z1103⟩,Z2076,Z3733⟩,⟨⟨(R u7 Z336 7),(R (R Z5479 u107 107) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z7717,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2478 u46 46) u64 64),(R Z4278 u107 107)⟩,⟨⟨(R u93 Z644 93),Z5820,(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1574 u29 29),(R u126 Z2813 126),Z4981⟩,⟨⟨(R Z915 u114 114),Z6374,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u44 (R u36 Z1836 36) 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5373 u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1137 7),Z7153,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2185 u108 108) u110 110),Z3808⟩,⟨⟨Z387,Z5612,Z387,Z387⟩,⟨(R (R Z1337 u92 92) u94 94),Z7824,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4574⟩,⟨⟨Z705,Z5978,Z705,Z705⟩,(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z2877 u127 127),Z5018⟩,⟨⟨Z970,(R Z6594 u52 52),Z970,Z970⟩,Z1924,Z3390,(R Z5199 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5266 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,(R Z6883 u52 52),Z1015,Z1015⟩,(R u7 Z1986 7),Z3503⟩,⟨⟨Z293,(R Z5397 u114 114),Z293,Z293⟩,⟨Z1195,Z7378,Z1195,Z1195⟩,(R (R Z2319 u46 46) u61 61),Z3884⟩,⟨⟨(R u76 Z479 76),(R Z5715 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u28 Z1395 28),Z2660,Z4926⟩,⟨⟨(R Z783 u12 12),Z6098,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u36 Z1724 36),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5078⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5301 u114 114) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1067 93),(R Z6915 u52 52),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u71 Z2022 71),Z3644⟩,⟨⟨(R u71 Z321 71),Z5438,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,(R Z7520 u52 52),Z1224,Z1224⟩,(R u63 Z2417 63),Z4140⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5771,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z2744 u54 54) u61 61),Z4947⟩,⟨⟨Z877,Z6266,Z877,Z877⟩,(R (R Z1815 u100 100) u107 107),(R u57 Z3020 57),(R Z5100 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5342,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,Z7056,Z1112,Z1112⟩,(R u57 Z2086 57),Z3739⟩,⟨⟨(R u7 Z340 7),Z5490,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7777,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R (R Z2505 u80 80) u108 108) u128 128),(R Z4292 u114 114)⟩,⟨⟨Z654,(R (R Z5841 u114 114) u124 124),Z654,Z654⟩,Z1584,(R u63 Z2830 63),(R Z4985 u114 114)⟩,⟨⟨Z941,Z6418,Z941,Z941⟩,Z1897,Z3351,(R (R Z5163 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5377,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z7170 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u44 Z2198 44),Z3827⟩,⟨⟨(R u65 Z418 65),(R Z5617 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1342 28),(R Z7846 u52 52),(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2632,Z4658⟩,⟨⟨(R u7 Z714 7),Z6002,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R u28 Z975 28),(R Z6622 u52 52),(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z1945 u46 46) u54 54),Z3427,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5275 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1022 u92 92),Z6887,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u7 Z1993 7),Z3519⟩,⟨⟨Z297,(R Z5401 u124 124),Z297,Z297⟩,⟨Z1207,(R Z7435 u80 80),Z1207,Z1207⟩,Z2339,Z4062⟩,⟨⟨Z483,(R Z5745 u124 124),Z483,Z483⟩,(R u28 Z1401 28),Z2664,(R Z4931 u114 114)⟩,⟨⟨(R u1 Z823 1),Z6138,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1756,(R u121 Z2953 121),(R Z5082 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5314,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1078 30),(R Z6939 u80 80),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u36 Z2041 36),Z3651⟩,⟨⟨(R u71 Z326 71),(R Z5462 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1229,(R Z7632 u52 52),Z1229,Z1229⟩,(R Z2451 u127 127),(R Z4232 u114 114)⟩,⟨⟨(R (R (R (R u76 Z597 76) u80 80) u92 92) u108 108),(R Z5784 u124 124),(R (R (R (R u76 Z597 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z597 76) u80 80) u92 92) u108 108)⟩,(R u62 (R u30 Z1513 30) 62),(R Z2766 u125 125),Z4953⟩,⟨⟨Z891,(R Z6318 u80 80),Z891,Z891⟩,(R u44 (R u36 Z1820 36) 44),(R u63 (R u57 Z3031 57) 63),Z5120⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5346 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R Z7074 u80 80),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 Z2117 121),Z3775⟩,⟨⟨(R u7 Z344 7),(R Z5504 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7802,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u57 Z2512 57),(R Z4308 u124 124)⟩,⟨⟨(R u30 Z660 30),(R (R Z5860 u114 114) u124 124),(R u30 Z660 30),(R u30 Z660 30)⟩,(R u30 (R u28 Z1607 28) 30),Z2848,(R Z4989 u124 124)⟩,⟨⟨Z947,Z6462,Z947,Z947⟩,Z1903,Z3357,(R Z5176 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5382 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z7243,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u44 Z2245 44),Z3835⟩,⟨⟨(R u65 Z427 65),(R Z5621 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u28 Z1349 28),Z2644,(R Z4714 u124 124)⟩,⟨⟨(R u7 Z722 7),Z6026,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u1 Z1672 1),Z2914,(R Z5036 u114 114)⟩,⟨⟨Z982,Z6654,Z982,Z982⟩,Z1957,Z3445,Z5214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5237,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1000,(R Z6702 u52 52),Z1000,Z1000⟩,(R Z1972 u110 110),Z3470⟩,⟨⟨Z286,(R Z5387 u107 107),Z286,Z286⟩,⟨(R u71 Z1169 71),(R Z7270 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u44 Z2254 44),Z3866⟩,⟨⟨Z459,(R Z5632 u114 114),Z459,Z459⟩,Z1386,Z2651,Z4908⟩,⟨⟨(R u71 Z746 71),Z6050,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u65 Z1698 65),(R Z2928 u128 128),(R (R Z5045 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5286 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1051 93),Z6893,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u71 Z2010 71),Z3548⟩,⟨⟨(R u7 Z312 7),(R Z5415 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1215,(R Z7465 u80 80),Z1215,Z1215⟩,(R Z2347 u125 125),(R Z4100 u114 114)⟩,⟨⟨(R Z515 u12 12),(R (R Z5759 u107 107) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u28 Z1412 28),(R (R (R Z2716 u100 100) u114 114) u124 124),Z4939⟩,⟨⟨(R u65 Z851 65),Z6198,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1764 u100 100) u114 114),(R u121 Z2962 121),Z5092⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5320,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1087 30),(R Z6980 u52 52),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2070,Z3677⟩,⟨⟨(R u71 Z333 71),(R Z5474 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1234,Z7705,Z1234,Z1234⟩,(R u44 Z2461 44),Z4273⟩,⟨⟨(R u93 Z631 93),(R (R Z5812 u107 107) u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u62 (R u30 Z1520 30) 62),(R u126 Z2806 126),Z4963⟩,⟨⟨(R Z912 u114 114),Z6350,(R Z912 u114 114),(R Z912 u114 114)⟩,(R u44 (R u36 Z1829 36) 44),(R u63 Z3231 63),Z5145⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5363,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,(R Z7093 u52 52),Z1129,Z1129⟩,(R (R Z2161 u46 46) u58 58),Z3803⟩,⟨⟨(R u71 Z367 71),Z5609,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1302 28),(R Z7815 u52 52),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u121 Z2550 121),Z4441⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5958,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,(R u30 (R u28 Z1617 28) 30),(R Z2873 u127 127),Z5014⟩,⟨⟨Z966,(R Z6526 u52 52),Z966,Z966⟩,Z1921,Z3385,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5243,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,Z6856,Z1008,Z1008⟩,Z1977,Z3498⟩,⟨⟨Z290,Z5393,Z290,Z290⟩,⟨(R u71 Z1175 71),Z7286,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2310,Z3881⟩,⟨⟨Z476,(R Z5645 u124 124),Z476,Z476⟩,(R Z1391 u92 92),Z2657,Z4921⟩,⟨⟨Z774,Z6082,Z774,Z774⟩,(R u65 Z1704 65),(R u57 Z2940 57),(R Z5071 u124 124)⟩⟩,⟨⟨⟨Z35,Z5294,Z35,Z35⟩,⟨(R u93 Z1058 93),Z6898,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u71 Z2018 71),Z3609⟩,⟨⟨(R u71 Z318 71),Z5435,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1221,(R (R Z7486 u52 52) u80 80),Z1221,Z1221⟩,(R u63 Z2407 63),Z4124⟩,⟨⟨(R u76 Z525 76),(R Z5766 u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u93 Z1487 93),(R (R Z2740 u54 54) u61 61),Z4944⟩,⟨⟨Z859,(R Z6226 u52 52),Z859,Z859⟩,Z1791,(R u126 (R u121 Z2998 121) 126),(R Z5096 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5324,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z7017,Z1105,Z1105⟩,(R Z2079 u100 100),Z3735⟩,⟨⟨(R u7 Z337 7),(R Z5482 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z7718,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z4280 u107 107)⟩,⟨⟨Z647,(R (R Z5826 u114 114) u124 124),Z647,Z647⟩,(R u93 Z1580 93),(R u126 Z2818 126),(R Z4982 u107 107)⟩,⟨⟨(R Z916 u114 114),Z6382,(R Z916 u114 114),(R Z916 u114 114)⟩,Z1871,Z3321,(R Z5155 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5374,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z7157,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2187 u110 110),Z3823⟩,⟨⟨(R u1 Z389 1),Z5613,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),(R Z7825 u52 52),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2585 u54 54) u58 58),Z4575⟩,⟨⟨(R u7 Z707 7),Z5982,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2878,(R Z5019 u124 124)⟩,⟨⟨Z971,Z6602,Z971,Z971⟩,Z1928,Z3422,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5268 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1018 u92 92),Z6884,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u7 Z1987 7),Z3505⟩,⟨⟨Z294,Z5398,Z294,Z294⟩,⟨Z1197,Z7382,Z1197,Z1197⟩,(R (R Z2320 u46 46) u61 61),Z3885⟩,⟨⟨(R u76 Z480 76),(R (R Z5723 u107 107) u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u28 Z1396 28),Z2661,Z4927⟩,⟨⟨(R Z784 u12 12),(R Z6110 u80 80),(R Z784 u12 12),(R Z784 u12 12)⟩,(R u36 Z1726 36),(R u121 Z2949 121),(R Z5079 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5305 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,Z6920,Z1072,Z1072⟩,(R u71 Z2023 71),Z3645⟩,⟨⟨(R u71 Z322 71),Z5439,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1225,Z7543,Z1225,Z1225⟩,Z2429,Z4190⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z5772 u124 124),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2758,Z4948⟩,⟨⟨Z879,(R Z6286 u52 52),Z879,Z879⟩,(R (R Z1816 u100 100) u107 107),(R u57 Z3021 57),Z5117⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5343 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z7070 u80 80),Z1114,Z1114⟩,(R u57 Z2089 57),Z3756⟩,⟨⟨(R u7 Z341 7),(R Z5492 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z7794 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R (R Z2506 u80 80) u108 108) u110 110) u128 128),Z4298⟩,⟨⟨(R u30 Z655 30),Z5844,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u93 Z1591 93),(R u63 Z2836 63),Z4986⟩,⟨⟨Z942,Z6422,Z942,Z942⟩,Z1899,Z3352,Z5167⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5378,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z7172 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2207,Z3828⟩,⟨⟨(R u65 Z421 65),(R Z5618 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u28 Z1344 28),Z2640,Z4659⟩,⟨⟨(R u7 Z716 7),Z6006,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1659,(R (R (R Z2904 u52 52) u54 54) u64 64),Z5029⟩,⟨⟨Z976,Z6626,Z976,Z976⟩,(R (R Z1949 u46 46) u54 54),Z3428,(R Z5206 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5278 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z6888,Z1023,Z1023⟩,(R u7 Z1995 7),Z3524⟩,⟨⟨Z298,(R Z5405 u114 114),Z298,Z298⟩,⟨Z1209,(R (R Z7442 u52 52) u80 80),Z1209,Z1209⟩,(R (R Z2342 u110 110) u125 125),Z4082⟩,⟨⟨Z485,(R Z5750 u124 124),Z485,Z485⟩,(R u28 Z1403 28),Z2665,Z4932⟩,⟨⟨(R u65 Z840 65),Z6142,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1759 u100 100) u114 114),(R u121 Z2955 121),Z5084⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5316,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z6944 u52 52) u80 80),Z1079,Z1079⟩,(R u36 Z2042 36),Z3663⟩,⟨⟨(R u71 Z329 71),(R Z5464 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1230,Z7636,Z1230,Z1230⟩,(R (R Z2452 u107 107) u127 127),(R Z4248 u124 124)⟩,⟨⟨(R (R (R (R u76 Z598 76) u80 80) u92 92) u108 108),(R Z5786 u124 124),(R (R (R (R u76 Z598 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z598 76) u80 80) u92 92) u108 108)⟩,(R u62 (R u30 Z1515 30) 62),(R Z2767 u125 125),Z4955⟩,⟨⟨Z895,(R Z6322 u80 80),Z895,Z895⟩,(R u36 Z1822 36),(R u57 Z3034 57),(R Z5121 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5347,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),(R Z7075 u80 80),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2119 121),Z3776⟩,⟨⟨(R u71 Z361 71),(R Z5506 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z7806 u52 52),Z1288,Z1288⟩,(R u57 Z2518 57),Z4330⟩,⟨⟨Z663,(R Z5864 u124 124),Z663,Z663⟩,(R u30 Z1608 30),Z2852,Z5002⟩,⟨⟨Z948,Z6466,Z948,Z948⟩,Z1905,Z3372,(R (R Z5181 u114 114) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5383 u107 107),Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z7246 u52 52),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u44 (R u36 Z2247 36) 44),Z3837⟩,⟨⟨(R u65 Z428 65),(R Z5622 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1358,Z2645,(R Z4715 u124 124)⟩,⟨⟨(R u7 Z723 7),Z6030,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1689 65),Z2920,Z5038⟩,⟨⟨(R u28 Z984 28),(R Z6666 u52 52),(R u28 Z984 28),(R u28 Z984 28)⟩,Z1962,Z3446,Z5215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19652 ok19652)
