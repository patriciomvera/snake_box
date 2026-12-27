import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s31518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126452897726504) (lf 57349) (lf 57349)) (node (lf 125355869642914) (lf 7114129448) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 74774642688008) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 6272640663966070390804) (lf 16577781943) (lf 16577781943))) (node (node (lf 79174032212100) (lf 125351439925259) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136354476007636) (lf 6272568599774962565128) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 101165136936982) (lf 3162391) (lf 3162391))) (node (node (lf 12013707411) (lf 7114162200) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 9150422830154240180278) (lf 12886417590) (lf 12886417590)) (node (lf 1876069) (lf 792708308187611144) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 7969741127546529169444) (lf 3195205) (lf 3195205))) (node (node (lf 51129505521677) (lf 1035913683047907356) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 123151745384520) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 792710503452639244) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 972885284000301124) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 1117019159478976552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400518164) (lf 81372115107860) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007725) (lf 101165002719252) (lf 1007725) (lf 1007725))) (node (node (lf 42333143932933) (lf 1116978477548142616) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (node (lf 1810525) (lf 8191047997842755108872) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 792718200034033690) (lf 3178785) (lf 3178785))) (node (node (lf 116558702747794) (lf 85766739132444) (lf 116558702747794) (lf 116558702747794)) (node (lf 103366643826842) (lf 8486511180285328752694) (lf 103366643826842) (lf 103366643826842)) (node (lf 61029942616135) (lf 7969876220142187741192) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391821) (lf 882795693897973796) (lf 3391821) (lf 3391821))) (node (node (lf 1302559) (lf 1035913683316555804) (lf 1302559) (lf 1302559)) (node (lf 113263053914246) (lf 1035953265466703944) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040960177) (lf 7305703363693911605260) (lf 16040960177) (lf 16040960177)) (node (lf 3473791) (lf 7969885260326791331908) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630585349) (lf 1106026) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 819749695282135084) (lf 1400875) (lf 1400875)) (node (lf 5973270551) (lf 134704670769240) (lf 5973270551) (lf 5973270551)) (node (lf 17114775790) (lf 7969687076654419230742) (lf 17114775790) (lf 17114775790))) (node (node (lf 1302673) (lf 589848) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 16643981384) (lf 11879702701) (lf 11879702701)) (node (lf 12913288357932668928030) (lf 828752500516749320) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244331) (lf 999883785980330010) (lf 3244331) (lf 3244331))) (node (node (lf 48930482233367) (lf 125354795368476) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705591) (lf 1026922976333365306) (lf 69823216705591) (lf 69823216705591)) (node (lf 1071983720075411622) (lf 666609712812425228) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440993) (lf 972878685722574886) (lf 3440993) (lf 3440993))) (node (node (lf 35736342732825) (lf 589864) (lf 35736342732825) (lf 35736342732825)) (node (lf 12101460469257547055112) (lf 1026943867054456908) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023669) (lf 828744804740546580) (lf 2023669) (lf 2023669)) (lf 9328721944))) (node (node (node (lf 73735) (lf 1035930178205564986) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1026915279751970860) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901705) (lf 666607513789169672) (lf 8120901705) (lf 8120901705)) (node (lf 3260681) (lf 6494001593950499291158) (lf 3260681) (lf 3260681))) (node (node (lf 3288473613) (lf 1035930175722176536) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457348640) (lf 8191102041038283653128) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522871) (lf 108863999754272) (lf 3522871) (lf 3522871))) (node (node (lf 10671595675) (lf 7822284264148849655836) (lf 10671595675) (lf 10671595675)) (node (lf 5033730115) (lf 1144019866924679232) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 6493929530858903093260) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 891806191687614506) (lf 3441003) (lf 3441003))) (node (node (lf 12013838499) (lf 864793387331960872) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 9372062998708729348180) (lf 1695823) (lf 1695823)) (node (lf 2007253) (lf 738671705165398036) (lf 2007253) (lf 2007253)) (lf 85767007469579)))) (node (node (node (node (lf 548869) (lf 139646432772107) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 123151745384488) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 74775045586952) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 747678908983590932) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9664798852) (lf 126453166194790) (lf 9664798852) (lf 9664798852)) (node (lf 8707709976289488437388) (lf 12214681654) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967087315) (lf 7231799291609604079624) (lf 14967087315) (lf 14967087315)) (node (lf 3490073) (lf 999881586957074454) (lf 3490073) (lf 3490073))) (node (node (lf 14161207443) (lf 116555346771992) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 954863182198407222) (lf 136352328261814) (lf 136352328261814)) (node (lf 107598678076773038304280644) (lf 891813890416492552) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 7969759141945038684196) (lf 3227975) (lf 3227975))) (node (node (lf 10478164980977407000588) (lf 8265096193911231774748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182403) (lf 136347495530568) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503516619794991923246) (lf 891789696731185164) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 972886383511928902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 622599) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 102266124582956) (lf 22542605918217) (lf 22542605918217)) (node (lf 117112149942421) (lf 134703328296992) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 7305793440084505690132) (lf 1941725) (lf 1941725))) (node (node (lf 95118293082253) (lf 105557411561496) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (node (lf 6241820749) (lf 792708304429383688) (lf 6241820749) (lf 6241820749)) (node (lf 3293473) (lf 891797393312579610) (lf 3293473) (lf 3293473))) (node (node (lf 1237015) (lf 1035913683047612444) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 9372062982216054931510) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798918) (lf 7969885227341442498568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 1071946878650482724) (lf 3375445) (lf 3375445))) (node (node (lf 6375612447) (lf 9372062967922403770396) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 126450951569480) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958563) (lf 891813890684928012) (lf 958563) (lf 958563)) (node (lf 85763786211335) (lf 999906876395864132) (lf 85763786211335) (lf 85763786211335)))) (node (node (node (lf 4630683653) (lf 16644137080) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 837764095804915756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7986536471) (lf 630578716770140168) (lf 7986536471) (lf 7986536471)) (node (lf 3195139) (lf 101165136347158) (lf 3195139) (lf 3195139))) (node (node (lf 1433739) (lf 15301640216) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 15301640268) (lf 12953460881) (lf 12953460881)) (node (lf 140202833862863) (lf 7969732104954111623176) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391789) (lf 972867685371379744) (lf 3391789) (lf 3391789))) (node (node (lf 48929945329673) (lf 139648446742556) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 954865382698156090) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 91266444935206) (lf 3375461) (lf 3375461))) (node (node (lf 35736342700049) (lf 15301640232) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663051) (lf 125351439925324) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 8191029990041315360788) (lf 2023651) (lf 2023651)) (lf 125353386082328))) (node (node (node (lf 1122439) (lf 105562444988480) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292748) (lf 9150539918246993887276) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526963769429) (lf 6493920521460625080328) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 1035933474257109016) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 126459138850916) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305049) (lf 828755799051681800) (lf 15101305049) (lf 15101305049)) (node (lf 3473723) (lf 130854232637472) (lf 3473723) (lf 3473723))) (node (node (lf 10671579283) (lf 9150449837458353291292) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 1035933474257207360) (lf 14161584323) (lf 14161584323)) (node (lf 109412288167125515646877738) (lf 6051225687487578062860) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 96764003074096) (lf 3285391) (lf 3285391))) (node (node (lf 15235080355) (lf 1144016568389681192) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 1117015860944126048) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 101165002129428) (lf 8121147447) (lf 8121147447)) (lf 1035913685262712860)))) (node (node (node (node (lf 548875) (lf 837764098019508268) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 1008922871206674472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916691) (lf 1103500665089097736) (lf 14295916691) (lf 14295916691)) (node (lf 136905708437720) (lf 7305703368091958116372) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 352267) (lf 139646433312779) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 12482838586) (lf 4228259887) (lf 4228259887)) (node (lf 14967005387) (lf 8191029983444245594120) (lf 14967005387) (lf 14967005387)) (node (lf 3277083) (lf 7969885235038023893014) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 1117015860944044056) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 1116992771199664182) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 125909316706469) (lf 1071957875511640072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 7305703376888051138596) (lf 3457353) (lf 3457353))) (node (node (lf 103914386137229) (lf 9150539909450900865052) (lf 103914386137229) (lf 103914386137229)) (node (lf 125357547602052) (lf 1035944469373550664) (lf 125357547602052) (lf 125357547602052)) (node (lf 17114718439) (lf 738667311682322444) (lf 17114718439) (lf 17114718439)) (node (lf 3441021) (lf 111063023288394) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335443) (lf 14228217940) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 116559775957036) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510330671253) (lf 134702523793446) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 891794097059708948) (lf 2089087) (lf 2089087))) (node (node (lf 774704907479523466) (lf 139646432772120) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416622125) (lf 136352327729216) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843421) (lf 891787497707929608) (lf 1843421) (lf 1843421)) (node (lf 3211559) (lf 828753601236353050) (lf 3211559) (lf 3211559))) (node (node (lf 86871553228934) (lf 774704902646890524) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 954865381221662778) (lf 12953559197) (lf 12953559197)) (node (lf 131407143526567) (lf 8191264170624869285896) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 7305703377987562766374) (lf 3490133) (lf 3490133))) (node (node (lf 4228112407) (lf 94563100622888) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745223) (lf 139646433312840) (lf 57730333745223) (lf 57730333745223)) (node (lf 974947) (lf 891789696731430924) (lf 974947) (lf 974947)) (node (lf 2684551179) (lf 8781623065464292442182) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 13221568645) (lf 1035927979182309430) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 94563100852268) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1777753) (lf 6493884492663606050824) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 82470351667222) (lf 3350935) (lf 3350935))) (node (node (lf 1695879) (lf 17046683672) (lf 1695879) (lf 1695879)) (node (lf 3959840787) (lf 17046683724) (lf 3959840787) (lf 3959840787)) (node (lf 1144037465621381278) (lf 6272640657369000624136) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178801) (lf 891803990382395424) (lf 3178801) (lf 3178801))) (node (node (lf 10330573015638421454856) (lf 8412535038512355262492) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 175926222913568) (lf 1116994970223198266) (lf 175926222913568) (lf 175926222913568)) (node (lf 66527500754985) (lf 7305577262904345001996) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506533) (lf 8191246172719034187814) (lf 3506533) (lf 3506533))) (node (node (lf 87046201075363972919820304) (lf 17046683688) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113263322349706) (lf 136347495776332) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 6125012668180596998164) (lf 1859763) (lf 1859763)) (lf 139647037456408))) (node (node (node (lf 1122313) (lf 116553870311435) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 9150620983040286703660) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865689) (lf 7305577260705321746440) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 7305703369191469744150) (lf 3211535) (lf 3211535))) (node (node (lf 1187977) (lf 116553870278680) (lf 1187977) (lf 1187977)) (node (lf 135802102669463) (lf 15435907174) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181475939) (lf 8191120055436793167880) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 107759119400992) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1008892084880998428) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 8265096213702441074752) (lf 15235342531) (lf 15235342531)) (node (lf 7315742797) (lf 693631312589963276) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 1071953475720249392) (lf 3359091) (lf 3359091))) (node (node (lf 55528357404707) (lf 1008911876090232872) (lf 55528357404707) (lf 55528357404707)) (node (lf 1695943) (lf 1144039658134257764) (lf 1695943) (lf 1695943)) (node (lf 974951) (lf 972858889278324756) (lf 974951) (lf 974951)) (lf 1138728)))) (node (node (node (node (lf 1106053) (lf 12214255627) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 1035951066443415592) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972254741) (lf 1103490769752735756) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905573990584) (lf 882806691967041556) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1400971) (lf 85766739034136) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 125356808634426) (lf 7449468971) (lf 7449468971)) (node (lf 122060556353690) (lf 6125012661583527231496) (lf 122060556353690) (lf 122060556353690)) (node (lf 3440925) (lf 999881587628425238) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670547) (lf 10469310492) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648923) (lf 1026920777310109750) (lf 103916399648923) (lf 103916399648923)) (node (lf 1099004218327990436) (lf 999873890375680008) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 8781442902787499622436) (lf 3244363) (lf 3244363))) (node (node (lf 990895282651873428) (lf 1008892085552283676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4899528771) (lf 1026943867054456904) (lf 4899528771) (lf 4899528771)) (node (lf 17114718383) (lf 747674510937079820) (lf 17114718383) (lf 17114718383)) (node (lf 3359103) (lf 130854232637544) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1089541) (lf 15301959780) (lf 1089541) (lf 1089541)) (node (lf 57727649128457) (lf 11543593004) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002017000365523092) (lf 1103500669115629636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 6125012669280108625942) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 647199) (lf 1116987273641295896) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 15033172040) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101304989) (lf 74773770272776) (lf 15101304989) (lf 15101304989)) (node (lf 3408169) (lf 891813891624452122) (lf 3408169) (lf 3408169))) (node (node (lf 18143619768341) (lf 10469572636) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956091) (lf 1116994970222919738) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407143297191) (lf 999873891047030792) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277151) (lf 101166210334758) (lf 3277151) (lf 3277151))) (node (node (lf 14966579355) (lf 1116987273641295912) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 1035944469373550668) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007699) (lf 909804097522712588) (lf 1007699) (lf 1007699)) (node (lf 1138712) (lf 1071978764487688286) (lf 1138712) (lf 1138712)))) (node (node (node (lf 11074183301) (lf 954865384912748602) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 1035922479140896812) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973385241) (lf 8190984947447971807240) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 7231862349700968775702) (lf 3383707) (lf 3383707))) (node (node (lf 7600842271574581133446) (lf 100060658843672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 14227947604) (lf 12550824099) (lf 12550824099)) (node (lf 53332690018337) (lf 7231871349203642138632) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 891809487940616224) (lf 3309873) (lf 3309873))) (node (node (lf 10404098780955983101962) (lf 8264979100320919928860) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953551024) (lf 1008911876090298432) (lf 12953551024) (lf 12953551024)) (node (lf 57731139051561) (lf 666609717644263436) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424615) (lf 7969786166841337839658) (lf 3424615) (lf 3424615))) (node (node (lf 2885984291) (lf 100060658843688) (lf 2885984291) (lf 2885984291)) (node (lf 12249124504285601153092) (lf 1008922871877861460) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 958565) (lf 7305604288900155785236) (lf 958565) (lf 958565)) (lf 10469212171))) (node (node (node (lf 79790579942186610048679940) (lf 1026937269984591883) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577741) (lf 102266795671606) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426767385) (lf 5682272789415183171592) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 882806692101259286) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 7114129432) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277846) (lf 17046683754) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15369789603) (lf 7231916385199915925512) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 118754235842592) (lf 3473729) (lf 3473729))) (node (node (lf 15944730714125) (lf 1144000075715379228) (lf 15944730714125) (lf 15944730714125)) (node (lf 42336097181763) (lf 9371954901322555981888) (lf 42336097181763) (lf 42336097181763)) (node (lf 7315497005) (lf 7969687071156861091852) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 122058139484222) (lf 3375481) (lf 3375481))) (node (node (lf 10773348923200854310916) (lf 116553870278696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 828752501322055700) (lf 16712130791) (lf 16712130791)) (lf 9328721960))))) (node (node (node (node (node (lf 90117) (lf 126453166161960) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 136347495497768) (lf 125355399856260) (lf 125355399856260)) (node (lf 1843407) (lf 747672312786239496) (lf 1843407) (lf 1843407)) (node (lf 1144050661371723958) (lf 6494001592850987663380) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 79174032212100) (lf 1117018061242564708) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 123157516910646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16644776148) (lf 6493929528659879837704) (lf 16644776148) (lf 16644776148)) (node (lf 3227927) (lf 1071957876451164182) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 136347495530520) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 864791188845625398) (lf 136352328261814) (lf 136352328261814)) (node (lf 59930430971973) (lf 8781442887394336833544) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342661) (lf 747687705076613156) (lf 3342661) (lf 3342661))) (node (node (lf 85837127537679366701088780) (lf 85769021128732) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 55531042086981) (lf 125351037075528) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438324327) (lf 101164465258508) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506553) (lf 999906881764573252) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1138823) (lf 12886040640) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 1144040757645852712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510599237843) (lf 972858891627593748) (lf 121510599237843) (lf 121510599237843)) (node (lf 893021) (lf 1071957876316946452) (lf 893021) (lf 893021))) (node (node (lf 42334217805837) (lf 1144000075715018776) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 12885491776) (lf 11879702695) (lf 11879702695)) (node (lf 6510321749) (lf 693629116385280008) (lf 6510321749) (lf 6510321749)) (node (lf 3211553) (lf 101165404782618) (lf 3211553) (lf 3211553))) (node (node (lf 116558232961156) (lf 85767007567900) (lf 116558232961156) (lf 116558232961156)) (node (lf 103366643761306) (lf 9150593966940080570422) (lf 103366643761306) (lf 103366643761306)) (node (lf 61029942616103) (lf 8191237149027105013768) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440973) (lf 7969885242734605287460) (lf 3440973) (lf 3440973))) (node (node (lf 2214846491) (lf 9371981903129110954012) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177349128326) (lf 125351439925320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958065) (lf 7969786150348663422988) (lf 1958065) (lf 1958065)) (node (lf 3506559) (lf 891820485338775620) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409392645) (lf 868363) (lf 1409392645) (lf 1409392645)) (node (lf 58826892337187) (lf 837764093523214380) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376022039) (lf 5460866824533992112136) (lf 6376022039) (lf 6376022039)) (node (lf 17114775774) (lf 8191048005539336503318) (lf 17114775774) (lf 17114775774))) (node (node (lf 1433745) (lf 622616) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 17046683720) (lf 12953460911) (lf 12953460911)) (node (lf 15101321423) (lf 738665109840494600) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 972862188887408666) (lf 3260715) (lf 3260715))) (node (node (lf 48929945346057) (lf 126454307012636) (lf 48929945346057) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 1035930175722324026) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108012517094375590) (lf 6051198665889813790732) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490145) (lf 999900283486847014) (lf 3490145) (lf 3490145))) (node (node (lf 53328528777241) (lf 622632) (lf 53328528777241) (lf 53328528777241)) (node (lf 99135754527523827993837576) (lf 123152416637004) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2007267) (lf 7231799298206673846292) (lf 2007267) (lf 2007267)) (lf 9060319256))) (node (node (node (lf 188423) (lf 102261695397899) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 94565114150956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286937) (lf 6051198663690790535176) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))) (node (node (lf 2214731785) (lf 1144016568389681176) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 15033253984) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1585320401323098144) (lf 747672311913824264) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3359035) (lf 118759604551712) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 8265006121918684200988) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 954868679756578880) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609034) (lf 828744804203675660) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457387) (lf 909820590197129258) (lf 3457387) (lf 3457387))) (node (node (lf 15235063971) (lf 102259413696552) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 9371972933313251541088) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 747678904554356756) (lf 8523817079) (lf 8523817079)) (lf 954848888546885643)))) (node (node (node (node (lf 155655) (lf 139647305891880) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 125351037075496) (lf 56628540153895) (lf 56628540153895)) (node (lf 696403) (lf 1103489669972656136) (lf 696403) (lf 696403)) (node (lf 1693419988264583256) (lf 6494019607249497178132) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1138699) (lf 1117019160754192486) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 14967087307) (lf 7305586267904576503816) (lf 14967087307) (lf 14967087307)) (node (lf 3162395) (lf 7305793441184017317910) (lf 3162395) (lf 3162395))) (node (node (lf 12013756563) (lf 1117009263874179096) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 1008906378532159542) (lf 16644571321) (lf 16644571321)) (node (lf 107598678076773038304280612) (lf 972878683709308936) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 765702103586127908) (lf 3293511) (lf 3293511))) (node (node (lf 103914386186389) (lf 8412670146501176623132) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182341) (lf 139646433067080) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584176538449985582) (lf 972854491231813644) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375485) (lf 108864000032838) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1204363) (lf 622603) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 105564659515436) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510599237829) (lf 134703462531104) (lf 121510599237829) (lf 121510599237829)) (node (lf 1941693) (lf 7969876226739257507860) (lf 1941693) (lf 1941693))) (node (node (lf 6346382602072256233604) (lf 4832165912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 125357211287616) (lf 16040452263) (lf 16040452263)) (node (lf 6241820701) (lf 101164196823048) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 972862187813208090) (lf 3195173) (lf 3195173))) (node (node (lf 3691192343) (lf 1116978477548240924) (lf 3691192343) (lf 3691192343)) (node (lf 12685107373) (lf 864793387868880954) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 8191246156226359771144) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 828755801064947750) (lf 3391829) (lf 3391829))) (node (node (lf 2080595991) (lf 11543085096) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 1117019159478976584) (lf 48933166964805) (lf 48933166964805)) (node (lf 958547) (lf 999900281742016524) (lf 958547) (lf 958547)) (node (lf 85770966892568) (lf 8781560015069509140550) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 9463472261) (lf 17046683659) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 864785691287486508) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12618104422856315781190) (lf 6051162634893771505672) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3219847) (lf 82467533094934) (lf 3219847) (lf 3219847))) (node (node (lf 1695883) (lf 15435874328) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 15435874380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862815) (lf 8191093033839028895752) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 90166933094432) (lf 3457325) (lf 3457325))) (node (node (lf 48930482233353) (lf 819740898920677404) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 8412724206189379584058) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273498697) (lf 828743704692031500) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391845) (lf 7305793449980110340134) (lf 3391845) (lf 3391845))) (node (node (lf 53330676293657) (lf 15435874344) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829174317131) (lf 1144039658134208588) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023635) (lf 675621314945531924) (lf 2023635) (lf 2023635)) (lf 126452897726488))) (node (node (node (lf 1237127) (lf 1026926277485690944) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 8412724198492798189612) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287332377) (lf 828743704423596040) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260685) (lf 747680008495218710) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 1116998268757737496) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 15301689444) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709958095064) (lf 765686707604766728) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506491) (lf 108856349278240) (lf 3506491) (lf 3506491))) (node (node (lf 12550660251) (lf 9371810766343270563868) (lf 12550660251) (lf 12550660251)) (node (lf 15235326147) (lf 105560230428736) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176132714901618730) (lf 6125012663782550487052) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3309935) (lf 7969885249331675054128) (lf 3309935) (lf 3309935))) (node (node (lf 12013887651) (lf 105557948629032) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 1144037459111002208) (lf 7449731143) (lf 7449731143)) (node (lf 8523800679) (lf 81368021467156) (lf 8523800679) (lf 8523800679)) (lf 85769020735499)))) (node (node (node (node (lf 286739) (lf 1008900880973791243) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 1026937269984591912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1728707) (lf 1103463281961631756) (lf 1728707) (lf 1728707)) (node (lf 136905708437688) (lf 7969786154746709934100) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 614411) (lf 139647305891946) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 12482871354) (lf 7449485359) (lf 7449485359)) (node (lf 14967005339) (lf 675614717875765256) (lf 14967005339) (lf 14967005339)) (node (lf 3293467) (lf 8191246163922941165590) (lf 3293467) (lf 3293467))) (node (node (lf 46731190542357) (lf 1144037459110920216) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957909018) (lf 1144014369366540342) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307497435301) (lf 891787497708175368) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490121) (lf 7453277329477995986980) (lf 3490121) (lf 3490121))) (node (node (lf 121506572181645) (lf 9371900838335818137628) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276495052932) (lf 116555346772040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911055) (lf 6494001588452941152268) (lf 16040911055) (lf 16040911055)) (node (lf 3473789) (lf 1071967774337515594) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 123156845821996) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002018649834406084) (lf 1103490771497566246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975096895) (lf 972858890352525332) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 774704907278172292) (lf 11543085080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605737) (lf 139650862661696) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810645) (lf 909801896485847048) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 7453250302382673575962) (lf 3227943) (lf 3227943))) (node (node (lf 100065692762246) (lf 100066027552796) (lf 100065692762246) (lf 100065692762246)) (node (lf 12684992669) (lf 1008908577555415098) (lf 12684992669) (lf 12684992669)) (node (lf 127008828350631) (lf 8191327221019652587528) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 7969786164642314584102) (lf 3359063) (lf 3359063))) (node (node (lf 6375596055) (lf 1008900880973791272) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 1144050653250650184) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 7305793435686459179020) (lf 974931) (lf 974931)) (node (lf 94567060045848) (lf 999907975907491910) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 10000375941) (lf 100064887128118) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 954857684640268332) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510288981) (lf 630578718783406088) (lf 6510288981) (lf 6510288981)) (node (lf 3449251) (lf 6125057705276382412822) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 837769590141796376) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 123159530176596) (lf 12550856883) (lf 12550856883)) (node (lf 1843297) (lf 6494001586253917896712) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 972868784883023904) (lf 3211569) (lf 3211569))) (node (node (lf 10330573015638421438472) (lf 837755297430192156) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115557171377) (lf 9372062984415078187066) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731273269289) (lf 7453151215494289850380) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539301) (lf 891803992664358950) (lf 3539301) (lf 3539301))) (node (node (lf 87046201075363972919787536) (lf 837769590141796392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 51132458688581) (lf 139646433312844) (lf 51132458688581) (lf 51132458688581)) (node (lf 1728691) (lf 6272586620770541846548) (lf 1728691) (lf 1728691)) (lf 139647305891864))) (node (node (node (lf 22541666230281) (lf 125351037075467) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 7969660047360073564168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7969786155846221561878) (lf 3244303) (lf 3244303))) (node (node (lf 1450129) (lf 123151745351704) (lf 1450129) (lf 1450129)) (node (lf 100617327796375) (lf 136354877866086) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181492323) (lf 765686710423339016) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 972886377069330464) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236565) (lf 1026906483658915868) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 9150539929242110165056) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 7231817308207136849932) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 107764488110142) (lf 3391859) (lf 3391859))) (node (node (lf 55528357437477) (lf 1026926274868150312) (lf 55528357437477) (lf 55528357437477)) (node (lf 1827023) (lf 1144040757645885542) (lf 1827023) (lf 1827023)) (node (lf 7986798647) (lf 81370840039444) (lf 7986798647) (lf 7986798647)) (lf 100059182333963)))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 1117015860944044072) (lf 127005875364007) (lf 127005875364007)) (node (lf 102762974726248130400632900) (lf 972854493581082636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040507) (lf 891813891221798932) (lf 1040507) (lf 1040507))) (node (node (lf 1663115) (lf 85767007469592) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 122060556288154) (lf 693629113566707720) (lf 122060556288154) (lf 122060556288154)) (node (lf 3473693) (lf 738675003700281370) (lf 3473693) (lf 3473693))) (node (node (lf 117108525670533) (lf 819740897712603164) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399583387) (lf 8265096208204882935862) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074083391570215076) (lf 74773770518536) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260747) (lf 882806693040783396) (lf 3260747) (lf 3260747))) (node (node (lf 990895282651873420) (lf 9150593952646429409308) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5302198343) (lf 1035951066443415624) (lf 5302198343) (lf 5302198343)) (node (lf 140203773452495) (lf 7453250294686092181516) (lf 140203773452495) (lf 140203773452495)) (node (lf 3383707) (lf 972886377069330494) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929636) (lf 136350985551916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 9003002018649834291348) (lf 134703328591940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544902398014) (lf 828747003898052630) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 81605370723245044590002182) (lf 12214255640) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 15301640264) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832803997) (lf 6125057697579801018376) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 972878684917268506) (lf 3457321) (lf 3457321))) (node (node (lf 13745439023113) (lf 10469605404) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 1144016568389795898) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805189808295) (lf 1071931485487693832) (lf 135805189808295) (lf 135805189808295)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 12214255656) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 116555346772044) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 5682272796012252938260) (lf 811091) (lf 811091)) (lf 100064618266648))) (node (node (node (lf 13221666949) (lf 1008908580441292858) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 94565114118188) (lf 1417261) (lf 1417261)) (node (lf 6510288969) (lf 630578721601978376) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 7969732112650693017622) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 1144014369366392856) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (node (lf 53332555800609) (lf 7305658325498614562824) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359031) (lf 96764002959392) (lf 3359031) (lf 3359031))) (node (node (lf 10404224882845128286218) (lf 8412553052910864777244) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12953518256) (lf 1026926274868215872) (lf 12953518256) (lf 12953518256)) (node (lf 66527500509225) (lf 8781316788803793485836) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457383) (lf 792726999885283370) (lf 3457383) (lf 3457383))) (node (node (lf 2886000675) (lf 954863182198259752) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285601153036) (lf 9150593983432754987092) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958549) (lf 7969687075554907602964) (lf 958549) (lf 958549)) (lf 10470121500))) (node (node (node (lf 79791760533807327459983364) (lf 116555346771979) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 105565330604086) (lf 103915460010125) (lf 103915460010125)) (node (lf 136904298930389) (lf 675614713043927048) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 891813891356016662) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 136347495497752) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685179542) (lf 139654620758136) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15504007363) (lf 7305703361494888349704) (lf 15504007363) (lf 15504007363)) (node (lf 3506497) (lf 6494001601647080685604) (lf 3506497) (lf 3506497))) (node (node (lf 51129237069837) (lf 954848888547278876) (lf 51129237069837) (lf 51129237069837)) (node (lf 55530236715075) (lf 9150620994035402981440) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941733) (lf 738667307118886924) (lf 1941733) (lf 1941733)) (node (lf 3408249) (lf 12348883006) (lf 3408249) (lf 3408249))) (node (node (lf 125905692565667) (lf 123151745351720) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 666607519896076296) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 7231862348601457147924) (lf 16712130743) (lf 16712130743)) (lf 123151745089547))))) (node (node (node (node (node (lf 155653) (lf 136348502523944) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 139646433034280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1843345) (lf 747672313188892680) (lf 1843345) (lf 1843345)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 79174032212100) (lf 1144039658134208523) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486540) (lf 125356540198966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16644833497) (lf 828744803935240200) (lf 16644833497) (lf 16644833497)) (node (lf 3277079) (lf 891795194289569814) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 1008922871206674456) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 9150449851752004452406) (lf 136352328261814) (lf 136352328261814)) (node (lf 59930430971941) (lf 101164197068808) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162439) (lf 6494019616045590200356) (lf 3162439) (lf 3162439))) (node (node (lf 10478164982626875818004) (lf 1116978477548535836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 97926090784102505085681668) (lf 126450682921032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076833839) (lf 76969974956044) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539321) (lf 107764488405060) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1204359) (lf 1105992) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1144050653250650152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311307530437) (lf 1103489670912180246) (lf 119311307530437) (lf 119311307530437)) (node (lf 1711434936395595868) (lf 891794094777942036) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 80999653353768227677749252) (lf 327704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 12885524544) (lf 16040468655) (lf 16040468655)) (node (lf 6510321741) (lf 747672307484590088) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 84666556350490) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 1008892084880736284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 8486529194683838267446) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 57731273252903) (lf 882780300735184904) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 891802893152731172) (lf 3457357) (lf 3457357))) (node (node (lf 2214846487) (lf 1116978477548781596) (lf 2214846487) (lf 2214846487)) (node (lf 126457193447558) (lf 1117018059967332424) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941681) (lf 792710507210866700) (lf 1941681) (lf 1941681)) (node (lf 3539327) (lf 8191327254005001420868) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483134469) (lf 1138794) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 837764093791649836) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375923735) (lf 5534653800828964536328) (lf 6375923735) (lf 6375923735)) (node (lf 17114710238) (lf 747680004065984534) (lf 17114710238) (lf 17114710238))) (node (node (lf 1695889) (lf 14227767320) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 14227767372) (lf 12953460909) (lf 12953460909)) (node (lf 17114603743) (lf 7231862342004387381256) (lf 17114603743) (lf 17114603743)) (node (lf 3309867) (lf 882795691481792544) (lf 3309867) (lf 3309867))) (node (node (lf 18143619751945) (lf 10469851164) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251527134608588390430) (lf 102261695545402) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1108016365720617126) (lf 6124985642184786214924) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 101166210678822) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777233) (lf 14227767336) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101532535098123534344) (lf 1117015860944044108) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2007251) (lf 7305586274501646270484) (lf 2007251) (lf 2007251)) (lf 116557292929048))) (node (node (node (lf 319495) (lf 102263910383674) (lf 319495) (lf 319495)) (node (lf 11068262641749675245580) (lf 1116987273641558060) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8120901657) (lf 6124985639985762959368) (lf 8120901657) (lf 8120901657)) (node (lf 3178765) (lf 747680005676646422) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 105557948629016) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321437) (lf 8781397851398063046664) (lf 15101321437) (lf 15101321437)) (node (lf 3391803) (lf 122058139484192) (lf 3391803) (lf 3391803))) (node (node (lf 10537361555) (lf 8486367050803601473564) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 1008911876090331200) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133265261609002) (lf 7969669056758351577100) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506539) (lf 101166881423408) (lf 3506539) (lf 3506539))) (node (node (lf 11476983971) (lf 102261695397928) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 765693303332274196) (lf 8121147495) (lf 8121147495)) (lf 1008892087766876188)))) (node (node (node (node (lf 155659) (lf 11543085067) (lf 155659) (lf 155659)) (node (lf 30239724199971) (lf 126450682921000) (lf 30239724199971) (lf 30239724199971)) (node (lf 1745107) (lf 891787500862357512) (lf 1745107) (lf 1745107)) (node (lf 1693419988130267224) (lf 7969759133148945661972) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 106507) (lf 1144040758518464614) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 139650191573046) (lf 3288719403) (lf 3288719403)) (node (lf 14967087259) (lf 7453160220494521352200) (lf 14967087259) (lf 14967087259)) (node (lf 3195163) (lf 8191237156723686408214) (lf 3195163) (lf 3195163))) (node (node (lf 14161240211) (lf 1144030862041055256) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1026920777310076982) (lf 1531963) (lf 1531963)) (node (lf 107598678076771388835266596) (lf 999900281473581064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663))) (node (node (lf 103914386186381) (lf 8486457122796149047324) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358554259650) (lf 1008922871206674504) (lf 125358554259650) (lf 125358554259650)) (node (lf 13503584176538181550126) (lf 6493992581253686394892) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391869) (lf 1071965575314260038) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1335435) (lf 14227767303) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 11543314476) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510599237781) (lf 1103489671851704356) (lf 121510599237781) (lf 121510599237781)) (node (lf 1810621) (lf 7969885233938512265236) (lf 1810621) (lf 1810621))) (node (node (lf 702640716170477700) (lf 123151745089560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (node (lf 6241755165) (lf 74770951700488) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 6493992588950267789338) (lf 3227941) (lf 3227941))) (node (node (lf 84022336846697872777953286) (lf 1144000075715117084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107357) (lf 9150449853951027707962) (lf 12685107357) (lf 12685107357)) (node (lf 108203214755541699262988326) (lf 891787499989942280) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424597) (lf 828759099599880230) (lf 3424597) (lf 3424597))) (node (node (lf 4228112411) (lf 819749693805658152) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 1144040757645852744) (lf 57729259987013) (lf 57729259987013)) (node (lf 958515) (lf 101164465848332) (lf 958515) (lf 958515)) (node (lf 85771235328024) (lf 8191327255104513048646) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 10000343173) (lf 17046790270) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 864785691555921964) (lf 102816082665643) (lf 102816082665643)) (node (lf 12618104422856315781142) (lf 6124949611188743929864) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3252619) (lf 891795194289324054) (lf 3252619) (lf 3252619))) (node (node (lf 1302663) (lf 868376) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 868428) (lf 1466419) (lf 1466419)) (node (lf 17114587343) (lf 738665112659066888) (lf 17114587343) (lf 17114587343)) (node (lf 3506477) (lf 792724797103849504) (lf 3506477) (lf 3506477))) (node (node (lf 10330573015638421454868) (lf 819740899189112860) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 175926223028272) (lf 1026922976736215098) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273498665) (lf 666609714825691148) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424613) (lf 7453376409769309945894) (lf 3424613) (lf 3424613))) (node (node (lf 87045020344130017658339344) (lf 868392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12175202411205714526218) (lf 126450951569484) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023603) (lf 693635708623208468) (lf 2023603) (lf 2023603)) (lf 126453166161944))) (node (node (node (lf 1368199) (lf 1035933476740448320) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 1026915280154820652) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426865737) (lf 666607515802435592) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 6494019608349008805910) (lf 3293453) (lf 3293453))) (node (node (lf 1187981) (lf 1144019866924613656) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 136354743648356) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859683) (lf 7305676339897124077576) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 891820483057057824) (lf 3211583) (lf 3211583))) (node (node (lf 12550627475) (lf 85767007830044) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 1116998268757835840) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 6272586616372495335436) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 891809490222497840) (lf 3342703) (lf 3342703))) (node (node (lf 15235113123) (lf 105558217064488) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 1040503) (lf 882786895388737556) (lf 1040503) (lf 1040503)) (lf 94567328481320)))) (node (node (node (node (lf 548899) (lf 1008900883859898412) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1035944469373550632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728659) (lf 76973665943564) (lf 1728659) (lf 1728659)) (node (lf 1121531563521802424) (lf 792714905257377812) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155211) (lf 85764591550488) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (node (lf 14966939803) (lf 8781325793804024987656) (lf 14966939803) (lf 14966939803)) (node (lf 3375389) (lf 891795196571336726) (lf 3375389) (lf 3375389))) (node (node (lf 83418980732527781374738436) (lf 139646433312792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957843482) (lf 954863182198439990) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1099008066820260036) (lf 909801896486092808) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162443) (lf 7969786163542802956324) (lf 3162443) (lf 3162443))) (node (node (lf 846763051944411276) (lf 8412724189696705167388) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276495052932) (lf 1117009263874179144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911023) (lf 828753600296828940) (lf 16040911023) (lf 16040911023)) (node (lf 3506557) (lf 118759604682840) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 125355869110316) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002018649834406036) (lf 134703463465030) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438225983) (lf 999880488116797460) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647185) (lf 94562832187416) (lf 647185) (lf 647185)) (node (lf 26941055115281) (lf 622664) (lf 26941055115281) (lf 26941055115281)) (node (lf 1810589) (lf 972852292208558088) (lf 1810589) (lf 1810589)) (node (lf 3309863) (lf 7305703371390492999706) (lf 3309863) (lf 3309863))) (node (node (lf 100066162565254) (lf 102265050841116) (lf 100066162565254) (lf 100066162565254)) (node (lf 864795044787617948) (lf 1026922976333332538) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 135805726941383) (lf 972852293282758664) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 8191147093527231856678) (lf 3424599) (lf 3424599))) (node (node (lf 6375858207) (lf 1026915279751708712) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 1008922871206674508) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 7969885229540465754124) (lf 974899) (lf 974899)) (node (lf 94560952975371) (lf 8781650087062056714310) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 11074117765) (lf 1144014369366392843) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654346) (lf 1008900880974020652) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5973385289) (lf 7305541231908302716936) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 6272631657866327261206) (lf 3514795) (lf 3514795))) (node (node (lf 1695903) (lf 864791188308672536) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 125358553464916) (lf 12282388643) (lf 12282388643)) (node (lf 53332690051161) (lf 828753600028393480) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244337) (lf 91266444738592) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 837755297698627612) (lf 1269787) (lf 1269787)) (node (lf 106115490054320) (lf 105558217130048) (lf 106115490054320) (lf 106115490054320)) (node (lf 66527500738633) (lf 7969660049559096819724) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359079) (lf 8781559997477323096102) (lf 3359079) (lf 3359079))) (node (node (lf 87046201075363972785569808) (lf 864791188308672552) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 42336231399437) (lf 1144050653250650188) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019663920054450) (lf 693635710636474388) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 85770966990876))) (node (node (node (lf 40134926016521) (lf 7114162187) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511141) (lf 1144008871808679980) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287234073) (lf 8191020976244990836744) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 792716004769005590) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 125351037042712) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 139653412798566) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15504023779) (lf 828759097586614280) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 999907975236206624) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236557) (lf 1035913683047874588) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 8486511185782886891584) (lf 15235375299) (lf 15235375299)) (node (lf 7315693645) (lf 7305604284502109274124) (lf 7315693645) (lf 7315693645)) (node (lf 3506547) (lf 108863999754302) (lf 3506547) (lf 3506547))) (node (node (lf 55528357404677) (lf 1116998268757737512) (lf 55528357404677) (lf 55528357404677)) (node (lf 1958095) (lf 9372063008604333998182) (lf 1958095) (lf 1958095)) (node (lf 974903) (lf 6272631656766815633428) (lf 974903) (lf 974903)) (lf 102263909990440)))) (node (node (node (node (lf 1204357) (lf 12482723851) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 1035953265466703912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726248130400632852) (lf 675621316220600340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007723) (lf 972878684514615316) (lf 1007723) (lf 1007723))) (node (node (lf 1155085) (lf 1035913683047514136) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 12483117114) (lf 7449468967) (lf 7449468967)) (node (lf 120960373571738) (lf 7305604282303086018568) (lf 120960373571738) (lf 120960373571738)) (node (lf 3490077) (lf 747682203089240090) (lf 3490077) (lf 3490077))) (node (node (lf 85771907383428) (lf 837755296490520604) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 8486457137089800208438) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099008066820014244) (lf 1071931485487349768) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293515) (lf 891813892295540772) (lf 3293515) (lf 3293515))) (node (node (lf 8117414155484147122316) (lf 9371954881531346681884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6912811079) (lf 123152416637000) (lf 6912811079) (lf 6912811079)) (node (lf 1144045712428351662) (lf 7969759128750899150860) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3408255) (lf 108858631045182) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409359877) (lf 15436177510) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331929608) (lf 139649520484396) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6376071239) (lf 1103500669249847366) (lf 6376071239) (lf 6376071239)) (node (lf 140204310388959) (lf 693636810148102166) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1187979) (lf 12482723864) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 15435874376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 6272631650169745866760) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 101165405372442) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346069) (lf 116558702215196) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823350956079) (lf 954865381221695546) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108016365720846534) (lf 5534689831825006821388) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375457) (lf 891813892429758502) (lf 3375457) (lf 3375457))) (node (node (lf 122056462254230) (lf 12482723880) (lf 122056462254230) (lf 122056462254230)) (node (lf 57730333745161) (lf 1117009263874179148) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 675621310113693716) (lf 679987) (lf 679987)) (lf 9060286488))) (node (node (node (lf 13221798021) (lf 1026922976333217803) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1116987273641525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120967257) (lf 5534689829625983565832) (lf 8120967257) (lf 8120967257)) (node (lf 3211529) (lf 738672809240461334) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 864793387331960856) (lf 1140957193) (lf 1140957193)) (node (lf 837769598262853778) (lf 139652204838996) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1585320401457348696) (lf 7453232278088559411208) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408183) (lf 12348538912) (lf 3408183) (lf 3408183))) (node (node (lf 10404224882845061103626) (lf 864776895194464284) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115490054320) (lf 1035933474257174592) (lf 106115490054320) (lf 106115490054320)) (node (lf 61030211084331) (lf 6051207673089068548108) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 101166478770218) (lf 3359083) (lf 3359083))) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939107644646129676) (lf 9371954912317672259668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2040053) (lf 8191048004439824875540) (lf 2040053) (lf 2040053)) (lf 819740903416971292))) (node (node (node (lf 79791760605864921497911300) (lf 123152416636939) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 12214403126) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354476007636) (lf 6051207670890045292552) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227925) (lf 972878684648833046) (lf 3227925) (lf 3227925))) (node (node (lf 10134659219) (lf 139646433034264) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 837769591081353270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504007331) (lf 7969786148149640167432) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 828753601907441700) (lf 3522881) (lf 3522881))) (node (node (lf 18143888187405) (lf 1008892084881031196) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 9372062987713613070400) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941677) (lf 747674506507845644) (lf 1941677) (lf 1941677)) (node (lf 3424633) (lf 130854232637502) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565637) (lf 125351037042728) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 1103464381204840456) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 7969732111551181389844) (lf 17114783975) (lf 17114783975)) (lf 125351036780555))))) (node (node (node (node (node (lf 286725) (lf 136348770959400) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 116553870311464) (lf 125355869642884) (lf 125355869642884)) (node (lf 15034073232) (lf 74774642933768) (lf 15034073232) (lf 15034073232)) (node (lf 13872496543863466164312) (lf 747678906165018644) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9664798854) (lf 1144039659006836836) (lf 9664798854) (lf 9664798854)) (node (lf 8707709974640019669132) (lf 126456051843126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354476007636) (lf 675614715057192968) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293463) (lf 972859988790198294) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 1035944469373550616) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 100060658991158) (lf 16644513974) (lf 16644513974)) (node (lf 57731139018789) (lf 882806691161735176) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 7305676355290286866468) (lf 3211591) (lf 3211591))) (node (node (lf 10478164982626875817996) (lf 1144000075715411996) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 97926681115941660810297348) (lf 7114162248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438291503) (lf 882782497342226444) (lf 69826438291503) (lf 69826438291503)) (node (lf 3187075) (lf 1071964475802632260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 589835) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 100067101294636) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307530389) (lf 7852245024) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007229) (lf 81370840285204) (lf 2007229) (lf 2007229))) (node (node (lf 81000833945388945089052676) (lf 100059182333976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 116561118134336) (lf 11745452199) (lf 11745452199)) (node (lf 6510321693) (lf 765686706262507528) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 882790193923620890) (lf 3277089) (lf 3277089))) (node (node (lf 116558702747780) (lf 1026906483658653724) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816283967642) (lf 9371981917422762115126) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029808136231) (lf 7453376393276635529224) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 972867686445547556) (lf 3490125) (lf 3490125))) (node (node (lf 4228128799) (lf 1144000075715657756) (lf 4228128799) (lf 4228128799)) (node (lf 126457663250566) (lf 1144039658134208584) (lf 126457663250566) (lf 126457663250566)) (node (lf 15973843120) (lf 882806691430170636) (lf 15973843120) (lf 15973843120)) (node (lf 9059893259) (lf 972885278631592004) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 4630618117) (lf 16643981323) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 8486340038001930223660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7986733079) (lf 5682227753418909384712) (lf 7986733079) (lf 7986733079)) (node (lf 3187075) (lf 792716001010778134) (lf 3187075) (lf 3187075))) (node (node (lf 1302667) (lf 15033171992) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 15033172044) (lf 11879686289) (lf 11879686289)) (node (lf 15101321375) (lf 7305649318299359805448) (lf 15101321375) (lf 15101321375)) (node (lf 3326251) (lf 891802890870751264) (lf 3326251) (lf 3326251))) (node (node (lf 48930482233365) (lf 136349911810076) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251522628260181950494) (lf 8486457139288823463994) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539297) (lf 1071957877524906022) (lf 3539297) (lf 3539297))) (node (node (lf 53330676293661) (lf 15033172008) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101532535098123517960) (lf 1144037459110920268) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2007219) (lf 7969669061156398088212) (lf 2007219) (lf 2007219)) (lf 123154631229464))) (node (node (node (lf 581639) (lf 1116994971498381370) (lf 581639) (lf 581639)) (node (lf 11068532859376786292772) (lf 1144008871808434220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287332425) (lf 6272559592575707807752) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 7305658333195195957270) (lf 3195149) (lf 3195149))) (node (node (lf 3288604689) (lf 105558217064472) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 139653010145376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321433) (lf 6494019600652427411464) (lf 15101321433) (lf 15101321433)) (node (lf 3440955) (lf 12348882976) (lf 3440955) (lf 3440955))) (node (node (lf 12550643867) (lf 864776897476165660) (lf 12550643867) (lf 12550643867)) (node (lf 13624713411) (lf 1026926274868248640) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176133265261412394) (lf 675616916899020812) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162479) (lf 101166881767472) (lf 3162479) (lf 3162479))) (node (node (lf 12013854883) (lf 1116994970222805032) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 9371981940512506298464) (lf 7449731147) (lf 7449731147)) (node (lf 991351) (lf 792714901499150356) (lf 991351) (lf 991351)) (lf 1026906483658555403)))) (node (node (node (node (lf 286731) (lf 11543863340) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 136347495530536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916739) (lf 1103490769484300296) (lf 14295916739) (lf 14295916739)) (node (lf 136905775325369) (lf 765693307493105684) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 221195) (lf 136348770959466) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (node (lf 14832722075) (lf 7969669054559328321544) (lf 14832722075) (lf 14832722075)) (node (lf 3244315) (lf 882787997316579350) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 1035951066443415576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 100062672257078) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076773038304034852) (lf 101164197412872) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375433) (lf 792723698531827748) (lf 3375433) (lf 3375433))) (node (node (lf 121506572230797) (lf 954848890023739420) (lf 121506572230797) (lf 121506572230797)) (node (lf 116561454579844) (lf 1026937269984591944) (lf 116561454579844) (lf 116561454579844)) (node (lf 110621361574202983892762670) (lf 7969732107153134878732) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3416479) (lf 999910180299456586) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 14227767307) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 11543347244) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311307415701) (lf 1103490771363348516) (lf 119311307415701) (lf 119311307415701)) (node (lf 134156258083004) (lf 8191246162823429537812) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 774698310208405636) (lf 126450682626072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365801) (lf 12885770304) (lf 26941189365801) (lf 26941189365801)) (node (lf 12839366271999003951132) (lf 882780298318970888) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3162407) (lf 7305649328194964455450) (lf 3162407) (lf 3162407))) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559213) (lf 102259682246714) (lf 12953559213) (lf 12953559213)) (node (lf 131407143526599) (lf 8781541966586139164680) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 792724798043455526) (lf 3473749) (lf 3473749))) (node (node (lf 6375596059) (lf 94562832187432) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 136347495776328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007735) (lf 1071957875780075532) (lf 1007735) (lf 1007735)) (node (lf 9060024344) (lf 972886378143219782) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 11074084997) (lf 1026920777309929483) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 864785693569187884) (lf 102815948431523) (lf 102815948431523)) (node (lf 12618104419557378146326) (lf 6272523563778688778248) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3318163) (lf 972859988789952534) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 16643981336) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 16643981388) (lf 3959873587) (lf 3959873587)) (node (lf 17114587295) (lf 8781388844198808289288) (lf 17114587295) (lf 17114587295)) (node (lf 3522861) (lf 101166210138144) (lf 3522861) (lf 3522861))) (node (node (lf 10330573011789929414664) (lf 7822239228152575868956) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028256) (lf 9371981919621785370682) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755017) (lf 7231790286609372577804) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457381) (lf 7969885243834116915238) (lf 3457381) (lf 3457381))) (node (node (lf 87046200935750735069642768) (lf 16643981352) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12175328513094792527882) (lf 1144040757645852748) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859795) (lf 6051225691885624573972) (lf 1859795) (lf 1859795)) (lf 136348502523928))) (node (node (node (lf 1630343) (lf 116553870278663) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 9150611975841031946284) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972287513) (lf 7231790284410349322248) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 7969759134248457289750) (lf 3162383) (lf 3162383))) (node (node (lf 11879456905) (lf 5100863512) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 139653278580836) (lf 135802102669479) (lf 135802102669479)) (node (lf 6913040483) (lf 7969759126551875895304) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 999906875724562464) (lf 3309887) (lf 3309887))) (node (node (lf 6862900449933387776138) (lf 954848888547246108) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 1144019866924712000) (lf 14161600707) (lf 14161600707)) (node (lf 7315742821) (lf 828747003226963980) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 972874283515314224) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 954868679756480552) (lf 1351717) (lf 1351717)) (node (lf 1695947) (lf 1117018059967381604) (lf 1695947) (lf 1695947)) (node (lf 8523800631) (lf 891794094777696276) (lf 8523800631) (lf 8523800631)) (lf 327691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915282369413164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 1117009263874179112) (lf 100617059360931) (lf 100617059360931)) (node (lf 1744981) (lf 891789699885613068) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 101165002375188) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269899) (lf 10469212184) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (node (lf 122060556353738) (lf 693629111553441800) (lf 122060556353738) (lf 122060556353738)) (node (lf 3391773) (lf 972859989864153110) (lf 3391773) (lf 3391773))) (node (node (lf 10182981046451145187332) (lf 774704900767809564) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11585104749883086422042) (lf 1008906378532192310) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1099008066820260004) (lf 972852292208803848) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195211) (lf 792723701350400036) (lf 3195211) (lf 3195211))) (node (node (lf 990878240020267148) (lf 8486511165991677591580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358554259588) (lf 1144030862041055304) (lf 125358554259588) (lf 125358554259588)) (node (lf 17114718415) (lf 7305658327697637818380) (lf 17114718415) (lf 17114718415)) (node (lf 3539325) (lf 122058139566174) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7158066364012550996100) (lf 15301640203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 126455380754476) (lf 57727112224777) (lf 57727112224777)) (node (lf 9002984002601856041108) (lf 134704671424600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529118) (lf 693636808134836246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 385055) (lf 1035922479140667416) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 14227767368) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101305045) (lf 999873890375434248) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 7969786158045244817434) (lf 3326247) (lf 3326247))) (node (node (lf 819742003734659206) (lf 105563585773596) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 1035930175722291258) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726941351) (lf 8781623031379431981064) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178845) (lf 792724800862027814) (lf 3178845) (lf 3178845))) (node (node (lf 10671579287) (lf 1035922479140667432) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745221) (lf 1026937269984591948) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007715) (lf 891789699013197836) (lf 1007715) (lf 1007715)) (node (lf 1105944) (lf 1071975465952804952) (lf 1105944) (lf 1105944)))) (node (node (node (lf 13221601413) (lf 864793392365174842) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 1026915279751938092) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8120901717) (lf 7969624018563054534664) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567))) (node (node (lf 1695919) (lf 100060390408216) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 126458065109076) (lf 12282388627) (lf 12282388627)) (node (lf 53332690051105) (lf 747672309095251976) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260721) (lf 891806189405683744) (lf 3260721) (lf 3260721))) (node (node (lf 85231410240267290920763402) (lf 7822257242551085383708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953551032) (lf 954868679756546112) (lf 12953551032) (lf 12953551032)) (node (lf 66527500738601) (lf 8191020978444014092300) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408231) (lf 972868785957175334) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 100060390408232) (lf 2617548835) (lf 2617548835)) (node (lf 51132458688525) (lf 8486511196778003169364) (lf 51132458688525) (lf 51132458688525)) (node (lf 991349) (lf 7231817312605183361044) (lf 991349) (lf 991349)) (lf 85771235426332))) (node (node (node (lf 40134926082057) (lf 139646433067019) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511117) (lf 9372062976718496792620) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526963769369) (lf 666607518621007880) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 101165136592918) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 126450682888216) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685277862) (lf 16643981418) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15369789635) (lf 792708305369038856) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 108858631045152) (lf 3440961) (lf 3440961))) (node (node (lf 51129505521691) (lf 1116978477548503068) (lf 51129505521691) (lf 51129505521691)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 7453178237092054122508) (lf 7315693613) (lf 7315693613)) (node (lf 3252619) (lf 111063023042622) (lf 3252619) (lf 3252619))) (node (node (lf 10773096719422698307588) (lf 5100863528) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893198023) (lf 1144050653250650218) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 6493992585651732906004) (lf 17114800375) (lf 17114800375)) (lf 105562444922920)))) (node (node (node (node (lf 1335429) (lf 12483387450) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 1117018059967332392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102762974726246480931749908) (lf 693635714730115092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007675) (lf 999900282278887444) (lf 1007675) (lf 1007675))) (node (node (lf 24740957921293) (lf 85769020735512) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (node (lf 122059885199514) (lf 7969687068957837836296) (lf 122059885199514) (lf 122059885199514)) (node (lf 3522845) (lf 765696601867157530) (lf 3522845) (lf 3522845))) (node (node (lf 954848892909928580) (lf 864776894657396764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103366643826858) (lf 9150539923744552026166) (lf 103366643826858) (lf 103366643826858)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 101166076461092) (lf 3342667) (lf 3342667))) (node (node (lf 990895282651824268) (lf 1026906484061798428) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217785703672605851654) (lf 1117015860944044104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 765688909446594572) (lf 1958125) (lf 1958125)) (node (lf 3441023) (lf 118754235842622) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483101701) (lf 868359) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331913224) (lf 819749695013699628) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6376071191) (lf 134703462809670) (lf 6376071191) (lf 6376071191)) (node (lf 140204243271902) (lf 7305604289999667413014) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1187975) (lf 12885426200) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681310224) (lf 868424) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8523620447) (lf 6493992579054663139336) (lf 8523620447) (lf 8523620447)) (node (lf 3195179) (lf 972862187813453850) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768329) (lf 123155772080156) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956063) (lf 1008908577555447866) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108016365720846502) (lf 5682263784414951669772) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408225) (lf 909828290939273254) (lf 3408225) (lf 3408225))) (node (node (lf 35736342749209) (lf 12885426216) (lf 35736342749209) (lf 35736342749209)) (node (lf 12101532535098123534404) (lf 1144030862041055308) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 111830139851395718072385586) (lf 6493929535256949604372) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 4832034827))) (node (node (node (lf 1105927) (lf 1026922978950807610) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1144008871808401452) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288921) (lf 5682263782215928414216) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 6272640665065582018582) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 102259413696536) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600517664) (lf 7969741112153366380552) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 107764488110112) (lf 3424567) (lf 3424567))) (node (node (lf 102815008792731) (lf 864776895462899740) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 1116998268757803072) (lf 4765294659) (lf 4765294659)) (node (lf 59930564976683) (lf 6272568601973985820684) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 101166479114282) (lf 3391851) (lf 3391851))) (node (node (lf 11476967587) (lf 1144014369366392872) (lf 11476967587) (lf 11476967587)) (node (lf 12249124504285601103884) (lf 1144030862041235540) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2007269) (lf 693635713455046676) (lf 2007269) (lf 2007269)) (lf 837755301926486044))) (node (node (node (lf 79791760605869320014209030) (lf 1035953267949748324) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6936768500368374268044) (lf 12214435894) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15034163412) (lf 6124994647185017716744) (lf 15034163412) (lf 15034163412)) (node (lf 3326229) (lf 999900282413105174) (lf 3326229) (lf 3326229))) (node (node (lf 10403094675) (lf 116553870311448) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 837769591349788726) (lf 136902151184567) (lf 136902151184567)) (node (lf 1035953273856082082) (lf 8191147077034557440008) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))) (node (node (lf 51129505521685) (lf 1026906483658948636) (lf 51129505521685) (lf 51129505521685)) (node (lf 55530505183301) (lf 116553870311496) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676909) (lf 765688905285763084) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 891820490707484740) (lf 3449251) (lf 3449251))) (node (node (lf 94569074278532) (lf 126450682888232) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 675614719150833672) (lf 16040714439) (lf 16040714439)) (node (lf 17114783927) (lf 738671709728833556) (lf 17114783927) (lf 17114783927)) (lf 125353654517800))))))
set_option maxRecDepth 524288 in
private def p31518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18520b7c09702dd0e9603783a4874f01bc1d350fd8bf218427f1c36d1fc53f060368fc0a1f7052c0e746cb8ede1b2a87cc22d217d42060729080832f0cbc1404195832e18b40ca50b1835a019417090b08c670d2c15e43a980de0ea2305c6330c1543de83c86ef8e761bba38fc6f10e3d1a2e3c3868aa1eb02340708263008a0292879c0f7027204b2878c097037243aa7ebc0991fad19d6154859c810b01a40278084817719d405d5055809601a482a50ef809e3f7a876c0f307e20362875c0f321ab0fcc06c408980a20222341c0d9005604c2339c0610176018433987770d06435409650e986960732873c7050cb5435e1b190d6a1cb03cc06c46af8d5e02ea822c2952089438e07990e08e2f1e2438b50e181320a8406c466f80c202ec33787870cb601f400390cea1bf0b1c06c50dd8b062d0a35ac06d0546036233bc2e10d69163605d86770e761dac2c650d381ca0f8c86950db81ca0fa429290d2a1b303b414446798cf202ea86bc561079d02b606080c70159435616f821ca1a708e41da864d80c21932868c66f0175433e10382108ee71e3c3b985be93a70ce44e950cd86ca10bc1c750cb80b20472864c061045200fc03c50c7858a0d62862c65f0da9430e09f80e3045a0a3c35a50c180c201041dd807aa17f0d2c15f50538c6a163235ac06120f21cec35a820f0026001c829507980c2198c34390788d5f1abc1095059817641640e9505d802e02ec82e86488d8b1cec362505f8132417a85ec0fd217504ce0358132a17701ac0dd8130a173077c142470d8de21c3285bc1df03fd19c633880baa16b181418350b38cbe19a2858c0fb0259091e1878246a08301b482050af8122091a84ac5d7212942b61598350a1570ce41a646e58f1e1b92854c2c503fd0e8603783f106ca0e82336c6c50e7619b2853c77d0ded42964668ad92147044c4a250a18546087284fc609213b18943bd878f0f191aee3b786baa13701ac07e8132a133168c1ac46558caa1cc2820c2a32081425e7ff84dea12b178c30450938b02169a3bec77f0ef9424633b80ba8e571e3c395463b8bda12fc31d508f8a923f52846c2cf06820c4a3ccc79b0f3240b233dc67b0f121972845c3f501b1193e074864ea11307740ff46bd8f0e1af2843c06901e2021a842c1db0a4e0852359c7770d65420e352865f8eee197a09ac06b02694206032822d210141d609f81cc8dc71e6c37140af812a02ba35fc6bf20ea0aea840c03d00f1199e3c486668da31b4415d46598cb218ea83fc5d70cb240b283dc6b120df1e2435f46afa0de1aca328c06520f5193e04a804b0155191e38680bb0ca219e2004c6af0d6a191c327865b0e160022384c6730175193605d866f0ce6191c326865b0e120026004807ca0fb1ddc384507b83b6084283cc079000a04b283bc0a50572199c83ac7890da502060268080a0e7026c1f780d88d0b1a1405d50718eee1a0a837c7770ce51a1633a868502591b6632786d8801300241cf506d8b0628da340c7870d01192e031864aa0d7018c01f80e3027e41a603c90438176410c32d46918ed21a42833c09501da02ba832c0950159413e82786aea0c706ac09650618f0e1aba346c7890d19417e0ef82588e0b1e1c382505d8f1219c282dc6a1039d416682186a0a0af0304165464b81f602ec338864b0d1a056282ac0e90101414e096807920a31a04827c7870cb54136351904b8f1219ea824c64f0d69411e3ce875f8f1e1d7a103c6b50176193c33b42018402007c103504583b6083a368c0bb0da2410e3c3866ea083077410e503f885e048a81ec5e30c723f34303503b804240e601a81fea06f014404150358bd640ce31c86598f3219643c5c78b0c493f3e2f18fce8dc3164432046578cae1b820f3c1e703d2175232ac6550f0540c625381c309bd40be2f2854f0c0d40b62f1901ca03f035c26844e18c4a138480f878ca05717ec2ee82ff0c2940a63a186550df60d3a813cfe5006d40962f7863aa047072c1a75021869e0b9437986db8f361b6a80fc78f0e7d407630d863aa037175c3054e6582560b92396c77f0e59397e2fb86409c7338e4732830f1cbd1a2632a8688a03301dc2318c8ea02f18ac1ac46118bba1842329c6530dbe0b9280ac44b20271ca4399c79b0e654046190832305b2094a807d00b0ba9403616482c301b1402e018803309fd40260f682a904a5401e2fa845f02561132802c3310c5d400e1538252a00313747ffc77d0efe1d027fec5ef06760b8a7fdc5db08aa102c20d4ff9803a00cc1c74ff780b60e5a7faca07177a155c5db4ff3823a00c41014001800e0004147821105761abc3c386d09fe30cac1924fef865e18ba7f6c06f07411a163b486849fd7032c06880369fd317642878fe78c4a1d343bf87909fcb07840f185d49fc701bc1fb83a08c2f17e430b4fe180d2020230cc5dd0c313f7e03480ef01093f76272862e87470fc403783650745020e03480f101053f6e1f883a09fb318941a6878d0f1e1bd27ebc2a904a93f562eb86090a163f4e3bd874b8f1e1d2a7e8c6250d961dbc3c94fcf8c1218e47e6c7791f971e6c3cc4fc98bae179c232860a9f8f175c2f4860a9f8b103c20880369f87187c167833706213f060f282a704493efe22d8fba96b311742308b589f7b11742308b0a8477082c11d46078bae181a7ddc39d077d) (ReplayFast.packedGroup 6 0x45cc0c451dd84f203ac05751db8c5618a40cc51d985a60c7a8ebc3411f8e3f3480e51d589de142a8e9c40b08a610728e8c7550e911e8e3a187a2a39f12dc31751cd896e10ca8e5c5fb0c25049e07f816e8243049c00e8120a393103421951c786da0ea28e2c74d0ec1470e2bd862ea38317748dfc333072f15f4317438d871a00841cb51bd86ce0e3a8ddc6110b92145a8dcc7310f1946de259840d086946d62b79186a3671cac3a585090b76106a8d8c4a907060f728d7c40d087146b619c8314a35711cc80d51a98e421cfa2b3c78b0eba159a8d3c72d083546963b887630ad1468e2e785170a2a01741b4838ea34312d48cfc1670931467639887832035466e396841ca333178c80d519789f213dc01b517f894e45fa8cac40d092d437e16090dea3270cac31751778b32165c8bb51918b3203628c7d0a7069d463622b9180a3171d8c3b85189a13a181a8c3c093012245d28c2c5d90ee1460e3be8760a303427480d517f811e02348bec1c7030d45ee3be901aa2f30fcc8bbc40501b145d62788568a2e71c9434d507d80ca1c2c83e90490e12003c108517181260f9c3a2516f803a07fa88fc3651fd93b060e6911f01493a2602b9064868f0c3c1a34e439c8606ac7444e439c8638f40d98ec09c8706c40d681b51c853a260d781ad1d1145b611c916b86c60ed4873c39f21ce01f28b4c04300c6037c8b2877f0d0219928b3ce75076a39c28b2c17d0149458e2ef8202a2c301040728239077601f28afc291069642443778342a2bb12e40cf515b80820ebc1cf90e700f545660db810502dd455e052911f039d45560d882e10259454e02b80aea2a3168431742f182660bc47ed453587e61342297c52f0a6a17528a7c2770c5d453625d862ea29741540ca42f185d60bc41b8c37106de1752827d04f042145261b5838ea28f048c8a2c4bb0335450e19982caa283165c31f513f82ea073289ec76d227700c408e513986a618ba89bd0b3014d44d602980aea1631b0483890b0a26716943175131859644be06b8406a25b0064832512b80a64192894c2d30649449e199857d050d44961968322a24701741c75121839e029c88fc6670d4544762548624a2370ff41d4511987fa0e9a88bc67d0cd1445684181cea2270d941fe8feca19f197c33e90cf00f5433602d90cca2230e4401a8202a21f0fc4203427d84fa09ec317510d86ca0e3a885c035072144262ee862ea0b71d1482d510788320452882c02703fd440e25690c2a2031b6415f50f380aa4192876cfe50409436e025906485070ffc06c427f850618ac13f50d79fce1432869c05501da4192868c0530165433e22a8114a187189485fc6fd069d0dae1b583690ba9418e03c905120c51afe146825d03b21afc124508d83ee1ab43605085809a3f8283fc78d0e861372812c0e1008a098c812507787b21c9c3c6506b81fa04c2829c0fd21951bb609f906285f741bc37642f585ea173417d467380da19ca81ec3ed20a5192e0d7864aa04b023483b4ff380ca433a357c0650d5d196630d86589f9f024c869479b851e436a004c06700111e5e0d2906a8c17175c30542478122091a3cac291217d1e4e04990d68f23019c842478f8c3641fa3c4c61b1f9d1e1e02c8ff28eff0694879477780de43b23bac1a521851dbe30f908c8edb01640ff476b8c3640f23b4c61b204901f6030807c80f3018403c407b80c201ea03fc06100fd15ae30e856a8acf18742b345698c3a15a22b2c61d0ac9158e30e85628a1b17642864157811e055a107c065041d0926048824882b3023c0ac415d811e05721cfc067073d029604680a482b7023c0ad421580ca0852108c0650421084e0328212825b018c09643cd81260f32053c08d014d10862ed8420883f176c20f441d8bb61072125c09104950f3e04983ce8c13175c30446378c3618da188c61f06210c5e30f8316862b187c18a43138c3e0c4a306c5d70c19106e2ed841a8c73186c31c450f8bb2143a284c5d90a11142e2ec850a810301ac04047598efe1d6239ac77f0e691b7e3bf86de8e9b1dfc3a647678f1e1dd2390c78f0e411b263c786c88d2f1e3c34b46ad8eee1ab233ec7770cf91d163c390d08e2b1e1c3b346ff8f0e1c5237ec6ff0df91b3e37f86ce8d3f1bfc34f47438e8a1d0a398c7450e611c9e3a287268e271d14389469d8e8a1a723b1c76f0ec51d6e3b7875a8e4b1dbc39247118ede1c423a7c76f0e9d19263cd86488ebb1e6c3ae47558f361d52378c6f10ed91c0e37887028e771cec3b547398ed21ce2353c7690d4d005e3c480168e031e2438046ab8f121aaa312c7970c491e363ca86248eeb1e3431247718f26189239bc7910c4916fe3ba85be8c931dc42df44af8e6e12ba00bc649002d43fe18781ad052e0d0a822c0652089418e07d806320c5428603690a08c77186c31d500981324022801c0992005185e2ee86169fb701bc7ed40b3812a02ca28bc5df0a2d0876036821c87a3026c1e8422580da0892110c06d0441087e036821e844701b4111425981320962128c09904a1094e04c825284ab026412a42578132095a21ac5e1086904de0358136810f01a404340ab812a02aa058c095016104c603581308a2b177c28a451d8bbe147228cc5df0a31146e2ef851a8877178421d44378bc210da219c5e1086510e62f084388c27177430946158bba)) (q (ReplayFast.packedGroup 6 0x1ac297bc4ef0a11151614d86768a8315142e485409dbf39e409f8ede9eff3dfc1dd83af1f153dfe7bf83b51f0944b6037806d1e7a08c47c55117817e44b2754c17d222d35d66ba8ea902f236226bac17d02e635d28e1c5df23854bd6037806b1c9a04ec6f752f38bc618da978c029003215ec1c852b18bfa4ac2816c33920594bbe068802907a1325e6248c61188605d462f4c49a5de31240bc8c96a5df05f40b98c46a22f029c88b8114a5db1cac39f92eb8946137a873c015000e439a961c32d25854ba62bd8514a4b715dc92d52e7865e0b141ae52d180d601a496852e58bf60bfc30952e3827232e2970c57f0c5d4b7e205841aa2b71104729435f86be456a96ec06f00da01a466d8eff9dfe08cc79852db844e08a467e52d9a18a0aea96bce5b199204fc7644ed39cd204fc76952d59a16050464252d1a59e4b44635806b00d24b4e09c8c84a5a301ac967806919554b3e967813f028a3702967cde902763922966c0250032048a7dcc13f1dc932de0358069192232dc09c8c749f6b3ee47d985231f693ee629285271f714b2e19d876925930d34963c6fd0f494b161138d00a58712d40b38198a5834abc1c952bf8a4a3192652cca5045e32a2766c23104723b3295ec32906b14aee1988358a57312d431752b79c2a31a41188e02a56b01bc03580691cf6342409f8ee08f7b1f2c1ce87bca56708b41148f0ca56301bc03685910a894abe037806d255b13d42a14f1d80de01a468482291e394aae06880bf080d4aa62d18e5e84230a3c7f9400980120842810c1ab035a4082953c2d3254b0cac19052a3836e04c2950c4b5033d4a7e0eb929d853a084294dc021005200bc01a8fc5086d3b6e1ff83a89dab3b6c1168ed4a53303e40bc8158a52f17fc32051f383ce0872002c30f04be4a5c0ab8005002647ca94bc6930d221b143358247000e02928f9c28d23e51bc61ba85d48d8f007c08e46b7852a085215ac0930ac2076c15a82110de21ada15ac2b50493092436386f18de2162215ac2b5247b48f42c45295a31e1832949c18b024d4a4639686f6a51f0fec1ba83d0a51b1dc43b18562a51704c417e528986524762943c8c91282044c56a468380d61a0a942c06d043e00b406c52838ef61d2c28452818bee184293fc3290c5d49f62c885fd0c7d49ee2f28606a4e715d4939404d809a020a93cc38124ef13c428452758bfe190a939c37f0aaa1422938c563208e18da937c5e30c0d49b63158629033644d689a8198a4d713d428a52698e4e1d428dec5170a2a01748de52678af2028c932c7710e4a0f7a931c57703e60acc136526186760d3a92fc0570165497666a8f3b075e3cf2827d04f00f92166251881b10b148e6255811324711b862fe86e0a4b707cc2875145812a025c8a252598bee184a92bc5f90c254956016821ca4a7032c063809b012e172c2fb84d1093d49468f784dea49f1cc420d524d812a00ac00d8097033b048c0ce524b89524602924c7670ef6117480d52478ece1dec922c5e72035490e2c086409ba712c46e95241812a006c04c802d04060a1a91fc09501320a1413f857f244148a6197809501320b14914523d8e76424291dcde102ea350a91bc5d706821e2291ac7f103e620e26f2c4f10a15374e04d8097098a126a6bfc0991ba635fc0ba81791bc935fe6e980950132351c0b98d7e8f8f1f1c19891468f8f1f1c40dc09b012e12cc91947c79cca1f1c40d4e658fb61ee408988308f8f20c43ed87c7103d36166dd8d3d02ea36f23e9c5f51cc91f1e015801b023a0324016821d0136025c91b849b093a12f420487c7098a404c3e983411b091f1e015801b023a48d480987c6a46f00ac00d811d096248dc41a52398816116420e5237819200b410e9235817a006c7f087f10f72070c6f18c61046237ca809c4ab0bea04ac22c8113089a404c20e5147812a00ac00d8097228e0652919c40d093948c600d802d03fd48be063802b026d48b601d8078a457025404b8e9d1ba205f46b552298afa0a12913c573048a0c5c2b292258ec61ba274fc7710e9e14226e9c0950132025c6b68e9f02fa374a911c7630ac945ae1f1916aa443006c0168202a317462c2b2521b8c3e1d9a909c61f2425361604a80971ae336146b84deb8bd248826c2d21b1bd605e46c246538ca61e7a6b8cd711d49195e32b82e4a4430b9480d86578cae1e1290fc5e9059e0cdc810521d8caa10728cdd19b0e6d37568dc841a9ae337540be8d70a43705cc0ba8d4c9b1705e46c55219854e079410f5217a182414409652158546483a503ca13140e0dfc4fc444b8b6216ec22550358c3615cc2c19034a42715cc122878b0dc60c42908c1eb03da1752907c1dd043d4836833833320c9482e04983e50e89482611c8f44a40f0a6c0da8708a40b03840738c48a40717ac31c5201893210ac2748486a3ff0ffc1d351fd8542094a3ccc7990ef147ee2788fd4a3f33f4c30451f789e214328c1d1830ac918561808614a3e7097c8f951f580b2048a8f9c0a50cda42ba8f8c1ab01f6055a859d0b3014947be3a1878ca20f0124883458b8ac2162a33dc3b9083219ec03d51ed81ee03ec69f467b8cf604528f5c57d015d47a602e8036a3cf076413090aea3cb13ec8f1c6010ba9478614681d904ba09228efc3eb0a420e7a8e3c1b7020a04da1fbc3f7238d45ce25680a307be) (ReplayFast.packedGroup 6 0x18b461f916504b644b46718d01100a4b748648f109a0300648824ce3819e02fc89c82ca987f01bc0368d97046236da61ac4d307820ad40a280e3019e033405f806f004a073c0e9817102fa0d243e58d7502de30641958db106960b2c6d04c1980de0ad41e087cb096205f460c92f11b660eec6db4c1980de306431747cb82e2445a3e4c17d01be029a3e2d1b7071d1f0e33e868e8e1f00a400c84b7071d182e0be912087834aac034806f00d6322c15a8111196204e461a84e71a56111c034806f09ce34ac22883c10f9e11ec3e2806f00d200a400c87c3071e0df468f43c180de01a4696806d0f92153c1bb87cb07821504958870f0e2216043e88fcb0f02182c31c4c3580d201bc0358c8b1a5210fc23084551a561f3c3e284e50c22172c21a4bf98086037c75447b38b9e10e2218c60725fa0f0a15ac0d1017e101c61a87b300de01a415a8cb100d232bc03483ad19710ad661a87b300de01a415a93051a110ad661f8c351a0210c4037806917f213a47198c711a5a06a415a8ce30c5d0ad6067806f00d2017c01385a50afa167c9778cfb04a634bc693828f19da0fb429182b49c671ecc61a8431088a38aa5fcc069004a00642f0812317f138ae035806919120eb46494ce39e3a3d2c9664c3f986a1ecc037806d00d2336c66c83ad19c530d6037806d1c5638cc1dd8f531c6601041dd8e2b1a0210c40378e8b2556134c2748f23035230fc70d8c350c5e39ec78ec0250032047273dc06b00de39ec0718019004e05c41998eef03fe3c7261fc4e900de009400c8c3f1c6218bc966811d1e9711ec97d4f2380de3bda779c2e10ee93bbe09f911500f13a2e71983bb1c5601bc0358e951dee04fc03787af045a16947b64e3380de1ecc715806d1e9601ac7458eed027e38cc11887ae8f93153c2aa87cb0f923a362bd926a9c671ecc715806f1f4538ae1da83af08621ecc03584451d1d1ece680843100d600a400c87b3071e10bc71583b5088a372a715c069005200641c7842f00d6111462e41b380d601a40d481b318f538a606780bf2272453c1654d33848a3f0a3d9cd331a024aac77784e900de01a41c992f10c5e033405f806b0052009400c8c711b8a37bc09f920d071e354423d93070f864bec3d5816f01460cac3d943bfa5fa0efa699c02900320e3c680843100de01ac2178e1b088a3702680cd010052009400c92ab097212dc1c78e29024a34ca714c0250032049403780691c5631c41dc8e289c570ecc1d58c6e9a6701bc0348c731c5a0ebc7154d01a55610c461ec4bd09d51f561d883b71a3d1eee3dd8fa1077a3e8a3ddc3b907763eba368c3af076a0ecc7d344319c664aac74686d10f7630f41d783b308621f541da8fa725e218bc036806b004e303c7938ef91eae3a5c01f822901c604fc03c865b20c2168c7db8527253d10c621884e51f4930f674686d10f760ecc1da806d00d63be47ab8e971ede038c09f81a5045a0a3c33b8f9e8fab0e4c61c47bb9c664aac74686d10faa01bc036806b09ca1eec7488f4f1de630f4071813f034a3ebc1dd82311f424bc43178d011ed60a3c33b8f9a9a0301bc0138c0f1e4600fc037806d1e9e08c403c865b20c2168c7d88523253d194614a8650981f09d43b647bb8da21eec95a912d0f5d1eee36883bd255638cc74687d509ca01bc0358ef71d2a04fc607806b00de3a540368f530f760b847ce4c0f80d601bc74a806d1ea60b7c3ba8f6d00de30fc06780bf004a0064899835322860472402c2ad045a4b723eac06f1f5a0ef47d946d38f324252368ce8d00de01ac03486d11a1232142208d0a8da34aac7198e8d1a661394037806d00d601a401480190da21b4c1d883b7181e322c66d8cb11a3e0e5c0a0839125e231543ea85a30a8234bc29187ca90030cac0b747d580d201bc6078fdd196201b466d8d01045e2004066806f00d2009c3b6832b06664a4c3ea81751939200628b91bb100a13d42a788008da71b440378069261234b2355c6ab0da54c2603580690882324a692cd2d07563492368c06f00d234a436887e99a420eb469a46d180d21394608839718ae00a400c83911a6a1394985862b00d232d40368cdf182201bc69480cd0a4a1b447f7832b06664a4c64f81750fd24abc87e860106051b4603484e5261618ac65a8c11019e02fc368930905963402368c06d00d2337c0378d2901be02340358c8f034a033c013828f045e1b4412f825319dd1b4602f839b0da14c2e0348c1100de34a43178d3525e20eb46904397817e0064906839720cd084611382109a0301bc0348d00a61301bc0348fdd06a634066808cfb076233f281fc141034a074a1c9c029003217842ef8392886300a400c8431071d34ce034806f1a5634cc1d88d389d1b4aac719806f00d23a342738d2b1a720eb47778d229deb059c749c2d30641112e22585289d1b4aac74683af00de01ac2738e931dea04fc3db4e8d9c664aac74687b69ddf10bc9664e8d804a006481f806b09ce3a3409f8eeea60b343c1d68d069c6738cc982530780de37646f78195260e3542982c06900de31c47178e31077a38b427392aa9c67034405f9305076a0ecc7198e3509ce101a983c1750f554c160348c75255601a40358c5d0882139c63953038c0e19243bc530189e215bc28552ff89ea145a962d2c519c54bf63898782a5f70cc418552f98e2e))) (q (q (ReplayFast.packedGroup 6 0x187457c446b88d211ac4674eef838e1c3a775c0e31ddd001614880049dcb12b49334ee18bde475a76bc3e322d93b5606f9156819f1524067460b81be182a766cecd1da93b4603292069d8f038c87d4c3f8af245ca1a3c297068d2dc62e88c3e8f7715bc5b846d18da21eea760c1af02b93aae2b792789d5303b48f54e998816404a123c297048d1e5607387948f270f8c3c9479185321e423c4c5d70f11362e25a8d8a9a5712cc69547c980861f22747c56f23ed3a2e08292a29d0b03949024e7b86761da2733c4a323a5394e076920c9c770ca41904e339ace36c40574e2b87a21034714c367087136ce1e8803506e6467c12b4db1803e00846d0c25301ae0f426cbc5270011362e0b3849a9af318ac314832582ce12642e983249acf030c0628253006a0f426b1c4010552036269bc5cd063d195632a8fc89a57059c3db4d1783ba0872419c2d305ed1d962b68093011a15ec421882b106e461c3b2872707b6345c2bd8837105612a4252882f1066209c2aa854b108e20ec68fc47b21f9345e2b688430af620dc8c387610e9a13c441580d106fe209a680c1f30fdd338e2e58610996f15340f9857723a9315e15182228d731d2c35c4c47806200741014c3f86420c9c1959008986b07741104c33827e1512617c0e5001130ae07680b08013439c00446b783b61ada60cc05902492ff67c88f990ac23d7a5b8c38323ed0de61bc8d8b1d5520169678d0a900312dc21a47e98be2179c2f68bf48fa3180427a853c8f9f32e462d8c9322d231da3e5c383070227da224c03b089103a607490da8f7b12c43dbc40d09311eae0dc81268f4f17541b5868789fa00da313c1e52005112606e90b300f10e6677f822d0f550e4e48c892f03e625021a1c57d05950ad625c91be842308445b8845716ed0846229845d16e50836151821e8367116422f846517b503462ba8508819f179427792830c11017e293929c803301ac00c805f0686033c1d983b51d2d033e0358069191e0ec46494019a556017c1068343056a033c1d783b501a218ac00c40d181a213a4035862f25e23a3a068c06b0726309200cc3b509ce01ac00c80d103523a62068c06b1ca100661da806b1ca20ed406880bf00d600649068d6681a305140718627007a13a4269806b00da05f40e791570d4a096c32f807919c63404068822d0466394a068c06f00d6459a067c06b00d2017c1a18bfd01a21b0434380cf188a01ac034805f17fa0d0c06886c109ce32440d98c7b056a0334012804301be324c108825b06660cac8b2816f0cca31e43459298842301a402f806b00da31fc1a1852507d2340463e822b03ae08447f98c83053a168c64a40d1a5e238aa02fd2ab08920d0c1da83af01a2017c273839888934aac068805f068601a427384451a460eb469c40d180be0d0c15a811101a202fc224813b080e139c2228cb68893017c22487a708f64aaa3d3c20d00be11243078343005200643d3444980be112424247a7a5821ef2224c05f08a20d0c037806d005200641c7839108f61ef43e784450892150495785810bfa1f443bfc6371f9a406a305c0430c1508460eb82108e1f47bc27146c189d218ba18dc1ff0a35033e047808d0122033c0668069004a009c3438c47189e0c6c128833302dd1a1e05f8019241919de0be80df1d810e662228fa880bf0ad402f813b0f6d0de60be81731af1017e02f84410685017e1a1839b073201a415a8cb500da337c1a1805f05c2345a02fc7a7034a01a460880f700be19dc34280df18ae0de43f4467780da01a466f828f053a33f42d18d368cd30d4427183c18e861bea1ccc069056a04e465a43978b96174c17e420d856a044496880d1017e101c034806b041a32141a184411a1611142738d0c86f34bc406880bf0032101c906870f0c5d08361a183b5041a038c773420d841a0d0c1da82b500de01b47a290811ece168c2a087bc841b01bc7bf82b502220de41c980d1017e4bc420386610d4e0ad403584d309d2139c317820d1c9239fc0d481cf02fa05cc6b187cb1c7508363d38343041a1114772420d856a03dc32d86810cba00f41a1806d00be1dfc0d28399088a0e6c00b8f43041a1d121bcc02900321f121a1c3c1056a01bc1cb8ee110023b641a1837904f202fc00c906500de30ac0688e290972101a1bcc0bf003202ba1a1c06f00d6393407b806d1da2044497a803d00be00a400c8d89011a03741a186770cd20294053825b1a023b1c86481d70cba005c8258379022a3bb420b838e8cef01bc6c480dd00da3b4408892f5007a20121a1c06f1b1203740358e4d01ee01b4768811125ea00f406780cd017e00940b88d7502de0c3477581b105360b848aa86770d0e08a43778ec706860d24165825b04de3b5c036806f1da2076c14a80dd215e1b04402c65f00f208c477b4801856a01bc03583971c9a03dc0368ed102220f0497a90810cb61a048aa8eea8f97033405f80250032063440080aa872f01bc0358397034a069c742439781a202fc1cb84068f5708a4788439787820ad461a86a5100a1f2c32f814501c600f4037806d00d60e5c7338c3301ee433c6178f4e872f1f2c0a280e3219230643d584b9072d30be2748396983301bc00c802722c630ba402c3c1056a0514088880522ba30643d5480587820ad40a280e3007a1a9432f80790d46199c037862b0c4e) (ReplayFast.packedGroup 6 0x3a3e2568ac497930ca47494a6d94da298e2bb857514c529b65368579179129862b9857114c136861088da0833b0cb40b3819c9b430fbc1e8803516c7094c1508fb69137176c44d4989806200cc6d0489b94722bac56685790706028c3c6872707b90c6e1ba83670635084610884a10656455c44d497b92fa2d8c4bd84a513112d8e25384ad176925f625484a3095625f244dd0bf0422226c747832b1fea25ec2528b6313113fd619584a7095a2d8c5da4e8f865612a425184ab12fa2d8e96885c7063d226e85f82110792090419584a12212226c7fa8e8f132212b45de496196c612b44b04ff5977612b44c74e8f9d1e25ec252898925a2177c4c584f122ea1d843a6927312dd3a3e19584a12212129c2568bb5177e4b442ef8bb722ea1d843be8ff52129226e19584a1221212a425184ab12fa260c4c3898525a2178c2ef897f22ea1d843be889a84230cac1088e8f221244a624783229d1f0cac1088d371d1d3e460e390c29d1f3a3c56c90bf1d1e24f485f8e8f0656084497d8fe30792187455390e7158a2b742b886251f222b4c96885c10b86177c56a92790b02160c29e8ad69f231bf40e392af05a649845404e8f8656084469b8e8e9e9703b41424f1d8a9249ea747ce8f1e3a2b8c96885df0bb62bac57b8af9159a115c2ba92b521913c7619582111e3a4b442ef861d0bb60f247a591292556115c7c852ab8ae215bc56451298c3a176c1e492aa9e3b3a3c30e85db15ca2b9c56385e30ae24632747c32b217e084497d84d31d1e3c744a290bf06564bec5578af7038e11a419585df15f247ac8c98a89091e44a278ec32b042242fc97d84d31e3a4bc449b52fb858a434e14090d305094bc64a384691292178c80d87791f964bb449992ef867618ea976c32b23b13c761088e8f1e3a2ac45598aa50ae2178c234861d0bb64602966c58315593c762ed8f1d0c3a2bec56785710f164abc7e582d905a60b6c9768a8b15e6160c8df4f1d88d2071c30e85db1e3a15c438752af86560c7a78ec46925e22b42747c21107923c74571832b0c3a176c56f8ac70ade3a3a78ecf1d15ee11a42ed8eff15d62be49578acc9e3b08441e48f1d06563d2e30e85db15da3d2c5678e8f8f1a1dc41c187270e9e0f749778e8e9e3b42fc2348f1d1282252449d84f107064b3497d4f1d88d24bf45598aab154a13c41c18f1d25f54bf623483c925fa4bc62f192f0a5fb18742ed92ab95a24aac57752fb81a23f4c93752f58ae215bc4bf52ef83de459e04e8286904b46cc412504b95922b2c2c19278842308442ef904b2326123c8b3504b8422093c977904b04de145c1ba92c0a5e3071c7ff901aa5df4bb401992c0a5db13d428b851503fa4bae1b38feb07a14b768d283d0a5a312c48c95013882a05b424c42118656084496890129137406c238889aa5a3455c321848f1c77173471d5013842209041e48eff20254b061f783d0a53f1524304504b8b4e0fbc33a5013a096176c94f9013159a4aae1c1857520ed4a7e2ed82c515d6424c955421184820f241088fad253d4ac61c180cea53f49f4825929f219f176c8679013159a2bc4951c3830aea033a867cac915d62ba42b890cea37312fc9768e668acf46e42104211848242fc19583c92096084488484b10bb63bfc2b38ae315d625145578af9159a071c22984bf0aea49422b3c5db1f4a2aac56f8453256108461e4824120963f8c94f82110962464c2e085c30bb63bfc2b38aeb159a115c20583830aea37522b3c5db25463e942b38aef0b02160c29e8ae8a55f178c2ba9180a33f0b4c8f242118792090485f904b255e08427d3d19f15f108465528aab155e0e0c8ba840b04223e9a957d29f255e4b0495a52cd8aae2462960c5db1dfe115c95852b595d6155c4e652b1a5463e944a08adf15de071c25f9250a55f4a7c2ed8457255e2bac57c8acd0aea4322957d2a31f4a432457752ab8ace4a8e2b8901315914a7e576901315ed44564e589d1139a160c90150bf896a059c88a47a5a17e1e9269bcd370c854a762b78766a533160493c528d8c3a13c42b792839fce142a93cc61d09e215bc9464a1d8ab6153c50e52678f461372924c61b0e1d38a604d8037023a38a2906c1c123d545ee2f1917aa40f0cbc88452058ec21d3493b51f78bae176457651ef838e47ae19d9104a3af179c92443c187820d428e9c0330042048a8bac56f22e946fe2f7833b0c71469e3988750a34b0dd41b3851483db07b40ef8516a1f743ec3cf519f86762a2286dc61b21b5461e3bd860ca2e713d42fc853ca19f13cc867516d8bee45028aad1552281459e32185cd254945961a890a70c11458e0108202a2af190c8aac5c10c5d3ffe7ff84e2a29f1e6480d5143873a14a2896c4f30b0615aa890c63b0f464baa88bc3811ff5445624c85c5232544168c78fc69c4707f428d4e1f9c2e388c31a8e1ea1f71df484a50e78bae176c56d50db8ece1dec84a50cf8c3a4692864c61b0ece20963bd926e8033006441250b38bc63f52857c77b0c0d4206395875f083616ec2b4504b95aa2b64809c5d91f49400e0e588969f6f0aa42d34fb183ca0a9c12c4fad8bee190a7d3d1a70ec13e9630e856f09e246927cdc61b1f23178c8c04f7fa13a18327b5c5e30bd22a327a5caed0ade2bda791c61f0c3a2a7278ec557137d159e30e8566986f0c0c61b4eff8c36)) (q (ReplayFast.packedGroup 6 0x175c7bf53478af22b329a2c3210646026499f5343812e0264191534188ca1184479533f85b20b6c01b533d86460c8404c85cd267938ee71d8642a67b404419182a90c81402618f90090ba929d61b383d094cf29d42b8857314cd29d653a857917a54cee933863694cb4cec2b8857314c94cee539857917a13e3e25f845d24ce4bca6d5cf8f1f060f546d553398af6442299bc5cb084a1842964d2c90c714cd62a1853f26670ffc7f6533181a64042997cfe503fd46e622991b88f4f00dc16c87a6a65b12fc818532b88a210da994c57d23254c9e2bd932587de4b72991c577019d4c8615185a689fb180427e85d4a63f15f428a51818bae460298ec55513d546262eb9188a2cb071c8b250779fa6181a809c1f3138538a6259840d086646dc1b3805b072134ae2bd9076814307cc4e34029814234ac20684b320260fbc1e88035005200847145319a6322614252899aa63312b42538bc489b70cec98c84db09aa0d3c9638768a6330cec7e391eb0ef2135c7e5876896cb4c6425284a712fd258e98e8b65095a258a98ec4a5094e257a98dc4ad12494c665e084ad13292f8e30087a6978f2f8c5e384ad13392f8e25284a7130d2f2e5f184a517954c5698a8ac7095a24fa98ac4a5094e24ea989cac9095a2502988c4b3081a4c1602e805908710c6e2bd831aa5630acc7ec52ab8bba0b4c2fd85d4a5330b4c19351f98ade47e493b5047a096411c1ee52798aee1d9a755c3811d56493e9278750a19f3f9c93b4fb78e761c2a6ffc21d0a8d36ce5788551139936c62ba8da1870637526bcc21d0a85226e3a686f68e4f15cc3c643dd8b0617ac31b43db870646ca108c1f31fa9067608988d0814308442b6857d0af602840ce92751f5a226c56c893d24fa18745628ad515ae2a0456d84ad22510676108857d033a02845188eff158a24f425680a30af62b542ec8ac50ada0f247db40a1842215ec2be83c9014249f444d83db07ba25121edc21101420f6c393489b8c5235e46d983fb0c891c9e7d6927d0af615f42b683c90e4e187444d8acf26262bb244dc61d11364c4c49d92ab1af21dec1209304913725045648d790952090486747279b4228ea1edc21101420f24255861d24fa176c2bd857d0ada0f6c3b3877b0e4e36c495592988e4f12ac2ed872725610f6e255927d0bb615ec2be856d07b628ec2fb863f0b0249e21edc57d0af649f42b68da0814308442be83c9033a02844a2857b0afa12ac77f889a81431874108857d033a15ec2b683c901420f6c989857b0afa24ec10089c303e6048446181131bfe156455a43db959225040518ac909520f6a392c4a90c3a36c21edd3150e4a0f6a050c2110afa06742bd856d079228d4517892f09520e0c98880a1147643f422888b302261084397872507b10286108857d07920c342b6857b125e28d40508a2ea62f12fc31b419d8c5206746bc40a18952028298ac5db159212a43b85313895236c2988c57d0af628d42788a2f0ada1bc451b85630ec21d34068854d13554c361ce854f08c24c32987c16b0932172c321530da0361e043ad8528a6171144940508f89de1794847530983e6273293cd27925614c1e2348ae0a60b1d7c8ba52fd89e6160c8a152fb8e864bc625f84dca24312fc89052d18bf64b3623f8610a0db2a8c2ad89be9bab176c6ea4e338bba49fa4c4d2cd15651c8e0e381c1118d1bc68368a3c842308443788e3320ee1c8c4c4893ca2ab17dc31f498984221bc483b872324ea49f41e48a31158a2b6456a8ad7150215cc256861d0bb244a44c48adaa25317cc2ec8549213d1c8e10886f10e46176c71983c9127625144a084a9225138ce25a832d064a45546d947238de2084493e83c91c660f762558acd147229b45758af10706028c27783dd0e461d3439680d10a922bdc94092b588a24b7a719d27d07921c9c53084ab0bb649f494c8e33256318745748aed09e61dc42fb87630c7e16042b15299959e2b244c4c5f7253218fa393ca610c3a12ac2ed8da10f1a1d9c393877b13124aae5658ac9253f179494f4da1946a28bc9588a368de3368419292b50de24aac49e52b58de2368474792ab864a3e9625484ab12751bc66d083250de224f43788ad9042241dc37882110792298430e8a31158a2b5405185d91f6d1bc66d0832504221bc44979077128a3bfc1e4893b128236c61c185710bb61e3439b8fa50e4e1d341ee82610f750c9625a832d06491bc61088db125550dce1b986f0a5570f2477f9077113538ce2ed8e3294c315bc53051298ade38ca6d8c2111b6241de960831b806a008418d504b89e6160c2b14ff58ae615c45174db19b423fd46d84e338706187483b4db19c660844955861d0bb60f243c687271b620ca48848aed159e28ec1c180a307b936c6955861d1fc60f246d892ab0c3a176c3c692790e4e1604825838307b1412e568904b0a8242fe2d382a3211b03cc1654e339b4238cc7fac62d225102862ed80a11f4938ce10883c91c664aac30e830d1b623fd4050c38309e218742ed878d0e6e49e4393874d05320f743dd80d1014602840ec91e70aae42327fac61d255636c41e48fe30bb6026c568904b24f216042a085a707de03cc1e886b506e605ac24c4db18bb60f246d84fb78f1a1c9c1ed4e33a55618742ed8fa51b631e345648a350e4e262605183da833b26246d88e330339) (q (ReplayFast.packedGroup 6 0x4452379cab115ca2a7c19c94390de63f2c31d4f878af22a927c1c33926b53d662bc84a50e1d3c267b98f830c6a3e1a6d1c09b28953676a2e91310af6516a538ca71285650b26c7cd8f1eb2368c1308f149b1f363c12e82631b39363e6c7825f1e1151a619c8312a8cf013c0415465817a0324165546388fa3e529f9cac30ab6153c511416582ca4fcaa30c2a104a944c6a279130a8bf0c6c1e8545581ae5152128c2a104a151762bd8e8d26fe4bfa9cac0c12729516ea0d9459a81a169a11fc2b3047d415e0699056a26303cc89854578af6145aa2ac0c50595514e2ef9004a73f077c12b41e18ba207849cf512f818644ba8b7c03122dd514602e8514a89f0cc4a26c57b0bbe4ae2a25c367006d512622b8a14a88f175c8645441a88237c4639813f1b8d51160068744a8870b141445441996a323c0a28e4e996b04e409d8cb4a87f0e3c27b8516a87b508451d534f89764d3a3bacef91a6a3dbc74b87751ead44569ad911496532d4c19b8b28a8770ce41a7543994764d6c4e75437875a34a2a1ac30b1f2950c625a841502ca50c4a19d36f093950c625a93f509320f440b28feaa85f058424c542d94e226baa15c55114b1195e2f18657233150a62e59334960b18047b485d496032c045825427977e15c45ef52b386722bf24f0c3390ed527562bc826c93a727844e989d499eb33d466092b31df9509620693f4a84704242ea5421953e091457b4a7194e2156c2a789b694e329c42a989b89ed30b547b4541f80ae419aa06c0c3018a167267ad40d19e950661f78a749f6b1034a0c4f6985ae00da7a4c3f3080d346e7b48d1b045a3d227a8cfb51ea13cd667d8445190533fe67f8f350472338267fc22f046233fa4f0c33b06822782a0ec2ab043d506e20383f50b4d4e5e2f19396a83312d424e81610a69505e26880d30b391dfe2f1877ea82b16cc20d541383962cb625284e2960b2cb41a08b04a823059424e540f894a13724c4c989155d437686e8b44a81b08cc1138cd4a817184430c85fb060150266878f67045a3d12a03c4bb1f8a00dc08c8434a80b153c4e054038ba60bdaa00c3390621238e19b88e2a737114c9cd4cf59e5a4acc67a53ff85ba0daa9fec05b02452c0619d833916014fee25c9108a7f3040408185d4a7ef0b5c17b53efa7de3cb41188cf4a7eb12d424b4ffd84163ff25f2ca1b04162f929f9c41509314d461859350a7e3179c30453ef845e08e466a524b8bae115c92552f3897218ba87dd0fb25e54f9605482849213115c484490b921611649f253ed88c22afa9f5c461158524262328908a7d3115c2308a52a7cf11845ab490b9216118c5ca53e588aa23ea9f1cb03025623929eac4f124e5476e2ab89c0a023059c24e42db94da12e416d85e1065a18bc808816723b5404616d811b02ce206c53684b9065a066c9ea9010a7c313c42b153df825639f29eec4a91f354f6e300853ea7b30cec1a642db85b60c829e8c38327a14f5e1ac85a10c814f5606180aea70f0c04309537da2660d628d0c38326f90b6e16d85d314da12e41968167234212742619386a66313148d0415f865a057c99853aba75609b29e9d2c70c714f461c08b88a79f0dfc2ac925aa79b166432053cb899219129e4d1770c7d475e2eb91d6a78f1294564468789f61a1a9e2c5e9042137962b781f31bc90846278856f04214f0e39592f0a29f178c8a7517b8c7645ec3cf53c18ada49fa108c55704210c860b38320a77f1b2437a53bd8aee15bc53946658dfe1992902d205269937962ab8de49deb0cb477a4fd389522b1a6f2c6071fa637929ddd00d06b14ee68d387baa76f0e0c1c08b80a76b11fc94053b3860249629d8d25b13994ebe3898750a75b1d343a05385822205323d2c7a50c754d36278856494db29b49c284b502ce0cb48d0849d26624d32867c61d219d4eae3678752a4471dc42789222a753082c29553a79cbe10047d6428380de0a0a919c12b02a146a625d816724650f668d483d8a74b4e0c928537d87022ad2536c32d26f929865308a6ca51b176494653a38c3a176c7f387baa743066c0298122a3e70aac8f9539f8a2a4e7602e81fea737116c22f88f0a733115422c88f28e4f18743935397a0363f3431c539581aa101a11dc2b304754e4e0848132a723160472f538f8dea42b29c6c5d71f354e2e3b392f18e7e4bc2190c32d06414e2623f8618a70f0f44010812303314e160b3832d26f54e0e25e8faca7030df46ea537f80ba40e681c838ea6fb059c99e537b8ba60c829bcc2b325954dde25284a315894dd606284d0a6e71d9c3ce8636a6e3186c30e8bf6a6df0fe41e84ffb86fa3fea9b6c5810c7d4dae155821ca6d313d428c518d8bce46329b3c4bd0c854d962bd92fea6c7072c1a853478af61472800d00120353fd67fa934714714d8600f8035071d4d7e2d98dd4a3c7177c27a91e2a6bb2dfc2528b8c97b312f41ee4a15a6ba28525dacbb50ae22f629aec54f0aa227e250acb910ab628525eec4f903fd24365ee847712194d6e159834ca663031c9985359881637529a9c1ff0a2d2f6e99f831e83672f6c235845d0366242a5edcbdb08ae4d4a5edcbdb08c22e329abcfed0a814d5604b8320a6a711545cf4b278bc617a42f28b26a6a304c417a515587f20fec8aa534f890a10ca9a6c3f909a14d2e22d845f11814d0622e9340a693) (ReplayFast.packedGroup 6 0x38fc1cd813f0282327a1cdc0df011a38fc03181a503a61a94353865f1d5e11041cd8ebf1d6e0a4405d4eaf993a3abc75a803b29b708cc03c4e3f98f239041d98e3e97f70d4c899436986d218ac5fd8358a07f38a424e4bfb86d218ac25b85e122650da625b8369085e13ac02d8171206e0d2426985e124fe1eac81f817502e2047407e8d8517f540fe25b85e11fde40faa69c36307c60e7aa46c03b00f536160a5814118f12fee06f8c9f1c8200ec0d2813f291a074a1b4c4b70bc2536c6c2880108a240dc1b48bfb0afa40fa5fdc56d02fa06040ba8bfb29b940fe47780a31169361606f903702fa05d404e8349096e134c212841109d6124c62f8ddb0076052c03d86610d4e40fc0e98d85034204c21b4c17d02ea12dca69847b205613ac21a949d06d2124c7ed8dd91b7611046ed54d38afa29740518b88983f05bc60ec01d29a52fee5fd8c1f027e3a2c60e54dd8bce4602189c2cf0625536e7f78a2d01462ad2a4ec1bb02694f9ea4e93e718d1536650680a3136d535e02e8037071253026b6c091011e35b2a6ac5112981534607b94d0a9a700cc1c853ff806a00cc9ff54d1834a04e40be80431f373e6c0e954cfa52e1f1aa66c04f04064c7c0ff4997932e22740e58964a9970794153821ca0fb345c02780c31fc12de611180d30269267609a8133018200747f04011a0fa0e7c00880151fe5244e4898b7911da070c4b54913a99626740e08912a997072c0e388a2a9930d9c9b741978afa065aa63c4b1098a1262a62c2ab0445530e26183ef092d4b6607292d900f9530602e8204a97f017499a94bd843207faa5dc4a724a145ee22e917a884312ac0898420a97317942c18636a96f173c24c849d06ea4dbaa5acfc508651e863ad87a0877f0efc30354b38bae12b486d50c7865e431a7bfc5d7095a3dfa6d1c05d1b454e9694084512749488e2ec9222a96315f493f54af88ae520c8cc54ad8a4e148c7c54c2f851e30baa55c24d14d952a60f38220a94f026404a827f0fd94d7601e80f902e6038c0ac935d00f5529604c82a701b1528e07c81a302b13b1e26c81a91d8d19ee01e867aa94303c4a4fc4e71e9152760a2813f1b7d1ede25987b6a93712d48845499827e396a9bdc57d1fdd194e2f686530c75059e0b3937aa92f4b1ca1d54958b9a0c82a49cf951f1214947a04fb9894a1d9a686ce7f1f723432a48d32914d9523e2ba91d6839b038c0e6948da10601eaa45c4bb200952263728310a5c704ec971521da43a181aa43c2cf066e0b8aa42c57d058a169aa41c77b0e564b7a3d9c7b30a35520629c941c868f06b41a353e18ade4f82808c4b520214d362b7934ca4ef15bc93b4165896a05920fdc57f03f550e630d9438a39312cc8e4503d853e40f2342c0630d0940860d19020a2bf069c8af464b811e192a93cd46d14d940762ec92788f4713743d1901ca8ff176c2b3411f80b63fe408f547d9ff24ff2a3dc24104fd3fee2548ffaa8f3016c1c7518fa31e18228c8c597232151de2649140a8eb0ca41ab5473838e129c26f47998f3249baa38c05700b60652a1bc097012a066a69ac09701361272690c6d11a4250dc69a546b812e02540ca544f8b961734087544d89ee0e2428a543f81c20012a16c3390cb15096a1f851ca7d30ce454853e7828a04e464153dd8ba2172417c535d8d1a19729abc5370ba94576198915c91a70ce446952d3a6ba128c2548b80a59f18042a141fb89f207ec28b524b9f62445429f524783da096288ac59504b11bce37990fb86665132594cb2916f93ed627c945694e33c9c69a82291ead2426143828905820962379c6f31d1a24241c4857b25fe017427a8a7108a212d42ef81ff03ba50647da92f3266a172c86e880092135174379c5df0af612d453884510de624249798d2b21f52426484890b14e143ee20691b721bb062c24e490994e24fac3798a7108a212d42bd85df12124bcc20691b72392062c1c494330f7930f61228266968f15445ae49098bbe15ec379946d14e2114425a944f27d2413448494490ae630f42eb90db0da643ec19c858321ba12a45a3504d88ae4f9a5eec47108da2302379ca710de62bec22e8ae68de729b4a2786f3268229c62bd8a7125fe3a3402e84f50bbe2f7425a944f1a564dfc0ff838903ba4bcc99a85cb0c020c0c9fa849d097a130c0c591c701064d5c2c08d9d119e1dfc4684d9da59e32ac9698c6a94e3177c2bd8bdd28da29c4a1c8a6715f6175c51e8ad11b3a445425492469b3b2f74695904d1b39445650a946aa0db01dc1e14a7197ba34ac6ce8a71209b12d42069425093a062c81ac4e7236d3e6e826811494e32f74a27857b0bbe51b45388a3b21ce2ac454f833915b62bcc5678af7095240d26ced46f17b929c62f1901b0ef23f2c2ef857b17ba51b4a278d2b1b3a285453891a327ea12f43bf901d1f360ce48364f9b8bae44c49ee90dc9b3b178c80d87850dfa1de47e585d70c36177c2bd946d1fea3e6ca16924b222a3672925ca31249628baa37c57b0bbe4bcaa36c32d25e551ae8738aa10c3e2b442bc8f7f09522b72a2dc9c513820df44e1542d952a12a454950c984ba0d326cecd9d154e12a45524d9d9f0e43225eecd9d096a15eca16840d0872145428e811b17b950b6a168d9ca897129457354398c3e2a82a16d4191f6b3ed4a1251318af215cc5a251158672))))) (q (q (q (ReplayFast.packedGroup 6 0x349e28f80c9005a087466d801b1a4e0264676822b204a41ec3285025813233b40ed8097193a025462a8261048e344a80cd02520321fe62a6854b0ff14066064801b005a40643ff4d2f9a5e148c66d50259006032400d802d2033087c66d822b1a4f080c663488f813233b404d8d271a5e158444791731111405601a803305b940262be91089f5718742b884ad0ecd3e6e83b92769eab0cac7aa824f17b53d5601b816d2689256625284ad12b1388e2bf838b1c453d361438f3781d64192781c33927a650ea761c4a70ecd3afe2f6812b06760d3422786f69d73271c56f81f31465199e33387c89d6f196c03c4eb589de3a7a757c56f219d2f5e2f4918e920f2f5c23b89069d4f16542d34ea38c020bf22f9c5f327513a1ea628c570b4d39ce8aa92dc863b0c742499008815302a41444e718c3e3f62737c5e106664532720c1f3260138d68d990ae9c5f007c8854e2580a600dc08c80b2904b15fc28b46ab86fa12a42ba855510490ae615c92c519990ae615c822d04523c5a15ccf0304663cda0fbc0e5051a076401f825d04660ae435581f6804f00d40168027003e0cb45ed4c9f822e08cc64f4e158bc212cc3174df18c5218b41424de3897652d26eec05b0865376696f840b20290c461a082cf06211e1e2ed88c48d5337643548786820703fc08184989bb712ec21c4dd982fa1e1a6b5c17d02e635aa6e4cf750a4a3ce26e2c5cb2805365e1f58d969b7f0aa412c4dbb8be6082ca434d8787e20e9a6c2cd851e3e3d9c1138f449b0b361411a822b1e593616786822f1df916f61bf80d0889f1b7c39a82e50b7a113a6c1d2c724c135ce2ed84ab0ecd35be23d861099fb33f47a685211ea933f629285231f5533ce679817902e6361a679cd7302fa3a9a651cca31aa11ef63de8d4499df35546ed81751be1328e6f781751bb11ef66e881751bc51e1e6c181731add1aa60bc8ea28a2707cc5764447950a07cc513439b809e4cba1b4d25501b10abe1168d98822f00fca6d40b7a06e045c21782af088e12dc05b85e10662055c128cbfb06b102de81b8117085e0abc22384b706d20d2426985e1016e096c7f7857f04a21e1c65141d183a21a9c36b425181be0114052866b0d4e07440d381a5190e052c7434157a5aa052c09f8e7c816f02dc1b48938816f40dc08b842f055e111c25b84eb06d2134c2f08157074202da0abc05b01be0d248998bfb065204743d5803101ea0e6c0d181d10d461a340ab851304a233a41878d048a2701dc67940b78f7a13ac06f834909a61aa42898ca321ea02dc33586a703a2069480c4ca39b0a052ca4c40b781be43d4812866b016e1a9c0e846a980b6037c1a4927f0f5604741cd80310346074435186a90cce1b6487a8dbb04ae328c67747bd8f7a04fc0a08cfc99df33bc01d814b1dd639ba6ddc07722de3616664814118f933ce01d814b1dd639f2677ccef19da0ec46794c8b8446087c17781e6888f0da422388968f7b39cc64183b31ce1144e02d85132221111e25b85e106624df21dfd3f902390abe25b8117085e42f427541d58662066a08bd037096e0abc08b814703aa13ac712944083ab139c157811701be40dc1b4841709a60d24a6881d5011a12dc2f083a1077e32446458d9d0352019c1f481d10d421d14643829117f64f9a1dfc425055e037c81b83690086105c269834929a207541df8e8b2401045e06f8369055e010c20b84d30692045a1dfc349096e134c20b847b205613ac6c2949d18f2323c0d180f9028e3e6a0eac41709a60d2406f82af00860da40a2811783aa1a9433e8116855f40dc04e915d06d20efc3de803b1b760abc0d181a91c2a3a2c6ee42af81be40dc1b4809d22ba0efc3de84b7007636ec44c83a1069238bc030808d09a617840e886a50d461a8432f866700fa02942238dc91b8a36741f48bfb0e8a0abc6df4dbb869238bc2738e251b0a371c6dd81cd8296068c0e64e2f834a04fc0e647bd8f7a139c7128c7318ba050444c47bd98ea0e84638844518ba111e74587bc877f40dc04e915d06d2134c71a8e8b1b0a114423d84e7077e111c7578c5c888f111c1df4e11827e372a223c3b51d160e847088dca877f3a2c1d0837718e23714717803b034a04fc77588a10ab6111c1df4e35a06a1ef2712c4b709ce06ec21a8411026138560d481a51b91384671a84451c61361625b8e149947097c14682b8993f431415c439b9b0a327c09f8e4086d30da481b84b707360d5c1948e11085e13ac0b887ab085e05d41d08ca31d7138461b4817d02ea40dc1d08e1118be37641da8dde9c2312dc7088e1589d6124c21a4e11896e10942739419092d0e6e25b85e117f612dc1cd84eb09a6037c81b836908f6109421783a124023a2c0be83491c4a069c70a8c711b8a38c4708803b027e08e40e9908300f1385606f808d1c2a317463a8c6907d20a4475a4e1580ce069c06f808d076a38d46e58e1507d204fc14890589c4b31b471283b51c4d3ad603381a70e8a1a840e9813f1d5f111463a439b86d205f40ba9037096e139c1cd84350742124c6ec8c5f0766376a1cdc5e1096e05c45fd835906521eac0b885e1096e0da481b817517f60d6402d832f0c56139c1a484d31d5e04748b78517073613d41d14e3d834e38f21cdc0fd07353abe02d8e3f872200cc08e4ca39c7e0ecc1d88ca29c7f327c1da8ec28737) (ReplayFast.packedGroup 6 0x17ec01180c9017a006c04c802d012e184c12187e5059607fc7568f05061e3c3a3f2c239012a00ac00d8097066604743f2827510461ee43ed81c11bce36040bc8ea08fcb1f9441147eda476373a3f2c01b0056047411b8095012e1ee43ed81c10f9b35ec74d81791bc1090e1218707103d090e11b823900c2032405e809b012a022c00d8099005a025c16581ff0b1e3ab47888d8d1e0a3c4c17683e306c6037401d8e5725323c3c43281ab01f6204414b824320b9141628280230601163e06480bd003600b416581ff00251416282861280474b9480c4013846208e411b8efa800b004c0118005109215ec2fd809f0c22163c04a802b003600b404b81950f9a1db4091842f0a391f7e16993548b1f20f400d802b023a00b4064821f0b1e1f6a3e6c333228d1c1e04c809705a63fc22c7c095012e312495f872686d305e46be40058026008c27a92cf000a05ee2d187d0800b027c30080950056026404b857b1d1a4d9491882850666212430990cb05d231548f193371cca31b46348c4318ce31840028c5e8047004c0bd80cb0192031c01180bd06d24ab42fc884882f705ec2c780c9017a4064165458f8b1e349c3e3458f8026027c06580c910924e1c2fb87070b3a163c44747279aea328a2afccfb0a4a334a1a3cc4f068e312c12e8c50868f097c1308cbe82f72124009809f20320324016817b0f9a0894436855f10ae1fd4292834719ad157e04c8097064e0c8c2e9862d1a6905ee009809f019200b40bd87ed0bee157c27a8d788abf3eb425e922f2502114472f80c9003600b404b82250af6139c41e855f0fca1fe439387df1a4e2dc49a947278af6025404c87f710ca216426e87430e4e204419982848ff330342928c028fef15ec2ef8d2724f11f9604c80970fca449442d455f8ff2139c22887f7108a15cc2af81c710b6349c40a455f81360264659855f194d1fe630e8bff180a302417088528fef20d43fb81c718011fde2538eee8fdb004c06580c90f9a16742bd85a68b1f0324065859d005a08942c78d2e8f9b03243f6417b8026027c064830d0f9a1fd40bd87ed8af61fb20bdc17b0b1e22223fac099012e33b46898c9c8b1f14942c747ed89ea17e42a18d1725fd1f3692c901906011c762be832b05091c2e6a185071a9d141604d80970b96494c17dc4b10939004e009809f817a006c7f040138a0a027c009886705f620f21a3c099012e33441878c9885f7149431882df0192025400d8099005a025c10f82031976334464c8c4d03b2098466b834705f6091a282c09f00261c2c282888b111a2184972886d0672032400d802d043e200c1018cd70456330a282c70b013e004c43385250e3a153440380c9005a4b9410f880b0fea141466b471d819200b4441888710be4b944358339043e335a385c09f0026219c064801b013200b404b82d31fe2081441e85250ff2205c91a821f1975027e0098867018e00ac00d802d013e163c29288510f9a04dc4018203025608ac63e458f8192032c2ce80c9005a089404d8cdd01321c2a04fc0c9005a089404d8099013e163c66e870b8e3a339429088888b1f18c4063809b00560264292887f10a204dc3fb87cd025632046468c95052a0f8c1b185610b1e3edc8ef409f8fda149443f852510a2031c04d802b013204dc3fb87cd0256320464683e306c60e7c38590490ca208bc04f47f78ab2200a3f6c02b018e032401682250fda04dc63f47ed819200b4112809b19ba0f8c04a8c4d012e326404c8cd100ce022c07d81ab19ae0a5c187815d0d2202ec07085a319a51c1e064802d044a031c01587070bee222c09b85250a4231fc67284450c7a3382383c5cd019200b41128099012e0c9c0bd88531112224c43285250682335a0bdd22f019200b411280cb013216740bd87070e3a1494428888d0682218238eccd10ac23392383cceb0ac234720bdc0c9005a089404d8d15191a337467e82e110a1056e0ba81ce813f168c64140138dc2219c033809b012a022c017801b0132025c424817b245e1fdc3f68e430e0e31e46228c81192232341f4836300260f341ea83911911004e14b830f0e3a1c6c38f86c50d2219e4760815b013e004c123470782f648bc3fb851f012a00ac04c8097088a31646508cf1061e0a5c3ff870720de1a348f391f1199605c40bc90cb18e91ffe04d8d3106c60f8c017801b073e0eb41c88d228fef1fb464384451a311fb62fc87d709ce18423ebc0cb018e13420bdc5f90c26025c04c929925ca05ec426881f0a0b0ce4411417b803600b4101809701324a6404a8c53193633ac6038cc304c214140bd87f48a0b0264675809518a6330c13082df019202f4015801b045608d466b8cf705da0b2c1a18c87050e32b48b48333023a31b20bdc0c9017a025404c87ff0fee1fb4a538505055a0d0c738828702f60ccc3eb50198f8e3a1604c809719cd349e04c809706560c8a673c329064500160d681750009315604a8c551d0a314262ac0e101be32a2627cc4f197a098c6734867a0323154433862d1a4d219e4338d349a270c3c68948678ba6025c64e809919da344c19388669a4f025c64e809919da008c017801b1a264d14433c30f10cd315604b8c9d012a315406480bd003602640168d2725ca080c663902504fe0d0c1438cb1066605d43ed5025812a315404c8ced04c251943f6823519f5)) (q (ReplayFast.packedGroup 6 0x356400881a181c63502008cb2900fe351411881a1037a354429283b500220a6c6a641bd80fe35141188b290342304c7f18d53012614dc0de8d5b1a9a301469e933300660bc46a54c0585360b84357851f23fd14de7f18d53012601fc6a282310a6e355c59481a101aa30146ad8c332182447c6a74c3380fe351403281a10cb6482c147853a9813484412c4b2980fe351411880d5016a14dc6ab83e907ca35446a9836d07a114de03f8d45034206ec69e85371a9922b61708d4c8a6f30cc6a042bf85260afa03fc07f01a614dc6a5407fa10e34f403f8d408d03421c0668c4280ff310c09f807e8cdf350c11b8d588a7312dc21c41bd9ab2352c24880d3037a35140668d3d0a6f0bb4594449187d60f9c6a88fe31aa506f6118829d03423504071866f076a0eec6a883a11a9d033609f8d4080ff356462180e30342034c06680c7182606f46ad8c3700fe08dc6a18d4b03ba345c90a8c0905de0ba416f85311aa217542228d57037247b490b8d4f082a22a203fcc37037a356c62180e31a9a06840698061182601fc16f90411a8600fca62821d299601e428f85370a72351c32f81e71aa222b48b583e91aa612446ab407f837a356c62180e300fe350c01f90631a7e06e46ab844507fe354203fc1bd1ab6310c0718c091aa20ed4222807f1aae196c0dc86810dda34fa61bcc4301c635340d080d31a920a441a5823910120b7c88090789013310c6a6834b0522038c68b8d43193e096c12e8d4703ca094a0decc4301c635340d080d3180e06f469f81b91aae18d44048d4904720d143ca82df0daa345c32f81171a85202662180e3037a34fc0dc8d5707da301c0d080d3019a031c0308c13101208dc6a18d4b03ba345c222921505be0bbc1748d510a66175408688a91a9e430490b94450cb520266ab83ed10120b7c8208d430f2f1e5c606d4cb0122351a404cd4d1aae18d41f6858101c6068483c873b207a147c322921510121e5c6a1434581c60d2c11c90f7068930260698539241d14ee2d18d48837b301c0d08c43011e06f46a8852107d60ed43268c09046e07746a141bd825205540de808f180e03546218c13181a00d40ee8d43075208dc29d879703ce0f9c2488d52981b301c6218c0907ce354c1b680d51fd9302607d808f0342034c3394c07853e3532602c061053a148c7f98745000e3ada601cfe1188530060798d4897ff00146a68bb985220a7c6a48d5b01e60fd435a4b29843a00c40994b01877627c61d483651a9d2496187815c923f0a3412e82ba91db041ca1148e39aa60fdc6a8488f827e223a46dc445111d03be0028d5880d301a407780d891ab0c340b8816e91a7069c1488744915b024414b8708852b0a3c14a8d4921c6351a454c36b23d122766a582ed1a7922567458d3e912714946ac488f826e34f21fdc2a907f60f4401a848f04b24ca4129429985da352a124c299049122367f18d50911708bc6ac48899a9a1e546a0488781ce3502441c1a91a8121fe0d18d408cdf148c337886d8006003c827422b9ab208ac8778d4283a30d2c0d381d090d70364433c3f32281219623c8473120921863e788e311d91f3e3e788da90bf3b8c65581431c91216e5808b2890b3050c0a4814b1b79215e071907490a7214c130825d1ac1214e6ae825f1cad2146459892f022628c2426c4b5285d0e5607386be83d300d40f4945707290ffe1ff94810a7200d41d4483da3b62aea337c29d046219ba418c5dd186d162e14c858a8cd3129c334480390063c7c7a282291a1d200e401823104563302401cefd046e3352157c2af100631441178c4c900708c411c8d92855f36941578c5a8fff4fbca0447cf91a623522afc02f1046157c3e787ff045a200a3ffc7ff1b31157e2af8231047239848b48d928abf157c1178c7f22d231322afd3e70abe31440be889c90473b346528cb8833b06744a4481783c2080240ad087002520460768f48901f203c40881cb0386247a408c9f103822492407c8ad1152071c44a402fa56e00bc63b822d1c11200e6d291691ce91ffe8b48e6a8573042c0b7402f805e08bc63240138572200c00987ff0572200c0098cbe90170cec959480786021862401c2b9046a08dc1158cd28fff08bc65d47f987e64e5426847f79572129455a47f58aea29421e0c1cb0782137a3edc0ef010d1ee699b847e8f5b12ac2568bb88c8f13d42c8927d0bfa191c29e441d8816115c20e4005812a025c00287ad03290016002881b0f5a1f6c7328d7f0f72208c914880f1d0a207c12288448f731eb440d88310f72181404c8097069207046f483050fea4a6440f47f583821eb46bf87ad012a025c0898dcd061e35c21bcc37919dd1fc604a8099224d1f966c18e7a8f5b206c015801b0245191e8898e8c805f08c411c8e02800b032c0178fed0009163e130825f1bed14162e685d10a79090e2538f9081373b7409f8e76804704ec70b4005800a032405e80950056006c04c802d1092008c28287f10462090c3ef809b247e0d0c1438203228e04742c7881f0c8e206c7328e01061e381a323c0971d3a48ac6e881450f59163e064802d02f6087a04dc7f10a0a008c05e80c9059608dc11c806101360254045801b013200b404b81ff0b1e3c347898ead1e223634782821f05da0f8c1b183b501ba147c72b8f0f073e06ac14b864684871fc411b82390a0a) (ReplayFast.packedGroup 6 0x3d415192151a86071410981d6842b079c10f4213a10e310c01f8015002245ac6a983f9041b355c222889d11b501f60ae8d5b210e310c008829d040e43846a380730ca2418432d807d1aa20fac004407da10e310c5809087188601f402089f0840f0a7400290871886004406b83e1038a00240ebc7771aa100261da8008838b421c039415d800a004402f410f911e3502086c04f216d03d600880bb81e61ad205ac13f113901ce0d08c4280d3005429b4065802201b4a528d470cc61b6432d871500c2001406c86b5055635246ad8d4d110e08e41f39171057e0cfc2c540638352482a02fc0f305e100966a08c43004a017c29d402581de004401282a521d5017e036805e804b35046218d4900c60f8400880d9004a3514032834522f20f8400884d080cb310c031813f1011018e155805f9a8a00967798d4c802b02d46a880151a7e00941f483e302ba355a012c0f51a8a01cc6ab80b51aa20094443810f1a92035c14a82a50542356c6a385270d6e4be4106402580be34f444a8d4d016a354402f8d3d01ea35140398d5705c2018c0128d5b00ca1004449810d01ea351401580690d5d009603180f51a8a01cc6ab80151a7e02d46a8810d004a149c0eb86af111643c46a4406380e6355c00a8d3f038a081c6a480c301ea351402f8d3d00c6043400e87090d66084c6ad82a91a8e02ec8224213816a354408685271116084a103c0f51a8a02d46a8805f1a7a018c08682a50542356c6a385270122081c35b40f580e6355c07a82a71a8e0aac6ad8091021a0a8c6a4888700be34f40318d4d036219e438f820d802a34fc05a8d51092a1e4c6a941d780e6355c00a8d3f038b024c0aec4951aa503d60398d57021e005469f805f1a7a043407a8025005600c400883f31a8203640d280f1188604fc24a8d53012619ca087c0250056004406d90d480cb005469f8031012201946a3407380be34f405a84451aa101960b68258802b353400a8d49021e351402f8d3d05c2019200ac0151ab600940158011054a439400a83f51ab501960328887021e3514018807309820c9c6198d4680e7017c69e8025005600441f080d901e2310c7798d4080cb00546ad810f1a8a017c69e81ab021a03d41548d4d1a8e0c3c039815c802b043c6a2805f1a7a01946a48887002901960e280b51aa2043c6a2805f1a7a06ac07a82a11a8e353418782e100ca1e420e2c1c500be34f40878d45002b22b405a8d5107d6017c69e81ab021a023c03186790e1a4244824810f1a8a149c07a86850d5e0854445801503ae35241cf8d4300ee43bc62141c5816a354402f8d3d004a00ac00880db01b20fcc2228d56821f00c414c810f110e08346a4410f82aa0a6408780310a5e0a9c1518d471a9a35240e284c08a5f0a64602410f816a354402f803107d6356c155822505ae1054087432780be34f40478063064d130602f8d3d011e018c1878327a2be350214cc05f016a055414c82ab0a6200cc00e8025005600c46098415160a087214cd44f0a0a14f42e7810e852b017c69e802b002203cc6a686b505c2351205ac3f10169092e118886d0d5d08ae0088776838b0b7c11041bd988645846ac40b580663fb2039c6930dde1b1434786b303b60b84123820f056643fa02fc0b500be356c1558d4500e60aa46a3801d01860a946a480bb208a0b7c60340bb845a300a039c0b500be356c0828d3f1a9a0aa46a3830f017603d4032c1c50d61017e05a81bd1a920a841518d471a8a092c358805f0a3e1944115807f1885017e12586b1016a06f46a482a31a8a01940828d3f1a9a0a846a3830f03b6041c19380bb011e04343618671052a3544293805f0456310c03988e0852b02d406b80330751092e0828d3f016a06f46a48d4d0542351c18780bb01ea0716346815c837b06f46a28d4b05da301a0dec88b006607141f581bc838b019444380bb020a34fc047810d21221b6444440bb820a21fc69f406980d2356205ac0b51a9901a6008822f046235240348c42816b041469f81ad020e02d434880f500620a644928d46816b00cc0838109016a041469f81ad011e043414a8d4500ca071405d802b004a00441f080d90496355c36b90eb01e235046a490f91885092e60983e91aa214bc76d41c5804a00ac00880db211502d60828d3f035a041c07a8025005600c40088d5b0496036c06c83f107e60fbc6a88d571aa618d405a871b0f260a646a340b587e6355c05a86910e72056426081c51a811b0e1f583e711c5092e6ad81051a7e06b414a8d4500ca023c083810d01ea00c414c8d4703b60c3c361824b0ac2354c6228c370175311601983e107a11b0e07a86c3186f1a440ae429984b24a94129429585320a52619c30d04b1301e0088134980b00c410f429580620872086c10d180e356a086c28b0062043412c8d47052e3532086c02b0516009414a8033003a00c4609933f021a087c2989356821b00cc0158025003a4cfc14a810d17734a943138326852b3514012829d1ab600441fa8294965304c469e4895834a35021a2c6311a82069416f80bd1a92004409f8d4d17720d146ac470b9a9a06c469e81ad112914de008813085e30a94845414b81c6052c03d407f84623562008c07f1a9200443ed8c4280ff01fc6a28d59045e004462180c1206e3f840428d4f0e1600849a389fd075a06f67ed8d508023))) (q (q (ReplayFast.packedGroup 6 0xe7c4298d5e86e340541b84679841604ac173467380b610bc7fc81228cdf3b3c731813f19a9198e27781c48caf079ca0e46518bd219362eb909e8b6f187c16787728b17114c89044d786724e348cc914f0f0a135c2c5459b88ee46622c5c6fd2875151622e92448a77114c0344537955e2a74297c3390c75149e80692ba89ff0804101857d217107460e88794898306940e74491828e441a225c14526b90fe60a184ff20161b1a1f5c5fd0992166c31f43d98be21ccc3aa844a861f05bc0dc849685e30bc41878a0a873f02744298e5504c639b21afc3711fd90d160d28eea867f2aec193cab507062ada187ca0705e20df44fe42f18f96281a177c94315ae044c46542cba82a406a0f6c57b03d90436137810c857f0cdc1a08b6085770ee4763908302950aa607c867a854f0f941e642a18336014c0cc429d83b642c412342998e6e16dc2844065865e019214ac37107490a0e4898ee284b312941ec84e28497131c4264025804a155483b422b88d24622109c57d24d9083e9d5850a841b187c8c042078ade488a0f2cbc92512041490c82fc83af0cdc0e08bd6838b0e0c06841bd8b6e3f520d0c1c122050536306814d0d121e0a0abc4ab02ad057674586271d45055e089919a828700cc010811c825b044c49f4117a60e241a004c0091b4a364412e8d9e821f18ac1aa40f5900a03d46e08149190903d60a1813d18d503be1988356819b0cc4194816e817f17ec05ace8b05f101fe0ab885e80fb10342f191b7087211441bb8f9a80f33d5c1708e9680e70b9421f876880df0d04167812b08ca195a036c245062101ae22b806988160e0c254841a80cb15f470a40258aaa143a00ac32d0bc24532008c5d10b920bda007d005059500363e7886106760d0446e400980123d6c1308f168013098c12f8f0a800f419c01092c08007000c0038d4905223532001c0030012354c006888c801301a469e908707ce0f94004400d80d234f484383eb07d200260398d5a800f03cc003400380d234f400380db210e310c6a681b11a8204fc00180251a89000e0348d3d210e310c0018d491a8200248208d430f2e421c62190410cdd000e00490871886000c119822d00da350c0ee8d448007001c06d9087188601840348d3d1a9a06c4001870920e21d14350800d1a8a0b84032400d8012421c621800d007e350c0ee800701860872006c00900d234f46a681b1210e310c030800701b6000c00a8011021e41a2001c0091a9a01a469e800701860244001800f1a8e00346a181df00da01ac32d906100de345c6a2406f85c2083a036c0070186421c621822d043a3512035c00701b6421c62180150022043c03c400d801201a469e8d4d210e310c119800d1a8a0b843f9400d981a00260348d3d1a9a06c400380db017e421c621801505be00246a2806b0122024c0068d471aa607940368d4f1b46350c0798d411a9204fc0969051022d01b60038c0100d6024c6a980911a8e001c06d9087188601b433186d91ab208e415d825b1acd01b684381bc80d70b7c0348d3d0362001c06d9087188601843a287090d4241c4032c0691a7a06c400380db210e310c0308015002203cc6a08d490dda0d2c8af8d3f11aa215a004c0691a7a35340d8800701b6421c6218009004b01fc2a2400980d21a0469e40078e1600946a98093000e00246a64007800e354428f8d868013002403580651a8a0a3c8438c43045a221c00a801100da1aba012c007111900260038d5100de00442488d5b0012355c1f28d5320e616541fb40098922356c0348d3d210e0092003c0150022002405c8006801301946a28893210e310c035822d051e221c0048d58800f04c403580651a8a0a3c8438c43045a221c69e80070a3e01f46ad8d5900120fa4039407d800e421c621806b00ca351469e828f045a221c0088d97076611146aa8d5709ce0fcc37084d0800f34f403580651a8a0a3c8438c43045a221c030807d1ab6149c1f5883b1fe61abc3a2800702563ada03ecd3d00d601946a29087188608b46ac8525076a20ec617879b00e700946ab406d85c22ca2032c073054e351c1558d5b00d6221c8438c431ab208e40328d430d7e247c2b086d51aa6197ca0c91611a9d019603580731ab2421c62182390516035c0368887002a07740328da31a9e458433186d90576096c81d83d080cb07740359087188608e403982a71a8e0aac6ad828b01ae032403680151aa6158403291611a9e017401b83651aa20ed4500407380da00448398d5300fa01cc6a8407d80da00441f8807c80e701b400880731aae0fcc03ec0ef01b101ce0368d5900d6421c6218011000a03641fa8d5b0a420a4c4418fce80d735246ac80150022001403580731a8a03d41f88d510a42356c200820c80e701ac00280110a4614946ad8d51054a0a0a035d087188601cc0368d45046201ac69e9087188603343d74073800a421c62180150022304c0398231046e35146a18d4b0d6a41040ee82ef07c20ba40d088a91a9e0fc46a8835f016a3502039c15d1ab6421c621801100fa07146a28541053a081c8708d4700e602443288d4d0d66075c0348d3d03620b84248824a83af421c62183bb1a9e444c2488ed11aad071600280110d6a0f840e28d5107de0fcc5ff8d531aae421c6218093076a220c0d0864c838b0a8c002822a80fb0014008807d1a8a) (ReplayFast.packedGroup 6 0xcbc80487350c921ca4259870b15991cd620587348f332bc42778a39139a082c2a68cb70e921d54296839d157d1e5e2c892968ee71ce40128ae30ee64b942f78a888f2b2be439c802515c6178c3b94793804a2b8c39c91d68ca704ac3294777866200945718841108a431c1ac835714da0b2454e9461139a1ddc17f8a89119a04ac3298af91f5a1b8472f949d15e253148c8820b037238e23bbc0250b16431c5368f230e722bdc2f386c68e83425c922473580ca2b6238ac5f922e64ab497f82ab1a2d16ae38a92de847b1544105823c8b170094571845f119914de57c8eff119a1ddc57b85370e720094571845f15f23bfc26e873f0e821cd4972877315123fd480385ab0ecd14de2ee802515c6233422f8aaf0b16072c56c84b30a6e4ca45668a3914da3d644a280a3185630523c8c2b3139914de557802515c62a74a4b85368eef0094571845f1f921ddc3c1465386820b3c329458b804a2b8c4668aaf0396162c8dc83390222044c54e92c312891dde3a1940f15991dcea42858126751ce60128ae3094a2b3236bccb7113642b2362c2cf0fa51b0e0e0943a87b712a41ed41578bb6055a2b3c5d721b5113e25c84ea886313bc2f943c38bbe4b82149c46527bd074684c8644804b0744149802525022bda012c293004a074493e8af1157e153c6c38461073a3eba149c02503a249f45788acd157e0a4c56c847b15ee1b5c1e1837706fe2bac28a85e709da17249b6930c87870a4c56c847b15ee23340e8802524fa2bc455f854f073a179c22886c308610a4e4668451004a074493e8af1159a2afc1be8ffb073a1cbc38889cd00ee154c1e141d1919a00940e88ad9096e1ce42278af683a32afc237829303a22bda149cabf08de2b34254837d0bb63bfc14986c50bba51b44a281130ace3fd425893288d8b00940148acd157e15b4314857b0afa2bac1bf86c515b212a4237947f05b6428a362c02523291aae258862e85270a4c54e444f88f613aa149c293155e1aac57b8af925ca2a241a08293155e1aac57b8acd157e113c57885f925ca35bc5448ad9059e3fec3e986db0e51113e1498aaf0d562bdc57c8acd157e00942f592e515120e74231812b059e113c3e986e70dba0c4c39581551ff61edc56c429395f23bfc5668abf05262bc42f5873915ee1b144a284ad03820e74231871b15d615eca1d8f030dea160439585a7055a3fec75f8ad9151217ec6b7471b8bb2152c27785751fce16f2362cabf08c62bc439c8af7157e1b1425c8af11dfe2b3455f87730af60e743bb8ad908160df4254871b1ba91dde23d944d074a3eba3b9cacd157e009457585d909de15d42de874f0ee212a456c919508f638a239cc773157d0a4e57c8abf052625140e0873915ee1dce23c81d08e732b3455f85f91ade2b647fd929128750a4e28f8eff159a2afc1498af70bf243f46b7845115b2102c1be84a91baa1c7e2b6871b9fea1c4e199949a85272be419c8abf107e210c30285e308f2453c9cb86f320360fb457587850aaa1bf494a90ab039206fc149923c8d572afc38d86ab096e2b6423681d08d572afc9f686ab0ab62732355c6ab128a1c6c57c8eff0dae175c937877d0e251aae38d8af9004a13ac22886aa8e371b5c01284b10e360cc48ab471b804a2afc93e8af10a9e2514566802524fa2bc455f8405218e361c51c80b1073a028c6db4713959a12b439b8ff50aea3fbc2ef8aea8d5718c436b8605157e0cc43798aeb159a1aac1e38ad88daf2afc2bd857d15d62b3451c837f0aaa1c4c36b877b0e964ec2389cabf0af62bac2aa8acd06fe009493e8af109de49cc3a8871308c23eea38ad1a70a11195625581130caa1072386ccb713991c2e29d8ad88daf2be42f1855508c2181a1e3c5e1239d07460e88ad915f2233455f8acd0dae181438589450de62bac2aa926f0f021c4436183c68e1712dc2f08af90bae3bfc7728a3926522a743778065155d1bbe0e08fc90ddb429ca1d46d786ee2b3455f88cd06fe2bac7468af10a9e40bc1ce87810e220f14361c077139907460e88acd06fa2afa0e8c6c30dad0096566802515b212a455f837d03a22bdc26286d7a95e2be2012c6d7159a139c27281d115ee175c01286ed128a131c3778a391856028c60d91c906ee3b92377c5e12652472470a91b7081a5064949849c8ddb009427384e503a213143798e15236e103471490dc8daf07449f68af68d8f3fd48c041d189ce0742361c4a9159907460e8928115f1074687e8af1004a18c455f9119073a139420186c303a21b162a989cc8d8718442fd8a8921fa2bc41ce859d055627342a9820b1ea507462ee85a70c22186489c85fb155e3e9c7ce4025897a15ec2be8aeb159a28e4262802515ee2afc1bf81d121fa16942028af12232152c1ce8fa31eda454c7178db72982098c79241d188f62b6425491170e5e1d3c9e789cc804b2be477f857d14722b342bd8aeb0ada074455f845115f217b41bf9309004907462f6857b15d617642be8a39159a15b426985a5157e0dfc23085551dca00943cc8f6f1df207cc07381d08d7f050c1e846b7a62243b204dc09b1a091ad67748e83027e3442359c4f30b0614aa136c0a3095a3f4413646b18bb2176c5c746af851209fc1958dbe8d27132c8bc46918af23b0a342c46108ca115c4784681a7364e645c68463120919ee2178ff6873f)) (q (ReplayFast.packedGroup 6 0x47cc2824b53965e15545a0443b897610ea59fc4ab0226107259dc4f903ba145a3f6d1c527c11f363f687cd02fa05cc6b4485782ea215a594cdad02fa3b9a580c6cf10c12be605180028a6702340498d76870f106402483868a63175420ac415082600da027c04f1fc2030c907903703ba14cc29894cc8a6714cc83e804f1fc2030c57c920e8a67013c7f080c3241e40dc0ee853329992be60ee87d104050a3e252931a8363186c30f8b52835b10bc09041ab835a06ac0d281b11d4906b614781a3035a392a147ce3d1c6d008e0118d0481cb02646b14001851e039400092d895ef0ca418f4af19f8e3f348df4aeba1760bf2571c02910852b6628989e6959b274455fc1f314792abe25684a912dd2a767cc94ad1e892a2622b8adc8b1f163c0014a6f86ae415a531d341173e117c47d420f8aee0acc0f9820e8f57124c3d5848d086928e62e685d10a7d28769de8a6f0ae62fba26ec5770aea28ba1ecc3d90e7a1372503c333128d16f62a584ef0b7928062ff89f3898a190a2a3c35f0a8d27c62ec8eae939b202c59d49458c861d0c25e94729217242c55e855b1395241e2f285510c111cfe19c890689bf1cfc0e584de924b25d42a8892089bf4d9c26f491f813a217a489c4f30be5242e2a894048d5f20fc357414182823172483c34f214e4252482c21f24320a8c13f419d833a2b72092c03300420492471c8e30aae156c5ad48e3a63a27ca470c0dd24592376467894702262b6a46dcb3f094e255246ac337062523360e3943a915b3f2c90148a99be64b8c728489d8ba20be215cc2b9201e05ba44ac5db1389224e0e38f02911f18b431594b70a351bb656f8941038e2aaa14dc6ed23310a5e14d82971e55223644c895d039625c2445d28f092d222618187fe910f17442e685d32422492a441c30f093921fe1a0863a82b7068c0ad43db8aea0f6a359c5eb0d65166e0e5859a83cb0b5c0f2444b8346112a15dc041057521b62f6931690c315cc61e47d380621f4a3e7c5cf0f9d217e253917c90af06b4a1f4811845a482214ac5c305291396272881083c7078ca6a485381ba52320cbc2c5032d21160b994a28fd318143f447af8afa1eba421c4b3232921060468d6c907f03b474448098bb64632402c57527451f4e00e94308f9f104ca1447cb81ca3b5a09ec13d19691ebe19794428f471a14485479b8ade48123ccc32926791e56267930e89fb0b5427e47938aaa28723c8c36506de10e22c6c059204d056e06f815a80b70474090805b239106d60da86350b190a562e485d105291dde08d81190d0d16ae277854908ae16aa3a0c36507211ce6252838308d238d20e8c1d10eee096457b86e11b6507460128ae315f212fc0e8459ba876429c2cd41d184b22bdc0128ae308ba1ce412c8af703a200943a08ae28eef1ce40128ae304b22bdc0e8845d0bce3ffc30344ff89fe0a2239ac4a326be08aa0e8c1d1155e00943bb8ae28e3f3fd43b34669838e19a2387d3af1f7d162e25f87a284b3096456c802515c62b34252858b03a22abc3878945038e138c39f872b119a044c733470f8e6a1c7c12c8ad90bb600945718acd094a162c0e88aaf0e1e1dde0e588cc8e6b17740128f230e1712d4a48425983a22abc0128ae304b225140e38acd094a162c55f84e30e7a1d1c7e586fd139a1c2c33490ad055a28e42be873515f217b484993168e6b162c3708e5f15e216041ce855307b11c2e0128ae3097a12fc7d68af88d8b15f47374259957e009457181d1155e23340e58acd094a162c27187470dfa0964575857b1cde0d443c88a3884b312942ec837f0aea1c3c12c8f23079246a2324c3370d8914de2ac85f5073a13bc105852c829b04ac0a641d183a22be429b81d125ca2bdc3248581004a2b8c57c87391f1d19260e88af90c922bac385873515e217ac4e6802515c63bfc39c8841108a52149728a3915ee175c2a8879522de1ddc9748ff50b9e465c115918900b24cac56c4777a90a28e438592e515ee175c0e88eff0eee1e4c4a2479583a23bfc3248aeb0af61ddc4a2851d0f270ddc7728acc8ee7087c90a84f90a2d1cd6746936509ea180402e9485211214fa394c5a720821c361d085408e17074457c8537951217bc0128ae303a22be425f853683a3192457586e115e2074472f8af7139a154494b8a89041615ec3bb8945290a3a1c5668a391856028c6cc41d18dc22bc43bb8945004a2b8c0e88af725ca3eb44e688cd15125314a4e81c3041604ac72241d18b2e162c3248aeb0dc22bc42f8802515c61ce44e685510c0e1e0c3a184dd097a190c0e890c70b9618b4a2f84968c93162c39c802515c6192457b870b1dfe2be425f879514724074978470b8c922bdc385927d15e23c743bd874b218e1c3451c470b8c922bdc42088450e521c2c3c947299e46133c266832927751c2e2ba8acc8c93273432494750e522bc40128ae30eee251446681c305fe2a24105812b0e6a1c2c2fb8643279a52741118e688e6b233417f8a8902561ca4578820b004a2b8c3bb894503861534307870b0c864f34a4e82231cd51c2e2ec8739004a2b8c77f870b15f11ca62ec8777128a1ce40128ae30dc23bfc57c88cd03861c2e25f877314c64942324c02515c62a7432492e515122334370865315f1192657885f10c924b945444649953a0b3c57884ef1e4617640128ae30f32) (q (ReplayFast.packedGroup 6 0x2e0664c84ad094e2e0264cc971094a25b264ac1f315753236265864288770ddc21d4c87958211944604c79974a119447a4c6d881a4cc226fc76709bd21a671488428b7f11745cd4547a38e06620afc5cf0ba6151a072cab701ca16fc6368e5f274e057ca3a82ff0dc2531455d8121138224e44608a7d157a1534089820b1c11057e742832910d2431c0af4c6d8b7e03943709475060e07962ff82d3251249d40f2921915d51336266864498370b2460d4c678b46191260dc47116224f2a358c45712ed0fee26283fa867f179c3264157a70652ea072c0e5156d03ae07580b081cb055c55d92d30d62313463a87370e9a1cb44e08c99067e306a00cc01901c914c600c8530882b006420a458d803216323bbc0190eed1a1e00c86868a4f00642934c4f803241ca02fc01900bd21ae00c886a97c700647aa4b0580322c125edc019232d2ebe00c8e2497270064a6b4b5d8032378a5abc01917b52c4600c919094a70064a0348fb80324f2246ac0191ed121a600c93ba8f4f00643d3479580322f8a349c01921bd195600c91768b6700648bc45ab803243aa238c0192019036600c80d8806f006401b42cb80323f120abc2cb02ae2aec55a8c75070628043dd84ab0bee313430a845128fd0b2e2df8157127217740c241578b7e055c5ad8b5f059625742558b5518ea0e0c2d58b5d0bfa164433642cb90d211c20c2c2b505b5055e46081570b7e2aec25c832d249a061416588fb11de4a8c47b42cb95760b2c5604471803212e426294950f2a4f22165c471157a15242f28c691569061600c85fd24fa4f3434941579576055c2ba8b890caa25b20abca590d6231343c687370d3a1cc43be8157189e25dc08981c1083e06142048155298d055e52c8c4d08e20b2c8c083830b66055c4b647bb822623021a8c1c106a116fe2df8ab68d1707bc94645bf8b7e1eec55d85c5095e235434549ff88fe43f246acc7511a91a2e2058b9d0ade1a2a3ddc7bb156d2356229840b189a368455a47bb8b7e1ac455d85c5157212d48e087f50946313439b872d0a762ad2345d3b7189a4c2c6ea45c58bee27ca2dfca910d6216fc5c78b7f0aea17143dd8aaf0d161314258927d24ea2e4458484ef059e190c32285cb0b822e4c2c0859f298e3fbc0aa922714a51eee2e28b7f0aea31643dd45c596fe15d45ca8b570b8a25bc557921b0ef623545c681c70366319a46ac4c5096249f45c88f1d08a209822e2cb9516ae2dfc2ba8b930b8a1eee969868b971a2e542facc4d23ad171626285c524fa49d415a8b911612294c1678337253e09142fa45bf962216fc52c868b0d6206cc3dd8a6115761b844ff8c4f11aa29724ffcc4d0e6e1df43968f1d19191eee52c857d065e0b1463689ff17122ebc63c872f0e9e1eeca0d81ef21b127fe63a8c4d0e6e1df437089fe96231a2c26284b124fa49d420186430c8a172c2e085990b46167c24b8fef07a200d40108225040a20544e045f5a9121dea2dfc0190d1631649698331096a2a4435881b3192a16fc2ff927510ce133c92693ba8b7f31346438baf18f22c4420584f10e620b3c2fa85be990f31d46268737190e1cb42a48c998dc2323264acba517062e8c648c5e70ae231348c04c59866212d42e2937c93ff3c745c28b9b13fe155c068468b8d621a2c62c8abb14b206cc19f8c75189a1cdc6ea872d0b66460463c4c8d970a14ec5cd4c599576316463ac5750ade2e1a62cc68b14b2131493e8c5894b312ac254896c8d1729649698c75191a4b4c0d9833f0d15323652c84b50afa0ccc317838d036611f419f8c3898eb31345d28b8317322e8c2b891d694b32a4435884c524fa31b42e282b524ea298452c84a91569171600c8dd3098a17142e0824b2791296652c8c4d0e6e1e2c39686e318ea2d540358b5e98eb32341228fc318ea2c42646cb8700d62eba52ccc4d14ba29648948a3e98db2e945c18ba3095215c4636468b8d1623562bb8c4d26b11a2e6268a5d14a2523c52a44af8956128c4b8434f839623d207dc2cf11aa0cdc6f59021069e03ec0bb81590d1612ba643cc4d0e6e46243a685b10bd207145834c819baa16cc8c04c79971214ec5cf4c7580d62c1a636cc4d10111ce62ab89e281a312a41c187390b6216cc92780d098d30f6c8574c5d88e23172633cc4d0e6e49443be84bd1e3a49f45c84c659b7e19023fac5770fe9055e23881568ea71d4c9804b01996e07cc159875396021d4a62fc5570a9227fa62ec3db230d316e2f2864c98b32b0455b8abd067e16ac55d4c558166497c029843882cf0cb40b3901098a7468c24b4c51865a4ae211dc5510475313e5ca93d11749313630e81d0989705b402d4c49896611ec13048f3838e0704479466d898a18fa271c1c5234e01a21fdc6430b82172c32283291a6e38ec25883fb092d098626284ea848f40a427140a5808a09840ec80a50cda091a622c21927b523b64768130829b11940a64c438b5e16e490e4c3d86524f5c93f4c378b4a1ffa619c4a7200130be15a80ae9837153497b4c13896646ba606c2291cc1301e411817d055d30162bf8e6e980707048824c01866e43247e141958332394c0ca4bff8ae2193239cc5750e712fbe0d481ce97db10bc9fe4bab88164c0a510c23319bd287e50f8a2117da15645d54a218aa615345d24a1f9406287c2a58a2097af17442e685d30a86) (ReplayFast.packedGroup 6 0x281625b84ea816b0b4c41980b51771202e4058aaf0aae2812557c45713f129662a0853f09f63f6a498c6050f46120c49849cd8c560ccc85f434f869e3b8a4b8c62b217d0d3e471880f0aae156c1a78b9892df001420280d892630e34302830b1f020bc4479c5570ab62aea46fcddd086921fe53087669017156c2aa846d14251f96460855511911f3e2c684388f572a442aa8a988ed32b0c2aa8aee8e733a2c5b84379881a0de235bc3f106bd140e2f391810a0652ba2dbd27508024a5a2a1c61f203909b62bc826c895f12c43e7888284c312c413044439d2610fe74582fc86f3178435b4345989a090c5ad43258c3640ca172c61b0c3a2fc215fc61d16990a6e07e8378849312fc22e877e841b25742568b5483b724c42568a5082ef29645578b7e82af1de47e5877b0ebe39ec25e83251b1609041e4917503a101ce53e829b00e6321c8cc877906262a42039c29b14fa202c0bb815703b628140398aaf09562dfa039c2cf068217a42eb8457041a1b743ce8072841b486c2ba8b7e83b72cd459884ab165e15d439c856682ef0a6c53e85e902ee202c8cc877b0ef21b947e586db057e2a441a082cf1dc24e5c6f582e306220b9443f81db095e129c5c641db83b60fb42f485d7189a083480e856f049213bc22185b685cb46643bd86e50ede055416787790db617a41a082e304123b8425e85d7157612c424d84991fc610242e585cf0b6e150c27784f117510afe8cc877b12e6254c1a093970b0252144b78c4d1262296480e429b94fa202c172417790160094072817705360b941a282bf0ed22d643d588f3087d1eae8bd8970857f466415f83130ef10d1614d834508a212dc27587ab0f1f103481f4345a3321de418988de85cb00945d389790bd231345c58575095a2734326429b804a03945898b0d15fa252c581829b1f7a0a6c22885e30bae12dc2758b07097a15d4256865885370a6c0e088d682ef202c0bb82e5068a06cc01280e5140a41342288c4d08ae2dfc2ba8aaf0f1d10fe3f2843f243d281622b8b8e8f1f175c3b38fd90f1e1e7415684bd237e13ac478c581083b18a42d3434582ee009422b8b9685cb05dc22b8b08857f2cac4a991ef166505de4058345004a17a40728a0523321dec3bc86e50e561b6c46f82cf0ede0b949f191eb057e2264478817702e6107215fd1eb03820afa46fcb2b12a6483446f4a0592f22d8460188fc868b00945898b0d15fa252c58485e309560d1410649cd8aae281243fc87f1731202e40589cd0d612c0618380ee939b2a4403788c09017202c0128b13161a2c3c2f190c7147e08444eb48f58482065a405ca7d1522009407286b1101601bc472480b82e2321c15f4769a2f62cca358c02515850afe1678fc71dc22bc414d8deb0ef61e141f686e50dfa0c44a3490ab051a0afa325d41910850d162ba8b0686270d047e586e30ed212f418981550f6d0afe073864a82af1ac44b740e581ca055c5814259807e0d120abc0e5057e2caa072c9cd066e202c5894025804a055c97280e5004a055c2fb85e104b212cc61e425981ca00940ab8259138223d410087c70bee219c18e84710dc212cc20685e129520ae4009849d009a38aa47ac0e500ca055a12cc15701ca1b1412c8c7514d9096607285e1004a17dc3628201081a0c7409a8a2d13c623d44e081f314fa09645488b01118123d607285e1004a17dc362840d13c60804516831d026a2cd44fe8b0d11ea2e8c64a8b018256091472a49e3a422095a0abc0250bee03940ab93cd160249d437089e305a617dc2f0840d2556402c0988a5585fa322c17c49e385a606ec0dc8bb905f923e62ec8e9e82af055c6248abb0dc22a8c4f189c114aa23e42a68abc91f328b40f982b30ea62ea45ce88f893c72ccc4f18a4311be2cdc5cec1cb0dad2c069d9802494ab29545cd8b01173931260728c490049055e07280250d8a2aec624893915462ae40e385d9189a2ad49a5857502ad0c762678fac860b0ca42ff9275060a4a5a012c02515810c1618e9288804b0c1401280e517061b8463a8abb18da2e0462685d70e6e1df494f8abc98eb3a1419485e1096e18bc63a8c1b202d31d619484cb0c8a45441ac4025957631d455d85d7060a31340128c9f24ea1b8425e8c9d12722ae4253878d0ece1d0c3bd8a6320623c7447b4c9f860a2aec072806514fa28b40e893c51381327694b80e50bc212ec19891512575009655d8305152228040728c9f14fa0b3c64e8024993f178425b937b14593276122840d098a531c421815507920c5c912917498f31784a454c6d8d8a29b25d2c3fd06bd2e0e63a8b830ae22e8a5d0cc4d23ae2ae2182c305118122362a88ba089bf13145714305860a137c2568ab489bf2b0455d8c750bb231343b384de860b22343fb830494af09149a6488d927203946368ac1190e22347e38a910ef21b6c3248aa2911b280453e44df8ef63f2223bc581252d0c1652b91f7174a25cc4ae8477111a25c426f85ff060a25b62428ee289bf31344b684de974b03943628ba50fea2aea5d2d1f7189a1d9c3bd8fc91581295e6268c7901ca178415a8a57190e1fd45d24c7992ee25cc2f38465230225b62ba896c974b3134a6e8ac094af03942f082b518f2295c5d2857917052e9662694dd1749326e3a4875d269911de4bb889908ee25c2081c10300b532664a584a71615)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2844302800f0de605ec863857b03f627342ef80050d2614140fe808504ea1b04a24812f023e223418588f2825f003c00285150ba217245ed812f05f914165088605001e1bcc0bd90c70af607ec4e689fd0a2d05ee007857b234607ec2ef8e8d09ea3fe428291bd06ca467c3e8911502f620fc6f8888282f7003c746836502f5153e2eb855b0a9e26dc4948ee51419284600786050de6517450993f328922842509c1770ab6153c3d689289423186c3f486c6940b2a5c19c8aa885373a2c14d47d380661f4a4fec30b002127ae1978358939b087ca0e9320930313e410f801092eb07442b88ac492e3102c8ce841a843718042ca821b0a7d25be568890f8ae207423c9c9970382071c48745bf838e2cb2282c57b25d2448c28b4283884a17520aec2830c0a003c37993f302ba16fc2f1901b12de1e0c28287430f2615445cd87e512e91e4e49087e513f516fe3c989710aa216fa4b8c45d13f51e4e239879292df178c2ad854f0f2624a425f8c3292634dbc0144869a1e60a12282cb4713d505761418605001e1bcc2bd85051262057443490c712e2173c4b790530a2210da4b7c00f123a03f48db4869801e15ec44685df12de173c2e885c909f221a24b7c00f0af622bc974851707164d04a2090c7227905760078283111a14144b792e702ba25c62bd851722de4e54098496f8af622bc03f49318a0a003c2bd88af0506223430286f303660484a2090c7272a04c400e916f284905762e885c909f2057248ec0050a3a145c47bc38b17b507862e881e091e7342c70e81451dc522bea3390370a39223644685510ab623da446c8ab0a9e22ba0aec2f7043e5074161815c90d30bf4645941d0586169a0f0c1e10a2d1f9625f94728f570a8c64547938ab6153c50c4283801e15ec00286011d1a4d9427a805d0f561814007857b0de63a349b29341090a1e4c02e8601071e468c1b292ad0fa2478c2c082e905e60a0c7c48e7d088a1dfa3c9ce8d26ca017427a86010af600143c987aba89a4cd410c83fc8f273a349b2805d0c0215ec1c791a306ca4ab48f182e925ce07822e1d00b27f1113e2ff8c8c87f312a44c043bf8aea15bc5e6435ba6ce51ca176c5751f71003e0078164857f186c2eb84e084b312b45db41d58c3e0afa0ccc3f9077d058619884b502c207520b2c79318be1e4c44689fc82bb043c2d340cd880e03cc1ad40399826307c3db400f8072180400782d317920594944400f82ba134c06680390c021eac2028199009a0e3486380d302424aec0b88331097208042d185a511e6003c17885c3185a302c614853f04b20bb461241d5a26a07520ccc4050806001423890170331057601c815d0072033422787ab02420cc48e98121096a1f4c0b093a08f5700e43d587cb8bc20cc425d913325751eae066878f82861dde9608741881a12cc354c88301fe1272227c039218e29843cb8769019a0134a1c86050bae12149a091990efa113c8e9838d0f1e3f6c690444f807218040668005089e1ddc08d86a90a7a31143a08b5c8f1f4b4c39b46a98b26149a227c12709661e3a0ccc00508e23a9c06c4165a18e0592066c0cd00720576863815c82cb189c21f40cd819a00e43cb86a908061da430280050906202c8638a6102ca0cc425c844f033206e42934165a71a05dc2ad81648d531aa406680390f2e18140d990c72872179c3b48a610f9629841c687ab20aa03b4887938d1a424b4a3e5c97b230105761698bc902ba4a223d5c33125410bb61768a6e8f2b03049ba46a98c0a1204066cc1300723074325903507e600149ca8471081a12cca0c849d019a0d6233dc55b0aaa2722282c605090913ee2f0840d0ba91346a258ad0883b00841e843fd8bc20b2c5824391855a169a1a7c45d14210b5631585a6859b180405a416582ee155450584a9142500e64988039059a16042c885930ed205942e982d705aa0d3c25e84d10efe12cc0dc845111be10cc975849c869f059416982cd0b221da42c088e3069e11449cb83390f55059616685910ed2160401c8165097a4d043bf434f90d224c2166c03912620d3c2e98a390a0a3f8c370884307fa0b341afc4d1037212721a7c039126218043028165090a1784302800506164d041a7835f174a14f21afc4bb0b9e1ddc21a4165807224c42f08605000a0c2c2429341069e12ec0b2840d2392237c3ca42cd800a10749ca80ba8073238c302839108a20c2c01c85810b221da49cb8339059a0b4c3d542cd8b221da42288581272e0ce430082f705f23a2c5dc87aa80730e44273860114b2100c498839108a212dc2f088e324fa1da48cc877b0dca00e416682d30a0a3f6c010879102860ad44e6906703360554a3487aa8073180449885e10c0a0e4418584b714b2086c93e87e512de0304043835f0a7a13ec1e884510ed246643c286fd11c6147c00282f91d1604bc343803912e219ec02b94711c3e1aa43e58339123a155c4ad49718072173c471851f08723c2402987cb067225c46d58b528f9734147ba8f770f960d324b8c3390c6a2d4c7c983d51b5d1f963008a592652189c4b891d8872324c41c88aaf15fa16543028a05096e001459885d305d20bcc46f85b301823f8403f87e496630e442f0860106160be4595c1bb11d92abe3009335155e4b3a57ec6010a7a3f6c557c40f06ca47321c8c4b70b9e13ec46f83912399) (ReplayFast.packedGroup 6 0x26bc32481cb145242b44de4a4d894a230a4b1caab000217a4303877b149a1cac4b18a51926e22fc59f8aa692c700042f486070ef61d2c52885e112c612dc99485e90c0e1e043ad8aa3137e22fc547853700de2ab43708ab292c729344b180010ade296630e9348949b00042f486070ef61d2c5268a50906320c415a4a5195564c04527c9bf03e628aa526c5e9149a2aac2be83330002181c3bd872b078e2a940358aa6949b2aac00085e90c3a15bc524c9250c9929061228583269928e608984ab188635ca50fc5730ae22932502ca0515cd28664a08fab1591285698a876694270ebc6874a118ae615c4520499391e6267414948f38526426c47947238e46264a506c5731d8528264648649153127f626f8aee93f744c45244887926e225c324893481a311a4068416582ca287a3b9c5c7110d06f62d781bc83d307740f447358b9a27ca299c08f0a65128e30e918a855311a439a40bf85fe02fa14cc5d9053108ae251822a85470a8c3b942078c3a081a0dec621037905260a482a891a7039c46941e9803e07a24f2c095175d2016254880493af349c5f149d3a6862d5a2a3d09b0a8d26be4598d331179264e801893e931f47ec0e8498d8afa0f1a4c5cfa91f660ebc69c4901920212b444f498783663e5201cc0d5007126065b584ad12cd25ae4b584ad16dd254612e934c82c303040b04801959612a456b47ad8266426c208880087f325443d683f892ff25fc4c784a9130525fe25584ad177525ce2d1864092e317842be946d18d9258619d89ba92bf17a42f28b24921b09bc95747bd88ae24322d0c5c717ad084e0608213257606e42d0864486d31ef46b583691d3919b630f861d13c909663368259131525463d6898c929f160c0e8494d964211a458e4921a06e4d1a485c57b28a521a69bb8fd315a520f641e8b1709522c6a41ec4a509462c521aac30706a91fd611788608e531ca44c984a9130d1ca625584ad177d19ee4b084ab0952257a147c28f1412129c491466d895612a44bf41b587da06d22a7c5950a8114362dd850c895f3e94747893c87d70fac58a84ad129d0fae25584a912990b2e4a884ad16310006000890a80e712c403942bf90d20a020abc1ef268d01ce2e4866c800312bc0ab85e100020ad40398157000212ec25785e1265101ce33d8605001e055c00084bb095e0014039857f03f6153ca268a5308a21fdc6268a7d0bd24604072c1d10ae22ad2000c67b0e5212bc15f800f09ea055c0fd80051c460b2c2bf944d0bc22484072800106560f1a072c5fd07d617547f68bd6800312bc15f84f5104a055c2bf81fb1242519c302800f107a0c0c33d80e51a0a096c28f83c70fea09d479c87ff00023d92490c67b03a22ad42b88ba0868b3d2ca0d42bf801e055c33d84af057e18142be807306560f1c41e8b83068920f686384ae857f0094302857d00e60cac1e38b0d161e252c64c8b0b162615bc0328b03038e0afc25e8ae28e532ad42568938895f19ec0ab883d26ca3a342bd8605000a1b84379800f095e2484394859512e22b8c26385b28e831d048db44af801e20f437081571d1a4d942bd86050de625cc2f084b724fe1ca42c9945f071607fc8b781dd095d25ce302883d0dc21bcc33d892191c62e045d048e391c629442b88a5a91c715cc2bc8b868ed325e42568b8a868b009462685d70ed2238c19d83450aae27ec1218920868b25cc1a28b98907b19ec41e477f93a6274233dc157001e19ec2bd8e8d26ca1ca42c98a750af6003c74693650e52160437084610ab627443bf84bd108525c619a83c68a072d2c2528b4082af055c4e2855b156d055e5ee800f12e2055c28193651d1a0ddc30286e10de615ec2ef87290b0226042ad8c4d02ee07446408571295e2e2a4c0c00f1ed6406c3bc8fcb0ef61cac4e889812652128496f45b98b72106a4c0c9d30c7125c64c08502901712c444147f5a0823a9c10e4503a8ba055e370880b001e3dac3fa857d02ae140c5d38b0d218e2d6c80d87850dfa25c2281c1570ab627220abc5570aaa27e43b489af001e15542ab89d70c0a01cc7b5901b0a06055c47145038aaa31340bb8502935f1fd44c0d2e7001e42d23fac7f50cf62aea3fac00f0c0a15542ab87f500e60b6c62685d713f22484255918c92e32bc42c0839127b114fe343853e924b2aa42528aa4923b13d4002944d0a2a4cd410c81048507177c28882829117187c30e8a488cdb173c262888b0cd91f3e19983c28c7f3b6c88d863e8d5f17fc57592748aa313d495683652669003e00786e112150ff67c38a2f0ae2293a1a7c599252d04161c4810485f312e4802417ba7ea45620aec5c90ba20be407e813101a62602097c457069d041627a838b07f9003e007815d025e05ec2bd84b70a9e18142a885df289a3fbc00281fb0596273401b830b25820bd408282fa8aa315ec25b854f000a07ec165944d11aa478a2a7c01d07161abc48e417b82ba181400786f30af604bc25b817b27e6186c2a78377268e45bc357454f8bae153c49285511dca50ac4d7455193ee15445c246afa89a177c00285150b9e17243e7417b8af651343008e8d26ca13d4a5f412f9422181400786f302f6431c2bd81fb139a04bc2d3850503fa1abc1bb93f30bc6284c50a944912e11abe2bd80050a2a17245ed830b27ed14160fd86af0a3904be0ae8403080a)) (q (ReplayFast.packedGroup 6 0x99c9df935a951b326c98040a98afa02a236ec7670dba36ea4a6c94d26912a1e9088c64929b25343264293881a01cc1494a7983e62592537cecb1cba04fc6664a6388a62c7a52dc12f1436114c50b4a5181e6101a523c4a70cf1290e1ce8bb2824f1aa41e8936f01aa049c24c4039807230744054a218bb2435a50fc63d1085286630f861d16a1283e7eb8640941b52743214a09a7ce379c654813b1c8d27f62c78df48ddf2f4c4c186ef1689261e2408986933716c44b2452b89de14aa4a6c5e50bd225324b5c5750c4923ae4b588eb0396266a4b4c5d91d6923ae475896b12d127562548db0937316049384911873e04ec1a348ef922222823e0c7c111de31da01cd4c9007238aa4d7c4ef0a52474428549938c364dca4b8cf4d050125b6960849e92d7070c0e08b76922324440e388ea92cb176494148e98f2623a24adc4bf17d1246e6878ee7027e3a02011c0231ced22a64dc8c3f141d1f5605189d486d30da464b4229a5ae08a476947c19152051470846d19a421b443ea87c08e4f301c01741758e4e325c1d78cf30006246c0ba8dd6923737b41d78dee91df4b8c64947758af613e428d40799f3e01e43ba43698f9a08a41b447b3895a4072292ca6326821eca290c5210a4614947c645219e7a14847a348b7a6661c32129c2c304a62bda443d0a106b120f641e92db199208b478a483d9e66288478042e19ef239fc1708f428fdb1fb498047f1807a00ec00141d381c6074a3e0c6d11a4902de05b8ee68f67116c23189108ea707cc3a9473588ca11843e0420d92d6083439a84ad25fa259239acb6f0e672d5497e8b688db72d04256895a8d7710340cf836709391a1e8f28687160919e62f3845d23111946a2f93f50b9627ca14cc6090ef61df43a582988c93187c328452d88ae31a2143c099012a0a1a26fd05519a90c4691b855d0621113627985830be50f6e2be9240878b129432640a98fe21a4c05480d886a3173463243098ae22912173c62d0c561eca149c5fd047b1cd42ea423b8c3a28320ebc61d0bae4a720cfc40d28661eda0a6c61d0c9901be0a6806f08c223020bfc46111dd05462308898829f15c4563414d88ca01be0e8806f117600040a6806f029e05440bf860d0f0a1bf451382b306a224ca0bfc0010c1a1dec2eb891b1f5627620a8c14f00de00040a885df0af649e453d860d0f0a1bf43c087111376289c53c82b321562a343708a8714fa0e7403b83c482a318343bd874b1376111c9808a84829f01bc0a780010c1a1dec2eb89331f5629fa0a7c06f029e15c453f414f80de053c000844d180a20f452c414f80de00043628a850c1a1dec54083db14fd05360378a7a81f74154026819e80df08ec07d80010bd2181c3bd85d7052601bc0a681d7000217a4303877b029e1e1437e87810d76175c0a881c11f5642b45174151925e24e4159807727b208f44a486e11285053e372861d13561ccc48c88a50ae607046b991eb138a137c4e8414d80de26fc5158aa30ae622fc03b89370bd2181c3c186890c3a04ac0a7815102fe4d22037c2930bd2181c3bd86050612175c037814d03af225c7d588c2829b1814296406f80de05342bd85df0bd2181c3bc86db0ef6175c25b9193110e3eac46185e90c0e1e0c34481c103ae2a4403b9232829b17a4303877b0bae24647d589c280df17a430387790db61dec3958a51117e26fc2bd85df0bd212dc8c98a8f059e01bc0958ab305ce1b840a642938c0a0c24149872312d90a4e30283090c0a12144c988be847703ec2f480010c0e1dec3c087790dca1aec3ad86db0526113411d86488a5b120c4c9423b83de177c2bd946d0bd2181400086790e661bcc370852d1a6608ec54d4679a73e181418489bf117e2a3c515824528ce2a8c03b8ce88c9303ec00082930bbe15eca36844d26ca17a430387790db61e043ad86bb0ef61b9433c89710a5a0acc69989af15222a6c03b823c8a5b14b445b8649148d14b6279820b1b7614b41ce8a4292e30a4c07d85df0af651b4000844d26ca19e42f486070ef61b94399c9ab1a6626f233cc0010bd2181c3bc86db137e22fc5478aad059e19e2226c5df05690a4e00085e90c0e1dec37280fb0af6177c22692790e6626bc30284850525258e08d811917b523ce89782228e671134000861d143e24949a4444d81f6301400086050612518a115c4bb238505361058aac81f717a400085d70c0e1dec07d8a1901f6258c0a68ad5000217a430387790e661b6c4648a09081604ac22684bd0052362a0a6c0fb12c600042f486070f0a1bf43bc86db139228244b88a3514da4d6c19d89fc81f700044b1822b01f600042b7861d095e4d2207dc5e90c0e1dec3a5927706ee4c042f088f309a612dc07d9329072605344c6c8a503e622ca0a6c1c1029a044460940fb8bd2181c3bd874b24ee18742b7841706ee1e1437e87830d121de436d86e50bae221c9a48fab01f622f4609812b03824e12479c60506121c8c7734831894e4d22115c963000217a430387790db61dec372898d045629bc3028483106108ae2f480010ade187430284810526231c11588c485271814184829311e6471c84d914a931b00042f486070ef6258c3bc86db0dca296c4c68a6f85b626bc3248a291bca26f24c6c3331319296e00089630bd2181c3bd874b26021e1437e87790db61b9436282db1d72) (ReplayFast.packedGroup 6 0x1fa430387810eb61c4410684ad07fa121c565858325fa1e2419c8b2e890f1bbc480420d8fd208340e889430b064bf43c4833912a50836106896685cf045c1c4837700020044173443f8ae21cca173c4b70c0e1e043ad87110ef61b940cf815503a215c41fe82e716864bf459743fd8db627b2161c0b7002200043f486070f021d6c08b86050586206ca2b83fd087e120624291c8887f181c3bd86e507162f6c1fc84b3296e0d4c0aa82e706110ff62e48605096e52dc74582a287f34c542b3435382da1aea161c7e907fa159c106898085470c2c44e42098bae08243bd86070b5e4d7a104c72b0b71045e05b8117041228044bd42098002082412acc4d067d08264ba8117016e0824500897c8413115c000860d0ef61cac96f8377268d045e000811712f608243de856708ae11745da42098fd2000400881170c121e0c3a1897b04aa08244b781d10ae2047e56387e51275045e342811705860cac3f480010022047c4478155095e181c3bd86e504aa0824151896f05cf0ce48d6876b0aba0742151c1d10ae22a4a08fc11705860cac3f480010c0e1e1437e877b0dca00442eb82e7054619ec4bf8729023e2cf47d5895685470ddc08b82c306561fa400086070f0a1bf43bd872b0dca004412a820906a6509c08fc1171f6a42ac156883f206e047c482947b05450d4e5a4857114150b9e3f482e70cf625fc1fc84a90e5212ac2c189e112a90b9e1bb94830c0d0b0e2ef81170afe1aaa151d1ad138a24f40aa83688413243c552411780021814104897b090206cc7fa8117024218748528c22841318143d1857b002202dc00085df1fea0a8c250897f07f218343558a010ef61e043bc83350e521d7c3ad8fcb05a61acc82594b904120f2425e88e70936172c21f42a380023fd405b85672692183430e8a010ef6269c5ef8a391229095677f9188845705dc0fbc8e30c9901162e789631bb5004600893410089004605b80450022113c93a834f0e6a16ca008c04500224d02070c741236e47241b387768023038411580b70af64d940fb80108457181437990c7008a038422892bd1a561d02070c6050f46011607083310456011416280e1008a0cc4164934722a651f495040e1a6ca0004022825501c20a8c30282bd890a3e52151c57b06a63852070c0b7008a09540fb82bd03ee12dc2ef857b24fe1aec8ac80e08023515c151801083ef0d4c0fb4255808a0b1412a42bd86ae18ac28e4255a68e0b9c7fc936104aa011405b80010586087c15e943912f63fd408b42f585f6532424c42e785ce4d8402280b70586087c008945685cf01141a985df0af61aaa15ec6af0ba2515a12ac045016e4a248fe93610ee907e63c78c1282bf180431382551fae278c06b815e808b01144a690c703f1057628c815d05cd07e60fc92bd1a56011430284850e8107e602281f91a56139c42141f98af601142ef84b724fe100ca2f874083ef15ec1e34045a576431c02241d9a7ee42ec17a4045a57a0112070d3dd0a2d01162bd860503ee121c1a48fb504ae011492f851c808b04842808d8f10a2000c6fe8e0d1c2601140ec828d01c20af436a86ad03f107de58b857b13d62c4c2ef851b09f24af412b84f70b9e12c457e81271856101400e8fe103ed2bf635584b106522bf2589cb13162f0cc4a374b1393d6497c08f9361080a02240fb92bd04ad07de1a486050906363c4288e1318e637f40fb8e0c82a312b4232815082ff11940bf4a599f72270a4a6c331045511ce2528566816f02dc0378331045601bc86384728ceb0fd433a447380024d9405b806f066251bc4348ff503a218744a643eb8c3a2ffa05bc3eb016e1a121f5c0b707d612bc5628c9103a10fae23983eb08da29f21f5c47314fe07442b880b707d62c4a239ca5926ca3ed4110806f0c0a3fd40e882c50f5e15c4074847313852c4e000869094b317a400084570c0e1dec3958a59000202dc25784570bd2181c3bd872b0f021d6c0e8936516262c5c5658ffb15792c5e2bd89130b024b7c1bb851b162b17243204b13800202dc25784570bd2181c3bd872b288e2b447fd8ac2906311a44184a5993823fec4e1469194b20742239c30719e902de05b806500dd02de05b8b131fea4d9400084730bca4c543484b138bae02dc7fa80010c1a1dec98a8c4d0ecd1a46626864c81d71a444e140b7896e01bc05b832f078502de05b87db26ca02dc075860518ae0c1c40140eb816e12dc03780010bbe15ec0754b0f9836132c63340eb81d626ac48c89c3014644e46d640b7a6ca01bc0008605060e2c3c92f80b71b592c3e25b806f0c0a0c1c58791c30eea0b9c28c822121a20a5467a89c11356272c48c89c301460e746d44b0fa06e0134173835c93d3187c4f44473957a11cc5704b0d8c5a0a22505d2df167916e62dc87669347486418f48e7a4de1de47e5856712fe0fe45ec84968db72da45aa86db11cd228e45189a30db70e7483642cba12a1de42f1861b0596298432642cb8db6096418982ca93f71374505430993f644c41844b0388be4cb2505c9b50af2282a4acc8031fbe361246dc95911b5045e08b93488197031c04c80bd0192032c9428fe116052c2e04c8b03800a0254581411798b6045a581c0090026529a57ed4b7110605bc06a83d095e341548778284899b0fd42664aaf88e245442664a9b8732336c1138cfa84cf))) (q (q (ReplayFast.packedGroup 6 0x54e06780b707f505461c1841e819f05440678153262a17d45634151886208f41698153019e003c01c80b70ada15bc5308bc316d6260c0a8832b0bc642548b2877b055a1a5c952828902aa247a11ec0cf02a608f45499315158e187c8eb423d82a6033c21880390ade0f140a8cbd30bfe2f0c2a2845d02a1054e0a98443019e10c411e8ad082a7110c0678431007224ec552800f212a1e0c34485e303a201f48fc811106ee47242288ab5118607040a980771385110e0678431001e110c49d8ac503a22b1c30e856f1061110e218844308e628043944473819e2b140e8861d0ade2022221c431001e12bc2b3843f8ade07421e2c431001e033c01c893b154a2a4c46181c10e7d0d560519262819f0d5421880cf08864c5411ec5ff04790956007825486ab12bc21880cf0aea003c14c81d10c3a19342f286e1087d033e21883c505a6110c25784ad0aea003c4a490950ef61d2c23980cf0a120d54276860109f511ce1bf8938888710c400780b70aea159c14c837f0d610f16218800f1e460f142218a012629110e2ba800f067d0f160e8857508860f1423984ad12921e3c03e423d8bc21034039823c88e7187c19f43c58aea12bc2b383c50531110e49a94b3154110c601c806e8533175c14c85b10b5e3a7a1fdc90f15910f1e30f896486ab2b2c256894286a310d446f8e3f08650c162a6843083d707ac1a842d589661aea0cfc4b3033d0b2e2bf8504836b0a7c0da407d896601f20f2c5970a4d05ae1a4879282c30c145e4410f8bda162a081c4b3020646da068c7ab05f9032e00d80ca8073431c1658001007203442db833102c212d4a1b852681a3000401c860501a20b1415e40d18596043c000803901a229b43e38597066218140b08442821f0b2c000803901a229b43e38605057a19042e0833102c212d455740d18596000462c8039a18e0b2c05b803901a205ac3cb8a6103ca043c147866d18b6272a087ca610f2e4c54791810f18b628da0f2c79703c905ae1658a0101a30b2c05b803902d6034498a835513f626f432489ba821f07cc1a940d194c2074430e80d1138e291c48c40d18c0a07443cc85e7021e08445198a2f01a228c20b5c2cb0dc200e41aa86050596272c27789bb0bd205ac4de89ab016e27ec3e382d5078e07442c08607048a460a1aac5e707f50b5632284c9099611c416a835487f700e41fd81d0878f1f1c302868518560f1c7eb8b0f00110f1e32283c70992132c315844388e20d521fdc5d70c1208443bd8a2f1f5624ba0b5c3fb059500e605b803916ca298412a410f8bc23a14194816b096638545578307021d00e61658a0105961b8405b82cb07f600e405b82cb07f62a6454282cf03a22ba4279895f03aa2b542eb845717550f1e1e38b0f05a910ee228843a807312dc206878f007207e21e2c38315b90b2e86382ca86a706f44cd864c85970f141658353001e2344221874f0f022b0c23c860c8887274455f800f07f34c040e843c586a60b2c239800f212a1dec3a583f9078a270a1fcc00f212a1dec3a583f9088627021fcc473001e0fe2239ca2f001e42543bd874b145a110e9ea81d0887f2b2c1c18ad687f342543bd874b078b39040e84353816e2bbc16580b7146a0d4c21f83f9001e0f1441c84bb081a0584a618526887f003c24043c5959211cc56f4353946a003c2f1861b07f24c4c32642cb80020b2c05b85d706a627ec21f4353816e0b2c1a983c5147a3dac1fe43c5816e0b2c1a985e307fa28bc05b82cb06a613742f1861b078a28ca1a9caef1592178c30d83530af20f1456f435394d61294530856685970b2c05b89d10c0a2c041a942cb859618142218abf060e3c7a221c2cb016e2bba1adc01f110d0b2e221860516020d6c2f180b707fa12dc2f082ca86b7181458080b7146a13741ad4443816e110c1988605060e0d5a240cac90af2159c56484a915a9110e2218a3509ba12bc2b34443a12a1dec30d8443095e4072221c25907f2159a21fc9d10c3642543bd8a59138d0ff610881d087f315e4564435393f642543bd861b06a626ac4e187b312310d6e2b3892f095a28ba165c2cb27820d4e9898566858716941ac42bd86620d52151d01506e5083619892b88413206c2068b04822f12a4236837d041102de9b28011816e4d043028011061602dc00082bc816f02dc08b844f0bfe0044302834f28ee083405e94570d060a8a106c5b311f505fe6e984c511f505761698442822f045c08fc6050de5045e08b8605023e121420684b3236e03848e488df05ce047208fc11f140202da0a8c7830e862f0c5b5835b1305047e08f93eb023e05fc000811f121e05442b3411f822e0004302811f02ba08341bb8480841b1fa43038bc70f021c441068bcf1f762e2a106c3eb17e62ec47df8bea82bb047c08b857b002202dc000860502ba10fc568896f06ee50e43f486070f021c447bf8979114624b20aec1170af6004405b8605078e057408b838b096e206c1a98bdb28ad047e00087e90c0e1e1437e87830e861e043ad8011041a0b0c1fc890f023d0b0e10681170c0a1204161811707160ff2106c1170af6004405b8605041a10fe1e3815d8616057208fc487023e10fa243cb6b13062f0c4668b4487fb045c1c4857b016e1c1c1958971049e00dc173c4b306a5083608b83770586004400087e90bbe12dc99482e70ace) (ReplayFast.packedGroup 6 0x3cc06d88330cd7020466a40a79d9e011c0b887df09a603cc3f280a70cd6069635381a5039d11062208f3d0fbe011c0b884d301e61f9405388390cd51f961ea87e490731a9c2608ece9067214c06e91369063443c92e47df90621f7c3408f4090631f7c23f4811887a11047a190bd1cc51f967f18f3e8fbf036c3ef8f4910851f7e06d83ef080d03ce0798ece8f8f168c79647b387423cf2079c0f30cdf335406d808681e701c407981451c0a19bc3e387b30fbe1edc09047df81fa04cc6e2884c8f6701c43d947c780e23a2c33742a781fa2fb479d803b00e249747f18fdb1e7e050c0b882a681e73b3c3e38cd481b703cc07680f11e5a365466a87df01b6204447040db81e2335406d883107421f92418ccd51e7a20261da8f448fcb3cec1dd8f4486970ef47a240db81e23b3c0768d9501e606941a587e51e7e036c7a191131e760f543ff89f68fcb3b3c0d28fe30695036e76780db01e63cb40788cd50cb6018403187bb85223ce21a5cf3d0cc21a9c3ef80f119aa018476780ed1b2a03cc79680db0f760f8c3568f3f092a3ce4758834b227d1eee32d808d0f751f7e0788cd51d9e03043d947c78cde051485e8e048f6719bc0a287b28f77234c79c47b3a0d638120d2c1a3034a3ac47458e628f432cec9b5479b913632da3ccc5ff15d63eb23c9c415282200da3c8c30b130d0afe2fc8482814b02944744213865e0afa0f2c21303c9099e19c82668eeb238c84e477392721eec55b4141828220f23b5c4bf24ce21b2153c36107aa0a9c33280a68e830b7c0958d871d2a426c4ce8ef71c620514696473588b2114c46347338e464e922cac4bd24e9000e488800313f914fe00f913a8a27273c2898a3a89fb40ec155c4f50bf24cd468b80d705563fb48b944c985fe03ba243d4970a5d11e60f7803882bb15ec19581fb0bf627340ae443b8c02177c08282d3229110a60008566884f0004859440f8bb22aea179c1fd13ad0a66304909505310b865d98b5f06722ce214cc5e517590a369f48aa281a317242e880d127b909766828f3904623dea11ec69725e108b62ef80311fca4d44301421985c2229a0c8c191043234b41178cda843308e41168f5283233db467d82311e6105fe68d817f047208c4797417f99ee08bc66b416b93ea279c19c8a2482bf019c04983e30e11046e75c81cb0233293c55540a5932e05ac0e18b74807f00043948601007d01f602e8057121100fe362850114c200fc05281190a02074430e811b094a3ae4206807d049605fc566411b853210ec9a44119a02628ba052c501040200e4302830b1e3d00fe39481710c0a00fc199832d0662062c0c8830b0a0208042f08dad1dce037c0af80a4807f046408d87290bc2140430282190852132411e830b007e13f4975872904ba1dcc243425d97fa074201fc6050a021ca410c8429047a0c2c2f0811b0232132421784bb0b2a13f48a88c0904060bcc78f8f5f1ece3e54687825d051a08cc01f846125b10bce08d8082847b04642f0847884331ca42808605047a086401c86c50401086625d8433081e046c1858dc5043250dc529423da28a140421387290e66181411e830b023604642f0868709fa013428082031e3e14fc179934f056a246c4c6423d847a00e2399c6050e6513263ef84c88e67109c2f0934f0b3e4bca23cc039244211e2394c2bd00dd16ee2dd89c08e23003c1a946db8002178c3264399874a1b420a3c711075a0eec65841418db605040a382271536110463f4147998e110463e4141873208cc116915a827b510442c8141027a051c63d414190b2050463046db8db6110472b8c0d1905099e15982668e233bb41da8cae86e70dcc960470f8a9624a2377c8ab116a23f446b937911c905be9ca816f0a6a127a35dc8ab0e4e1aec44c46db95363c4236ad4c51cbd1aee50487c1005e208c11c822f027231fa359c5b10749029678f8dad1ebe3af40528f7a8d5f0b5c80746ad9e7a0fa47a14689834a068c73e8e8b1d751a1600787888d070e740518db488cf2d7c5b98b7716f6119c5be426d856609b21fbd11907ee0e941b78496816322e4481812111ba02c457c88a08cf7160c57346798c023a349b2855100ba52f2336c5ed07ba1e8497e4649881a1784988932e852b0a541d185148c4f23dc02245f5871a3c82176c5d905d9170650d84a71255162e2c581d08b7707cc51645b99baa16ec47c458f8c3627a2001c0030b1e098c70545b182861e422d7c8ed201604c205fc2d3017e2f222d2c47b20550e061c08ac48b2f4ee40a8458d86fe1c3c2de458b88161154755455d8c364e2a233c4670bd60e7425f8dd88aaf17fc419452d94862fd2282c95b17ed132e0dc853489930b4c343424f849e009a243cfb105ed1206120879a88f31634239c03522c50af63028443058a0af40a944438a0210c61008038883f15dc53c43f9926a12ac54a4293a3aa22b43a4423da90a08020a9c1530526054c53f85e9019e07bc11e86088527155c4e1423d8ef61d2c1fc41bd869201ba0a9c00102a612b42ba80cf03de0d4a0a9c00102a6252449985e90aea08f406781ef037a0a4c1e2d3150c990a4e2f080cf03de423c1498942847b14b449e41538bc615d406781ef0002263a067c153019e02dc11e8b650862003c56f8c4d0cf108f606780b7262602dc0678431001e054c2b38a0115dd)) (q (ReplayFast.packedGroup 6 0x14c79f800b0352006479d803d09a602ac6ca9055014d02ae1ea860a814f0104274805f008e381400c8f3b0092014c79f800b07ca06a425e809301e6335403087090cbe01ec24b925d08263f6a01ed395007902060c6864e807b017c00c8f3b00a63cfc00583e50352024c079803d014e365405580af19aa01840408708815f029c06e40ab81c6137a053c05f00323cec0298f3f00160f940d48093008e381406f817d07aa02bc0ac403d812e0064023803d014e10346ed403d8032036c66a88310079029e00c8f3b00a63cfc07990551b2a0f5447f40419e82006479d80531e7e011c702800b014e3ac404983e50352017c0208cd501ee12f40298c31087a471c79e83f11fb60e9c1b7919f02f5029e07c81730922018e3e1884480bf1eec79685a31e8e0a7c79c4019803240dc66a8f45076a1eca00cc0191d62025c02f81b7014e00f60298f3f00160f940238e0501e6036c030803d01c601ec32d87050dfe018c14580d907ea0fc47a38f3d06c6534c2c283ce80bf002c73184450f6500660238e050896029a005c0531e7e3d0c00583e31e7a00648898f3a80333d0c07e80531e7e002c1f18f3d07ce3d1c0558f41008e38140868cd5007a052c33086a70cba1c0432d86bd01720f8406d841906c20e141ea83cb1b2a112c04a8eb10372006406c805f1e560694796817123c243cc77e410d9e8603f40298f3f00160f8c79e80ab1e82011c70291131e76106407b81bb22323f6c30b803325363d145ca800f026d03de0238e051e8210640298f3f01e6398c07b817881573d0488981311e75002e07e8f4100160d2c66a82a701fa3d04098800b80163d1c79c81a701fa3d047a180531e7e024c0238e0501b602ac66a803d01c6052c0ca866105220a5c3538f2d0032056c0dc8d951d6209c40b98149283e3cea055c00b1e8e3ce407e8f411e86014c79f80471c0a036c09281a301560a4414b8f2d003204340dc8efd1d6203e40b990371e8a3cec283836109220e1c381867e834703f47a180671e7a3d040238e0522263f6c79d929b083221ba092c0e70f8d02ae7a1800b1e8e100479c81a700a63cfc04980471c0a036c84887450db21a840ad8d95012a012c092817102e602ac758825b0372036415286331e5904960d380531e7e024c3a286a101e604920adc1a7008e3814079817d024b04943e3400b9e72069c07e8f4100a63cfc04980471c0a0a7c0058f3b02b6365402180df0346029c0cac0610329068e0058f3b01fa3d047a191131e7a0ec47a24195a086052a0adc00b1e763d0c06d8c3107e6507c41f83330afa3f74203400b9e720a7c0d380fd1e82014c79f8093008e38140798419008233540ad800b02f303741ea8bf882b7014c79f809301fa3d0479c81a7053e010466a80471c0a41546ca80df07aa05663338670808301841dc80e32086010207ecf4301b6527a074c0df01c6137c6ca40dda0aa3652057c0f30f51014e76780531fc602ba029c0dd00a600849b74053a9923cec0298d9501b641940b88ecf008e38147a080e91d6203e407991070cfa0562074c49501bb03747a1405381ba3d0c02984951d61014e76780471c0a05f407c81a302b219f4029815a81bb3d0421e8fe31e7902be79e83ef01b630c406e817919aa52842038f4301fa365402580af056a03a20bcc0dd07de011c70280db01c605e433086a7032a05c40be8d95083a41920cac3ef01e6036c24a84071e86134c5f7417981c6011c702803d1e7a03cc404807a81bb011c7028eb101f205cc0d1805301ba335407180471c0a3ac40d1817307de03cc06d81cf09a6101a06eceb107de011c06d94a1080e3d0c27480dd1b2a012c0ca906482b7011c702817301f203cc7a0815b220e33540bc8f3a82b3011c70280f9034605620d2c0f3054a3cb40928f3882f30d9c02887c482b7011c70280e31d8e05247a18f3b22263cf41d9844a82b31a3c0ac412581ce43a207ec4d31d9e02341f48067008e381407980db0352037c0be905b0516313c0db84451cc503760238e0509a603cc07c81af02f23b3c0ad80538d461a340ac404781fa3cf41f88fed01fa3cf406e8053008e1f7c1b791cd024904c61db8f44808301040a540fd80a620447a040dd80a63d041d088111e79014e02980dd219a3cea06ec0db0fbe421466a80fd1b2a037407984e71e8604c479f83e506c20f540d280810e3106961e68f3e82633f8c02940fd81b6011c8954053808e014c0d68f3a80a71f7c76784e71e8606a406d908519aa038c3568f3d00ce134c07983af008201ec330865f088a1a9c73181d301fa426c09887bf089e3ce4384833d11f9011e61887df008e365406d8053185d029e81b8cd4808f0eac758818b1d9e0aec66a80471e761f7c25c81a51e8210bc05341a581ba05c426980f307423cf41d98853034a19821d5cecf057633540238f3b0fbe134c079815b0d4a197c429867306963d0215dc047054f40dc79d40a7a3860e32023c04701be3b3a023c7df008e398c026817109a603cc66a8ecf09821a94040c65f21823d12023c0471e821f7c0b884d301e6036c07e90bb1e86020466a8ecf0352073c352865f054e214a023c0db0882398c023866b1d621f7c26980f30772214c33086a702b63b3a023c4411cc605c406d8ecf014e3cf41d5804707aa3cfc0408cd5057612547a14047808e) (q (ReplayFast.packedGroup 6 0x744278856f000217947ea81ef013a160c47a8564813b233c2f180db116501ce4648575016201cc0f78115065e23041bf90090f5e1284370809d11960f7c93485bc80e702c446488c106fe02ec462838d00e6080479040bb919215d4460837f0a1e1d243aa80b1114a02ec45d8537019901ce2fb8073019b1b8446540bb8b6e0bfc2d280cc816323242ba88cf007207bc0e884f10bce3f52039c4ef0aea0cbc2548383038a1d243a7875500e622f43208581016222ec18288a48163476424081d080e7187c8c2403ba64e12c42bd811f092e13142bd811f264e12c403985df007600cc010944d11065094994903a807712c42bd811f264e125c2618fed01fa0bec8e384c71a6a01cc2ef840509ce02ec0db803b26521a4c40586a901c2169c1658ff9027a09f436886ba80774c9c258857b023e125c07e84e7080a06dc69a84c7098602ec2d98fed05f6471c0aa8073007630ac0d380f70da20e3ca3c805d027a46ec05840f78af6047c24b84bd0bbe238c07b8111027a068c37740f782ee15ec08f85df02b20ddc28e851503de17243088b89140625dc52e80a301ee0ab41574159833617b40ac41b7810a24820acc159035f048409e40bb8af61e8405d85a682b3125c25e81a30a9e05620d1cd3524fe11c435486ba82b3066c0bb815903460ab42d385810c6e264c3cf85db0b5a1b7c58489f91ffa2e420d3c073096215ec08f9327092e139c17d81a581c2312c21a419b8336297a0acc1591495068e0d18a5f14964b2c51f41a382b2066c965894b187e2c1a0cdc979187e2e2a0accb55187e257207ec57b023e03f425885df24fe4dec0398497101600748b781a3284903f616f84b10af6047c69a80730bbe1aac07e825b265207ec0ac83f7139a100c2029325092e0bec40586a9098e139c8ac801d006646dc3498e531fc20e3c09e86d10abe22aa0acc5df09624ca4039857b1d1a478c17a932505ae0c3a07ec57b023e03f49b2881723c503f62bd811f00e600ec2589325092e0bec25e84e702aa03f42e485fb0a2e065428a8af306ee056408891b7207105660ac81a5034e30fc4d28977033626a20d3cbd11712066c5ea41a594e629dc52e819b8aa619b20acc8a9125503f62bd84b1023e34d49928497098e16cc07e84e700e6066c0ac80e105a60c2c17b4159833615ec03984b1023e34d42ef86ab264a056417d84c70b6603f419a816d26a1066e258857b034901ce2bd84b100e6066c37985fb034b18446b784e702b1066e2ef857b00e61aac19890fb08061bcca2f811f27ea139c403411f881a468a039d0fb098a100c328403b8bbe15ec355803b066201bc500811f007702dc25885df0af61aac01d8515296e01cc0d284f70b9e3a340cd81d10c3a000496084970fd210142738085073208aa0d2c57b0a2a13e42e485d11d1a177c1979329139a01bc8ac82fc8077066c00080b70c0a177c25884d30242069412d90c704fa40dc1858e211dce343c24187a30d1200ea0d2c0b700ba40e40cdc0b7262210340cd853902861e3c08e816d033d066e302819b016e4c44206881b0bbe15ec35582d50712192c26381a506520c640b6806f006e1a1c0ee822c834b192c0d1c4e701c1066e2628ae3108650640fc414585d604ca01dcdad00763b9c59481451da90656a28851682f715cc2144179a99e51920b9c1d10b062bea0afc24504cd056e27b851a82b34c946294157895a15e439b414d9ef63af47738f5f1ece215c6d6414b8a422a720a4caf3073a280a098c1df16c5049622389ba822b2634464410d9d72071c08c40fd842e273207cc4b52652171c19040f781461f540c4869d0d9903ce3d68d6481d3044c54040e783360a8475440e383de1c4206fc1d1000247e206ec60d128a1e0a06dc1d104222292053c8bf014e22f205cc0010c121dec3af81d123f201bc2ff861d1166407492184f10ade158c1e988c2815701bc00081d10c0a22fc18580ab26ca3c7c464898d0ade13c42be86e111a242543bd87850ebe1bf405a8581017222f41c890aa817301bc302830b059902d60258565117a02be12092ec815707440f780ab119215bc27884270dc22342055c605061601bc30088bf0dc223440558581009602d445e40ab9d1a13d430083a10a79029e4638787118a21a430f878b0ece3f2c3bd80a70a5e234494080ab2749029e23580a68157072c3c388c50e461144434861f0f1a189439886cf25be0ddc25a88c3070623243e788b303a22294159815710c1029e46780a71f8e003c45d40a7a692233a040c39d12ed01ee2e785110871019e93592ff0e2a017488640638bf24e1a02fc5c9270d014e000814c80970ce4342404989fa4d92023c001067d010600986570082011c69d82331e51011e11c8235199d01067b88d03046e3c6201ecaf310b600666e48f7a80173b3c01e805f00a63cfc00c8f3b06c2011c702804900160f940d480f300c636540258f3d01d2057c020865f0e2e0f341be807b0cdd012e06d8c310095018e1b083d50f9219941e6404b9fb60084754910f20ca394c979404180be014c79f800b07ca06a4049806701d219c201ec0471c0a006479d804901e600f475880f902e6018c08a403d8082006479d800b0352014c79f80471c0a03cc618803d09a602ac6ca80a701c6039c66a8f2d0096477436082770101029e07980471c0a) (ReplayFast.packedGroup 6 0x19d42d3411797ca2c8a084cc351f82065a07bc42b071902c602490c700a7074455c80b115ca0004563857100a6045c569405383a22b1c2b880b115ca18740298ae101ee2b7c37086f303462b9a07bc0b115ca00040e8805315c200fc08440b180a62b8487e84511572074430e8ac70ae202c498a80f715a6102c9c040f7955202c449f81d1158e15c40298ae100921b842ee861d00e61c8c2599329140a309c0d040b1809202862be871280a7014c4e385531571014e0508ae500de014c0a781d080a70124050805315ca4fc43bd875f15ce2aa40e884f30b061594025824125da2a5a050c0531552028454b80490afa2b9c2f581d10b063c0c3898722814301242be85dd065638543858aa900e61c8c0504053809215f455489c700a601cc55c88af00ee32e487d872280a707442798ac700a617dc56f80b110d22b4c0e283830ea21cc495a86108163147c55480490d8a2ae4259839d016102865698121025a37ca029cae50bae179402988690c121dec56381d10c3a15c43b3405380921b1449f8ae50bae271c483877b158e3eac0e8404983a203dc57080a1152e01244e38a33048a014c57285f90c2615cc17f8aa902b22b7c9b286e103de099c57341599466271c0298ae50bf2184c17f8aa905661d4c2ac8ab8809303dc57089c700a62b945418049157201cc56f8eb9040201dc2ac812b199a267472e40a181ee2b840508adf1d1a0ddc0298ae50af613d40ca883526ca43f422885f9146607442b9861d0bba45bc40b903b0f4e0a0c20488691baa2b4a050ca6d146624fc56380a30a02271c050820115720dfc2ac8d9124be3c8207bc51f03a228cc4e38ab90aa603dc2bd81a7152e09140ac944d074a0e747b081ed04ad05660e884f3146615cc4348ad30bb6056433d84a2834f15ec0d389c681ef271c55c855303a22b7c75c80f7251a06e454b4159938e15ec0ac81a794da2ae42a98ab914662b1c49f80a30a3e0a541ce8c2b1b6d05660298ae51cbe16044e381d109e628cc2b98a97048a15943b08759157217c42a9914281ef28cc122850109e6014c57289c71d72153465b8a8d0e9216042c1875515ce03dc94b8a8280a728cc0e885730c3a000402981b715c217941e24053946606ec0db8ae102b2014c25081a7036e2b842f28a3303a2000453684f30c122a5c3bd82450ebe15942c0890b252e01ba029c1b715c2179402981d0834f069c5198605037606dc57086f302b3056456f41bb8af22b1a0dbc6e1036e271c5198adf15ce178c1fe41b78dc206da0dcca6d262906de30286f3034f28cc0e8857315ce186c0d1d3150db5066e0f28c7882b33ae48474109a62a1a2c06740fda486295a07bd3910be503862bd80db9d1a1c541b282ab25fd033619782c5068902d62628fad016a098426284830177210ca0c8c12816b02d44f984c50962172c24b8143258102d64f980b50b96092c6e98654816b131432240a79dee3bc41d78cb8813b13c45104073815602ec464809d119e01cc05a88c7014e22ec46184a5117e15d42ec81d101ee1874278878b11820bb439986e306fe1bd43628c6d144222cc60088bc817702ec06680ab0dc2232c46785e50076231c46184a507d60742066c0bb119e02ac370888c817702ac37088cb118202ec2a988a4817702ac01d80f70af6397c2c086e11196230c4638e73108612f4460839d2502114425283d8817317dc16980b91cbe1ce417e40b9a5560b4c1cb81090f3102ae05588c511a2230c06d88c90176232c46084a9222e469c2de40ab8156230a058c6b30e463bda055c0ab118e00ec464809d0172233a055c8c111a2129405888c90af64d2c05586f3002a22f408783390682038445f40ab918202c446484a501fa233c05580cc81fb225c30281d1119e2304230809d119200ec46385d7000249bc3bd878304761d0c45988c30b7e019445f40db8076036a07bd3b501b62342070d2e51175036e43488c5118e1cd420580db119203849e1841a81c30e0c46140db8af64bc439592df06ee49ac066c8cb03a2160c3b540b191861294280861b016202ee46488c30aea027446785d921fa114405d88c508f6231c252855c8177232446184a9118222942ac858a817302e446588c9016a23442f688c3118216f42a587490eaa4bf40e840b99192230405c8d1f118902e6461837f016a234430d8575081611542548dd4815700ec46184f50bf2231c252934b28ae3a342bd86e121fa01742a888d108fe2cec3b5842b03fe16041e182750b4d027630280ab0c0a1ca404e88cb03a213c42b7879711a211e421340b5816a232c2c88e5e816b230446185bd0e9e1e042e2929f119d01ce28088a50dc2232c2a680731185029e26980a703a102c638d88ca814f02c49c888c7117a13c42b785d9016a22fc05380b9149a128a05cc8c7149a091445986c50bb218742b78733118d02d645e84c905fe225c97384a70946091445940b1918e07442b7861d0bb202c405f88bf1dea225c39184a7274902c604e80cc8157233c04e80ab119502760e884f10ade233c39480b1117e4a7c3bd875f0172234404e8583016902e60e884f10ade00042f28fd503de037c05c88c3019e0e0c36288c48163233c2f281d109e215bc39480011faa4a7c0f7877b0ebe02c446892970b0215941209289117a295c0cb88b28163233c94f877b0ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x207418b82cf25ca206205fc5dd0eca08343ec85f7065202fc3218e15103212f474c882e81c7179c035c06b08ae4672034c14101c604f44a4814100d2038c0a2815302fa2f3c25285450ef6150c6368b4e82fb00fc0344153828a01a40a080e3007e2f9a0a2c14101c6096c0a2929f0ef6150c5368aa0828b050407184d08283050401c825b0a0208020a0c141001e05142f1861b0aee29220a0c145124a05140a08a8f14f615dc2eb861b0f160c4c0344145828215dc0a2938d02a6117454b41538bae186c2bb87670f3a1bd49c6943b205a136405841458282051400781530162129426d859b11b1054e54b84a509b62bfa0a2c5e30c121de47e585770c3619340a080b1094a2a4c0a1c4d709aa40b20a0c5e30c3615dc0a08153001e0f120a0c25b14d901a607181410f7a02c456e85450ef61cac0348ad0828321a42bb860503664e32071c001016215dc9a0860d0ef61e143a586e50ebe1bf4071814510d212940a0803f18da2a4c56591d5180229fc0399363252e16040a14141828224920a2d3410aee1a42071c57702a64c54071414383a225440f64141857a003c94b8581027a074430e822b0c1a1dec3af934d14ae0904944901d126a207c0cd8868827b04f40f78171019d04f60b88153001e15dc1a984a7016104e60a293ad0b7904a68bf87d8824f26145b681c71789048e982820282233674039410993ea24ac0e38a1a820723746f440ff91d623ba07dd07f15c903ce1278a6c815b13bc2a6841e80e30454943885103e606e202ec121000a39947104033a1fa421c019405b9f5e3d3c1188d28806701c4019857b0c2246ec2e4819525d24d8486381fe806701c4019902b01e6016c62391f504ad016e815803301e6361c897822300e21a0402d810902820b2402e80ad00e503ce9ca813480bb111c75c811508be0172038c071257601c425d83310bba44ca038c0710205039e75c811503860e4a038c4b300e102b60948e5a80e3338c03882d5086501c624981a4806701c401984b70076338c1a840718662177430c8033096e0942019c073006612e4815861900e20cc407d805b0bba099c8e982f917f63f6c07380ff23ea048c1ad81408067016c8158349024202b48e38133026a26740388031003a00cc7fc80d301820354316821d20ca3fb41ac803b218e42a41b486d107261dcc0e640ad80e6421c0d74071a93a13aa02ec12b00e2323a02dc07304c2016c088832f04de017412580ad04de01cc81580f30271044681589bb20560174056826f0222049c03980f38256371c727813d038605f482a80f30161049e9c981330536497c21b4111a05601cc056826f2136017429f8143022243f44e083a513ca049c4ec89ad0d062772093c12b048a53646b2405b80ba050c05684b300b610348e482e7024d09be02e8918815b01cc02e81b9024240ac13789bb123204ac6e38133015a04d2125d02b0266092c14d40ad85360074056426f80e611644e24267a0560cc425c854722ba415409e405d80e60174130c4631381017602e894d21fa01cc81589c31376272c4e2812b13820df46c3839d1f423a447fc813280bb186487e8073069201744e04139a05626ea094c12b0252049496b8ec9210a04e41008dc71bfa04ac0924257827a01ca125c13306b2007479b41cd98c637f46f08dcf0fe20732074c8bb01d224ca122c12b073a118c6c38e91213638b211cc32f201108de00e802107a2220a11ac11300e5042681590fd058a1ebc0849055107908ce2d88fec845b17644e4422b88ca01ca114c61b0aea430c31a84e084331f04039421782563222108c2c10b32169a104c143075107e622d855c83db0744000930083cb45541e841d38fa60cd20e7c4a90ecd07163cd935a83771ee4308415f8ae6057a0dcc9c5022624620dbc37f070101fe03f8072821f00ec4e440e381c6033a033c06726d1017e2f3860725f61e0a02ec9bf1392272c17f854b073a1d044dd40198372017400c889510d226fc03989d11386072c0e8861d0ae24e9200cc05d037215ec4e0805f052a043c7438019101e4e5409a93b31446277c458839d036d006600a93b314461dfc00c410f8af6017c14a88af138206e4087851d0a2a173c27c81470d8a1db46ed4147901e029e0a380a6821f017c2bd810f09f227342e885fb289a0bf4745819e821f0e2c2fd857b289a515c141881b11a9017e2bd944d1d1a13d4070838b032d01762bd85dd00be3a349b285f909ea01740dd944d084a043c07041bb80be4b44070405f80be4b4425f8631037215ec4e08295115e06ec28a93950a6a262c0028147008a203a0ddc631272a14d4325410f8baa3f9416b88d51fd602f4203405f897e18c40dc857b1d0e017c18088af0c261724974842f272a04d429a8d9d0431017e2bd81b908a221a4978872b021e06ec96f837700be14520ddc9db067627ba087c451021d00661808295003106e697280e1139611fc2bd81bb03724b9407082951d0e2704228839d18f20a3c25f93950ed614d42c08f50837727440dcc57b25ca038414a89c10bee283423f8c7913960e7448c89bb00e6070c0dbc12b1c99069e2a5858c82a312a40a8414588ea504a083c1070289068e0808c1880e301c411441a18c0224720cbc5e1041102a619980a880cf0aac81d857f289a019a0acc00f2129053e957812d84de) (ReplayFast.packedGroup 6 0x11428e842f28d6515c27c944d1ce60e2c25d8792808b12ec8e180370bbe01141c59337265d011625d857b0076145427c804500f602f4607941a817315ec70a803700621b8492c85df066a052c99b810303a61eac05c93b283a7515c1c5857b0076506c05e82e717b5040e2ef8102833f02f4a0d414b806e18b42bd85df0a2a14742e781cf00f500de2e485fd0af651341d28517032a14542fb80310bfe01bc579881b1c2a051401b81dd06064b0450f814a828b0b9c0e940318af631e40a283890062172c2e685c90a2e04c457b84b302d3067c960916f061d02ce2bd82028063051411e857b18f20e2c05983890076177c40d86e10966067c433927f25824564187816908e21ddc10d8a0f0062042c2d3941b0a2216640788a55044a2054001c073000626aa11ec57b023d086e1c4819f096613ec433810b14ea0c3a0e7c059265d05162bd81cf0b46051428e851500f613e43b641cf962a4ba20cbc4f5039e15eca268195032d080ea3390370a35073e323803b10d203343be85d7039e15b477f8736839f033401d886901621dec39581cf1d1a13d40ca82490b0244343e841cf95122b7496f837724d5073610080ce836b2b0c1a08a90800f001c0da4017800e005a0dcc0070ce106de0039090835f04a42808025035e2b0c2f180df019e00fc0c741af801e06bc2808025001e0a643bc8fcb0ef61d7c56181d1157a15bc1ee904b097a0f2442141af956e317455a412983de04a43bd80cc830b061453641a59f0a284c7c540a1865602848e1419b8652205c18f418f836e0c9a0c6c4071e9245b20c4c47f0da1061e019861482b311ec019415783f615ec9238dbf0582169a0a2c62d06b100e601c90c70401050612f82631e0d040e7f2939c81ff082c54540bf8616024e09080ff020502462ed911c811f186c136408d959e251c0518a3a81171bcc4a4400783a2022c0038001012646d2045c007011a0d24037808b011e024405f889102b21dec37291ad10c61a5c440803b10fa45fc77a87ea8117001c000808b01271d843be93f08117001c046834900de02fc0a0883b0c0218742eb808f01260244045888510e605642b8877b0ad21b9427691ad10ba0b4c27d81cf10f1022e003808d069201bc27a93650436022c00380010126024482f93271ec5022e2bd84f5032a3a349b285df000e02341a4806f0c020004045809301220b4c1b585311262077c7b1414181260244279912d028a15a205fc6e1107602fc3bd875f000e02341a4806f03a211dc04980910281033600793f0811b023400380cd02b2061c42540cd811a001c0ab803b031206342f485e3019906360468007000218220c4c00713821fcc3fd85e92355055e0038821057a023455d884f0bd2055c2ad87fc830f001c007808d0f2e08ac93d883a82af182400340cd811a001c42a86e1120e20ea046c8210ef603340ab8065106e1b240468091101a15dc680826a82af20dc41787211056024c0468575236104a63a581ec819b04a40ab8007016e00ec2bd818704e603320c3c5df0af649fc0c481870a6506262458028830f15ec00380010bbe49fc049808d091e36e20abc0070af6055c0c38131016d061e0038001012602447b14157863624c2094c81d0bbe04a20a0c4f30ad504a600387650c3e1df42eb820d0fb2431c4068157105502fe003800127e1001e05f8821000e20343f78141011e023404882b3025206241348623030e1a7437d90ac825305040e380b1025207cc01d883682530acc0a0808d0122099409481898d961be48564129838201ca050ce93091a49d2003c0070fb202840948183816a02c2094c129109502860508129108e212c8bf869f0e8e3eb425e934b28e504f62ec896a8253074409e80bf0252023c048881d235a2082094c6e90dd61d8c34e91b5000e02fc4108129106e05f601d80b08283001c3ec413d81420cac423800702821fac43a84ad201212c4259887d027a21ea0a0c32b0282211c80484b101610506003817d0656186c4238093012206240a087e1097e402482381831076114c978872b210214ec1bb8e8d0fcd0506049809122fe1a6c34f876302810626003817d0ada15c470a87e110e204f68bf84530479028605f8820800f211c05f813d014229b441080070142023c048881d109646b419c86e50dea0d34a1d81890566204c0e587b483131fec81187b0828315a42d48624800f06240a080a1031a001c420418d8bee283a0c4c141092a3eb20a0c0a10bee023c04980910282283c7594141814205042ee818d031e1d9431741418bee024c0468091141e366a09ec4b9238202fc09e8821104e2034046803b106e43f441d84ef0a96083c3f7413d88a211ec09e832d105e2074205861f007620dc4ea882a827b1d949fd40bf817e211c019847b105e177409e876505f21f6209ec13d0d321cb491c8072827b12ac047808d027902fe05f8847028201ca0c1c4b509661f8a0a0c5dd0282105c4348765041a02c43ec808f011a070c08981830d321cb4733414182820ca441787651c29054e0dc807282830504058881d10964b940a9417d894e12943f04153811e02343ec881900e64c543b781c30dd61a740c341458ae221da0a0c3310bba1d9495c40bf816202fc423413d846a062205fc5dd0eca08343ec84a7011e023404880730386061c34a86e3017e)) (q (ReplayFast.packedGroup 6 0xae259840d207605a200cc01900aa015c0159327108500ae01580fb006500ae015801928aa00ec52840538066502a015c053003219e4015405381c200ae00c80550af6169c1fa803b00b900662bf90fb0032014c2ef805102ae434c2e484f50b9e431c015807922b203449c3401980a617242e885cf0bbe18b400c8373092d014e2bf851700a609d498f90c700b6017c0ca803b0bbe17ec96885d5289a067c46a405f8b4e0fd401d80e127660176897859c80b700ec2e581ba80a700ec02d92d10afe4c7c028805300b6065401d85df023e46f47fc838f27fe17dc0b7405b8afe3852029c57f2935013e02890c70076175c03780cd0ef61df4027805311b63c8c39b40538c3e2852027c03b218e01bc02980010c0a188402785ff04560202027c0070076431c029822b0c4600040e8857100be2b42003c007007a010e0159274800f0144863803b02b600f40158051218e15fc1858601032e49f49b28e8d0a3e00ec2a886f3009e010c7bd8d0f00c23e5c170816b00ea001c7cc83ff1f1650641d9884328c5010e0d08092807b00ac02881fb218e00ec2bf806f060600f47d882210f423a3493e885b28323de47ae8f7d1eee1584282403da18e0144181806f0bbe017442d90fb007a13d486383031ef600ec0a28043010a341412e83bd0b82286c4fa8109048d010e1818f7b00160b1c02d8f64807b00f4301837100850176863802b24fa058402e407992da469424f405da18e0144181806f005607ec9b288250442172427b86430087002c579885b007a3dec76d804280b708bc4e740438a463df2015c0570c8e01440ab80190afe133c0158825050e0a042e4802f90ce1a4a015c0192386139401580192386016c86385df091217542ff85f702c100ae2bf805102ae006414285c912e50066028803b0afe18b419981570032209428e85cf0b9200ac41f897304fd00ae1f9941906bd006601d857f04ea169c1f9801909ea505c993857f003213d40fd89cd00b6172486385cf066618b4028849d22b20bf405f8160803315fc13a83f30b4e18b402d803b0bbe4c7ca0c80190baa18f41af4019803207f40fd8414803300ec2bf82750b4e431c199827b00a2055c316805b03f6096c04b802b019200143eb85910c7a206c69a821f029a30642e7931f206e0174037922f060602e40d580790f820064411802f0e4e0abc0bf881f008619dc19b87dc80bb031c015928a80b7016c2e8862d263e5064199805100ba174c16b888280bb07ec2e982dd0216127202dc07f00ba1b842bf85cd03f61744108821f00a207ac0ca8517218e00ec2ef805b15e2022446a81d9289a4b44185408980760c0416e80bf00e6040424280f480bb174403f857f00a207ac98f851703f6177c12d8097005602f400282dd103643ec0d1805d1cca022402d82e91b96377c7048e0f1c4e1f0414e408182e6074203fc03b0fae15fc2e88195263e431c01d85df0f2a022402d807f06020c2c46a944d25a101fe2e686130076121403f405b8ba21734595405780761fe2028d0c70afe014428b931f00ae016c2a885cd0bf21804181806f121a273c81b87fe80b7014402b857f0a2e028419590c700760a5402d806f0102513407f812d063e17349c340ff860611f40d9949315e50206195857f032a145c09689d280b70b4c2bf80510a2e02840a74057865607ec02b822105a6268a02bc57f032a4c7c195805729960c7c4e983650b41015e2bf8195263e07ec383843a80a302842e884f501fe05f486385c909ee177c2e792af049a085402b805102ba4e1a02bc2f3016d014686383a5065600ec2bf8af313ae07f428e931906ee01441c5805708ce11f40d98289055a19a4495808100b503fe2e892a506564d542e480a10076058c31392cd0de5028605085df265217442e492a5091a190a050c0a10afe08440fd821d263e03fc2c8870c81ff15fc050821103f6087486393b301fd006601d8019016105ce98a93490ae22a9406e893a82c330d407fc30300de03fa0adcaf315f617ac058894715622a7c0b988928297133c93a414596be2e7c4bb8bb3038e1e9207fc00b15e603fc4e7411783a228dc2b98605022e074430e8046822f00ec0248869094e250c01886f282071b1401840fb807611fa05fd25900aa431c18040b988a24a041818a5b0172002a02ac03100764ed402a40b995e6045c1058a6280ab00c407d803b036611f402a80011581015607d89c100aa02e405f8031020503ee3708045006215ec01d8295276a06cc23e83071f2a3e2400080fb0291040e9bf8a7081f700042a98af280f72c4432040558dc215ec28e903b0a2a172431f923122de2f6c02a85df0b9e073c43380b9017e00c401d807b041a062452889c10e4e24e203dc57b0a2a172402293b300f502e62bd90370a2a17242ef851d0a2a173c1cd4045806200ec9688044810b02140448518808b177c05f804502c20c2c2ab4045807600c40d9804500762b9453280311432439c43480b8808b00ec01888690456179c02240bf8af62cec37089cc8173165483f407b806200ec23e81b300f60004a1a407b807615ec01885df0c8612f453281b321ce21a405f8c51143203ea022cf230d8d00de1c4815a806300dc018857b0076513496084b3081a385424e8485081a12cc8e488df086a05140c5811c806f00dc30880b90af6) (ReplayFast.packedGroup 6 0x423c99181c50e7e1b4c3c481f503e206fc0e483ed0b06161c00a80a903720dec1688016801f13740bb800f154a2a4c5688339002a15540b789c2801f012c2f1800f00d62a9a007c61b001e1bdc37e877d012203340b58a808097038c56e400f8e52003c0258567095228c2025c177001e03342b3877b0ef212a43a58fcb152a20b481690ab00961cfc1f682b7056206a40db80150e7616f49ea858882ef0b6c0b9c501039905be84a87850dfa4d6c517416b85be06f20b1c00b002a156c2a98af3071615ec0b1830682d30e2445b416389ea068488692ce82c30eb41da8cd9045e33e20aec37d0029056e22a801481ff15f407f415780320e320a8c0190401053e3148b0c829b040c379406380c60a8a0a2c063033104b603185c28083018c020411f80c61ada08bc0630d5d044e03185ae8217018c10a410980c62a1a080c0630d5503fe03192b881f7018c4f140f980c61c2a07ac0630569039603182b881c3018ca5840db80c651b2068c06325e503260319138818f018c93f40c380c6079a05cc0632265022e0318fe4810b00540d2806d87e208ca02dd0411676532c10e81ff0186084a008c06f00f2004403680790c0a00f40008011005e1bcc00a803b010a175c59386070ef61e043ad80b103a2045c05c808b04761bc402d408b8de6022c2268932817326ac11d8918802301e405c8031007600449b28e8d246245bc5c981dd0e1a164c53a84070f2a210a008c0790af602e40188605002201bc09886f3033600aa05fc2c928b102e603c8605007901e63948065950a01e400a82bd00ca10c4031832f0afa1aaa032c03915de27242ad861b016210c40328ad515920df41fd82a8815f01cc3bf809a815b0dfc00a40a98f0a1bf43bd86e5287642ac1ca94008147018c994408f800e00c2044c3830a1a054203fc1f3047d01e616f806e80db3a349b290c726fd018e843807f00f2177c2f0838d002a01b4031407f8bba178424140798bba178403c8483182101e62ee85e10f4501b61de83b91875018e61c83bb1881012619c90c2804b07cc0474015802a2adc03c8073189a102c22c80191576275455a401580da2af403c8d1f016200945518073039602e42438a9100c6012400a8939004a2e040588079269601cc4e08aa30bba12fc58183c10e7a0ab41598fcb145a21b44789192804b02a4012406380fe27fc03c402580f201fc024802501b62aea012c07300c601e40128049158602c453e80890ca62a442598e328113018c058807900921774106850100e624e43b9812103860e340c78dec80c701e4031807f957a01b603690c7011101b60e8807900322aec03689c10a9a1d5c05180b9089a29f2036c07900322aec2ec806d189a01fa051c0b90bd60224036807900322aec20784ef015a07442b784a3015e028a056c94f0171028e1468324811301e400c806d189a2aec4e080ad145901b60368089004a1284024807922120ccc3b4402580f20064012408980da2b0c02a802480db01b4250804900f228b4903806d138201e4551801901122aec146894f0a9a17ac049c62324060a4c964879f044e1d6429540898942012403c85dd2652442419681da80db1284024807900322aec27789c10a9a01b4719910915460cb436b820f030224e2036c07900322aec4e08cb70e921d7403c801915762a4452081d0809301e400c86b103a201b455e858309e60124551857d145a2ad455d8c4d138216ec05680930fda0f5c107406d80f243f42ee8019157615f40368185011201246268aa3156a28b449c813d01461b3c93189c080db18ac03c8629201201245518a2d03a227040368abb03e60094548815f158501b6314862b267201e2024c1d1015218a42b6807900920c3400c8239004a2aec2dd89c109e22b0c5168a7d036a17bc03682cf0dce1ba43a686df0d96142c3fa82e2812718ac31480790a9a024a024c079006618a42ee801904722aec10085bb1522061405f80490d6102fe55d807908f60e343b98121031e37ea024c0790c5208e42b680790066022403980790032103c0198451009224e40e19248817301e400c86b081534b9403c4093a6722aea044c07902ee11ec5c040799582022455d80790e51022601d87f7158202242eb8c4d01261dd40664093958200046268a7d0bd207da044cac101122aec2eb8c4d007a03343bd80e50ecd02265608729019a1dec28085d7189a2e0c3fb876680f306bc03940439e2e1f6c666402f83a202d4017805f019a1dec43481d6805f00bc021805d80be013c022404380be03343bd802f016a21a42eb8079005e02d402e8089016211a402140898072000405a805d15a62a9c11580dc80f3267c30e92f50ecd010e01c80010162250406e8aaa805f017c017804300f102162368864810307543b3402f829600ba03fc43f0ecd00be03c833307b60d3c02e802f01520314435402f80f20ccc1ed80f9069e017482f802f0afa0ccc9f2886a80f3175c05a8869019a1dec536804510fe01d6445806903a9018606781ef019a1dec3a581ed07f5017605a805d0bfe017e01c806e80bb01742fb85ff15b6017c030803d15d901862fb89cf0bfa2bcc277854d09c62b3a02fc5f7139e17f45798acf00aa2bb4277854d09c501762fb81b28073431c01c405b8002074408b8913144d00e602a803880af01cc49d81131589))) (q (q (ReplayFast.packedGroup 6 0x260538014800f004c003801b0022168c0044011807a006402290fb00210026009803d000e17fc37081170966103443380090d8a220c11b81451c550026009803d0bfe001c1bc881b005a030400d8581081a042437080b501da03c400a8d870082049c1a38009022601cc1da839f027e015200dc013252e00f2003c0070af6004c01e801b00c500b62ff8867069e01d200dc57b0afa004c01e834f0dc200b400d80bd040a02dc97283430195001e009803d0072006402290fb000d00e6009803d0bfe00e403d8973012a0264910827e807301ec00982010072025c04f8b0a812f168c0bc407b802600f4031c5ff0dc202d493a84cf00f603c400a8d87071a062201cc013007a17fc1a786e10216273493a8013007a17fc01684130dc202d4267807b03d203c423f803880ab36240a08ed880271b8400980550bfe0d3c16992751772124c085405580261b8402a93cd0445015600986e11f82173402a862b063d015600986e11d0d004e00980b52729004e05a912f0dc202d4031801500aa004c2be80a10146025ca0d85a701da03c42c0871d029e09040f780cd021e0744000854b151903360f780150dc202d42fb86111f5a446407280f7019a123406c40e5816a03e2066c0cd014e1bb40a58a8c81b300540b880d9071a05d409690ca81b310b42158174812f16ac6334055a57a13342384013812e02d45368c2b00aa4aa40c680c500260742066c9831332267c4d089670272227a009c0b514da1b8430e80cd1286006405a8a6d002a05440098927051e0e4c2a5928c819b006453085f70c2202d453686e10402004c116828f019a03643e6816d27660b4c3cc40d9802a08240d68146819b04349d28eb880ab02d453680150dc2043c0e88055019a00042a581032519025e03180f1099a0362031c097013e018a04bc0a106560f6a031c099012e339c846801b005a2c2c1028019016d00f601e85f7030e1b8401e85f702461034031816110ce206c00c84b3093a039429393b282c30c7401e40638bee018c0f24123816a11fa045c08b0245052e38781610321049e4d889b3136e069c4da403d8122049c01e8054824f1b84087800123ee15d40a58103218e049c018806f00f2020430f86dc829700042ba86e1021e13bc05a80b1006201e4252854d078d049e05a88690d8a0332047c00121ce21a4047880515a62a9c121802a811f049c861808e822f104408b41498afa13fa0a1c1f9002904c6040805f016201e404885ed094a12fca16400180022bb2097c00115b1001e0008006811b000404641278002049a094c0010291043e0008af28207000428940ff800214b207ec001287903ae00081b081c7000450e40df8002281a06ec0012841033e0009370819b000498c40b780022122054c001177902460008ace811f00045b6408180022ac203cc001153d01be0008a8a80d7000456d406980022892032c00114d101860008be080bf000457d404f800228ea023c001128d00c600089ce805f000450b402b80022642013c54b00290046000808e801f532c013822080030004027800f129a0044000804f001e00ac94480b72622431c85b402b809e431c00780b70056000602790c703a2018430e805f006221a4000802f212a159c3bd86e506120c44508402f806200bc5338869008d0186027800f0af602dc098819a80bf013c86380cd0ef600c4434802f0bae3bfc38f404f801e017c030804f1fe90186007860500be01840a6897480c300c420b860500021e4202fc06f0c0a00bc018800f00be0184066877b0bae3bfc3b34061829a21a202fc06f00624c5412a403987320052018c03b001f003c01881cc801f00bc01c800f15dd00e60e8800f00ca017c01c8031005e003c17280cf00c2311c23992c1081a202a030c00f04b20184023405f807201762be832b020100e600780310072265400090950ef6175c7d58bc0807300e400090950f061d0c5818072807300c497a80310002003c5b28566806300e407a8079019a1e1437e805d005e00c4007843100d2017c5774069801e2a6202fc00f00be3e0c51a405f801e2aaa02ec0390972028c77a805c807300fc01c805d886201ba01cca6d086203343bd80b10ef23f2c017800f05ca175c5308767094a2f2c281814316cd00be0c18039005e040c02e4039805e01a4115805f0072000400786c500d62aaa03ac14b01b101ae00785ff01ba2502034c06900d6134c536805f019a1dec00785d714c24f1c040406b80be17fc0178649019d00c60358075006201a6022805e80632744035806900a200c203ac03100a201aa034c03100d2134c536807500d2134c1478917124615e42144075800242543bd80690c36175c07589aa8063181403a806b029a246403484a700d600c44e8804f135605ec0e8403180d601d4027803080eb00bc4e8806909a604bc8cc877d0b1e21a42eb8737121e270a035c00f139101a6058800f021d012e3618072801f1ca4094800f019e00fe19980fe802f15d4562400f888605cc0078017007e187c02582ed0305012e01f87290bfe005c3af8a2f01fa074201fc017016a05dc280806900ea2a5c1768a44802f1dec0668728801f1374007803f00e601ac00b8a2b154a012c556406b95a228f457a804b815a4c8a00bc0170bc600541bf80de802f05dc517882915262b2c19c929f0a92) (ReplayFast.packedGroup 6 0x11cc52880ed029220545b18002802b000497280330082108c01b8009007200040ac801b0c521f2c06283f528361504a4282ad02a2004407380150085010600082c3221100f684d9393087100ee079807d0112331a01cc00102b229441ac40378186221a017d2570001005679280151e4100b622f845915a500a60298000804b43f4000401b80320006025802f0102000401d800700be006c01284b3081a31540168045016202540a1401b804a018c000c0cb0052006c02580f1013202c400080e30bb200e200dc04b01c6001c0758025081a00a40008037269e0ddc05380290036024201bc0e3000e03ac000802d012202b405340318aea00f2014c041000e00c402f8029006e013a018c079009603c401680e3000202dc027809d006101060178080806f01040e8402f806e02e4012840d006e00bc86380470c0203ec018803b02060804039802500a2013602690371825014603b80fd1979011e01b8025218e01c4183803b01de0804081878f1bf100e60168142806f00dc00080c1006e431c1008103090a14947934037805e15ec01290c726ca19e401c8e8d09ea065402d916f03fe154438680510b96164c53a8036807b02b44b440378966220a017d0c7005e009401e803722de0164031811c806f00bc01280390af600dc1d2803d000e031c01d810f21a201d42928091009e00b42bc80b1011a305c9c5805e807b00f49188054807b00bc00380250af600f401d838b03c2515c27c80bf1fc2506c129804680ab00bc012803d22de2e4c0f180b300a2011e01780070af600e401d80bf008e506a028c32901a1011e012857b289a12cc20680cf01924564088403d98260092017d0c701c607441008103021e001c2f8800100e600bc01081650106333403b80690252160c4d7402fa18e0804081800700e607440878165074a3c9409480ff00ee160c6668f29281a021a015c0d3203d009601280b1000e017c43490e7008a06cc2ae402583a201ac003803b019a0094038840b000201540484025800e0204012802b01e2001c014804f00be439c02288690c361d9c37a803d00f100ae058886921ce011402381c701ed00960358081004a439c003804500be00ac03c8339005e024201ecf83006100be05080070052017c01d84a900de12f404b402b800e00a402780a100760004078802d008e1dc4365809f01210096040806b000e009407880eb21ce011403c805f007a0ce4027809109524ac40184025a1ce011402580250162001c02f8047009e186c76181c700a10096012803b00020e0c0484025809600b48738065005602a4569802f000e018401d800121ce0092054c045000e018430d87670dea071c856802e813b07cc003809c804b02a40328aa7004a00aa072c4b1098e1262067c49d26de126204ec1d1019e027206ecf73002a3dd2063c0eb0966031a068c2d903be0c7a053c1031fd101be014804f00be12a402280a10e6e1cb43b8874f0f161b8c01d806f0002029c25c80f100f2074406e8725062a0f240724097808a013c32c85b501a20742037c03b0002025c0408071020601ba04bc097067203c403c40f780be02c40d9924881e73b14662813f1cb103c602582da817312c419480b9257903960aa849a81b305746ea4071a18e037c06c815300764a1c047807104024a1c1c6818f1e41037e25c80de81b312dc06c80df866202e495d40d982b200ec8fb80a6800b001400885f91ade001c30893370856506424e84cb0966125a068c00109e215bc8fb8a21242604ba066c0290205001600280cb800203060478030800b00c401d8011225e4d9481b80c1000a05a42a085a301950016008800503ba041468b40cb89ea4b3c44440c1802200ec9ca857b26ca0e2c81b8007218e07fc8b781dd02c608bc11881a102d21c3429a81370b463cd467f4095808e02340e38c14802300440878095006100460608011004e272a060c095011e006457440bd89060afc30940b7812200ec0568000814f00ec000804b011a0244050802d008a02b493240a18c3602d402f40978096024404b804f005a011c003803b00be000430d813d0d9e027e1aa8030812f025c30d8099800e017a04bc04b009e011c05881c7008a3b0c028c6f500a100561d7801480ef01dc00a40958aa60052047c559002902261d6801480fb0eec00a407b88de005203ac39d002901be2ba8088803f007c03e40638032053202ac4a90b2d012e0038029805200f6863808100be01e42be805523ee186c022803d0ece1bd403181010096037a031c05523ee017c30d90c7008a1d9c3ce8081067218ec058403d84b600b407a803d10d10156014803b00aa439c02290c70261015601d90c7016201e402f8081029a011c0e3848680a342b4018404583a215c4048404184b600c4081815e807b1b140274039800e1bca014d0c70072001c0168051000207440148241040e47dc023808100be15f41958101012202c40e382288053001c86391f70c3a00042b7802d0f1a1a743b3879d008e020402f857d06560c8c18f815505a601bc19d8e7b097a00a44218101011e02c40f7916710bd00e60b3832b0afa034407981d100a20004278856f000e017c1e4893100520dd41b684bd092a411c9528323254e043c2e694ab00de37fc2f789b8805b0244256804680371294058401380322aaa008c0191391)) (q (ReplayFast.packedGroup 5 0x1b1402d400b8006421c47988028003421c017803300020444217842d0041000600d802f0006048400780011bd2019402f854d1c41000600782ef01d202c4105800b0002088c0ce800d097e00aa007c12102a601646f44003a10e00cc01e8003024202d46ce80aa801b0674074833b009208d40254003a10e00cc01e8003001a036c05e800f186d01a606e8d04801b000c019803d016a139c034806b001a01dc6ce8d0d190a474c2228fdb1a1101ae6828f7300fa3dea034c03309ce02d41d080691b3a003473b8f79088a3dd2034c6730065000e0198073016a2744273809b1a1a000c31a80db0b3e1ad2015c02b1ef1019e03381148007000c05740678006046a032c0030149018e001877e80031b5400040618006293a02fc0030dd901768e0800080b74e24000400d8006003202cc003101d0156001811880a735bc000405180062622027c5fb0001012e0018aa68093000c49b404780062ab2022c003137d01060018aaa807b11ec00040138006000404780128077000c4b089be807327544e14005800a24f201bd1cb000100d606a80c501ae0fcc01a40338c320002016c07700e500660018ab2802f000c1804005938a00040028ad300322b5400085c515ba000c55384af00e6070430d80331462017400b8a94800b000c55384af038e001400084d300e6001c00c802d15ba2b5456282ed25e10016090861b000a3082019d01d271d005e001861b0bb22a9c00b8048804f009c33140038002000c0ab800100760bfc0018039024200cc23f807100e600dc01e89bb0256370c74581352726039201bc0010066000c01c812108fe01c40398077006e421c6374037800201cc03b803300760bfc30780030072048423f8071210e31dc0448c711b0e047c0838067006d00ee000800300720484019847f00e201cc01d8e19007a01dc8438c6a807b000ca2d403b8002000c01c8121006611fc0388073206e31ac92b807713960e8c03a8e1a80730004001803301be11fa01bc003011e01dc5648ad5150a057410b401f811e496a002c0070339000e000801f00660014001401f8002007c17f8135000205649ca4005a06e10bc0028218803f000c3e5801f24be000400f8033000610ac197910904f20d7200fc037000200cc001842b065e00642be82c50292038400f40378002000c0028019000208043e581591e3e039c7734035989e210a001d087000200cc3e580030bf2183c010862d06ad008600880848007000400187cb0c5a4b9401e806d00120cbc0ac80190402039c00ac073007629ba001c0010066010421684230c520564972803700364e5409a80151fb60fc488780350042) (q (ReplayFast.packedGroup 4 0x186c047800f00622b148d089f103a1003e4a785eb001a023c00783390125003e00184a1014600fc1fc4009807e2522002c003001e0744278802508a2023c008807300ee001451884e3145d001600181d109e20094228908701ea00140908c7709c60022008c00310d2023c0e8818f13e1003e280800d04b60acc0f98201011e00b4021400d801a006c020400d80060114009800d0096140403091a1040217d2006c0070036000c02081d1008a023c02591a124ee1d443988019001e009402380510019003e001804b08a200fc02484ab25bd00360018041008a023c02591a124ee1d243aa84f10bd601d4294400b8952102c0ad80d88013015c001c0070006000402780530161000e26987f9108600d405d86bf10863f8c00087b71d16013420684b30052134c027842f0012006c04586c500ce0052000c017006e006c0008133188e00740178b79000e25644e8803b005e00447bd4001805e421c0008003000e006c005822d13a2186c006800f13f60084011886905e21d9c78d879d1d72049497780548047001c63680631b0e01a2010c01b000e00040018033071a31b4217807300c6008a007c01b02e2096c362805d071a0bc4683800f03263b7c2248da6801f39e46838e19027601ca006c001003600fc100400b8006000400d800b0402) (ReplayFast.packedGroup 3 0x3000e006c00089c51392274430d815b081600e2000c0030002006c0038ad515de186c56483fb001500060018007000a000456e8af523420034039807b00121cbc3a7800e8013000c0038add08420022007c02715a10036001800700022b748d0800d147a00b400940018006023c002800d00e601dc007800114622b5c0088cb68003003c000807300ee023c002800d234201ec0098a3709de17ac4a7801509ba142200ac073001a1d243a88fcb0e6218e42108339125e3bd45144013811e007c008c6b900fd003e001808f000a003c400800300e62b5c8d0807b0c360efc2dc400f8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31518 : (runProg 6 (evenMask 217) (s31518,get4 s31518 0) p31518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h64 h76 h80 h84 h90 h95 h100 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4170 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5134 u84 84) u100 100) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R Z5969 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),Z7095,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4679 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1124,(R (R Z5317 u26 26) u90 90),Z1124,Z1124⟩,⟨(R (R Z2291 u76 76) u107 107),Z6752,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3422,(R (R Z7255 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5429,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2560,(R Z6837 u116 116),Z2560,Z2560⟩,⟨Z3633,Z7497,Z3633,Z3633⟩⟩,⟨⟨Z667,(R Z5007 u102 102),Z667,Z667⟩,⟨Z1726,(R (R Z5656 u100 100) u102 102),Z1726,Z1726⟩,⟨Z2825,(R Z6935 u80 80),Z2825,Z2825⟩,⟨Z3862,(R Z7744 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4263 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z5185 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2162,(R Z6111 u80 80),Z2162,Z2162⟩,⟨(R u62 Z3181 62),(R (R Z7135 u28 28) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z265,(R Z4749 u76 76),Z265,Z265⟩,⟨(R u71 Z1158 71),(R (R Z5339 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2348,Z6776,Z2348,Z2348⟩,⟨Z3469,(R Z7296 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4909 u84 84) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5489,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2619,Z6859,Z2619,Z2619⟩,⟨Z3672,(R Z7544 u116 116),Z3672,Z3672⟩⟩,⟨⟨Z705,(R Z5047 u117 117),Z705,Z705⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5693 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 Z2908 120),Z6985,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3884,Z7799,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5211 u102 102),Z1023,Z1023⟩,⟨(R u43 Z2198 43),(R Z6694 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7184,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2425 u45 45),(R Z6796 u28 28),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3521,(R Z7367 u95 95),Z3521,Z3521⟩⟩,⟨⟨Z553,(R (R Z4946 u26 26) u90 90),Z553,Z553⟩,⟨Z1566,(R Z5536 u102 102),Z1566,Z1566⟩,⟨(R Z2662 u116 116),(R Z6886 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3760,(R Z7593 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z770,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z770,Z770⟩,⟨(R Z1840 u40 40),(R Z5732 u102 102),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u121 Z2949 121),(R Z7043 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4404,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5262 u102 102),Z1082,Z1082⟩,⟨(R u43 Z2250 43),(R Z6733 u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3355,Z7216,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z337 7),(R Z4821 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5398 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2478 u40 40) u64 64),Z6815,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3579,(R (R Z7446 u28 28) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u109 Z629 109),Z4981,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1666 1),(R Z5597 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6906,Z2735,Z2735⟩,⟨Z3805,(R Z7671 u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z845 65),(R Z5102 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7068 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4187 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5141 u84 84) u102 102),Z917,Z917⟩,⟨Z2083,(R Z5995 u95 95),Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7105 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4696 u117 117),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1128,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1128,Z1128⟩,⟨(R u109 Z2322 109),Z6756,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R Z7262 u95 95),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4864 u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5444 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2581,(R Z6841 u28 28),Z2581,Z2581⟩,⟨Z3645,Z7508,Z3645,Z3645⟩⟩,⟨⟨(R Z677 u30 30),Z5014,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1746,(R (R Z5661 u100 100) u102 102),Z1746,Z1746⟩,⟨(R Z2848 u56 56),(R Z6939 u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z7750 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4269 u26 26) u90 90) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5194 u26 26) u90 90),Z973,Z973⟩,⟨Z2171,(R Z6318 u80 80),Z2171,Z2171⟩,⟨(R u126 Z3207 126),Z7145,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z287,(R (R Z4755 u76 76) u84 84),Z287,Z287⟩,⟨(R u71 Z1171 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 Z2365 62),(R Z6782 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3473,(R Z7300 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z493,(R Z4916 u84 84),Z493,Z493⟩,⟨(R u126 Z1530 126),Z5508,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2634,Z6865,Z2634,Z2634⟩,⟨Z3707,(R Z7566 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z714 7),Z5056,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u107 107),(R (R Z5698 u100 100) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2935 57),(R Z6994 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z3973 u76 76),(R Z7815 u116 116),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4308 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1046,(R Z5231 u117 117),Z1046,Z1046⟩,⟨(R u43 Z2209 43),(R Z6716 u80 80),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3319,(R (R Z7192 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5367 u26 26) u90 90) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2435,Z6802,Z2435,Z2435⟩,⟨Z3528,(R Z7407 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z561,(R (R Z4951 u26 26) u90 90),Z561,Z561⟩,⟨Z1606,(R Z5547 u117 117),Z1606,Z1606⟩,⟨Z2668,Z6890,Z2668,Z2668⟩,⟨Z3775,(R (R Z7603 u95 95) u116 116),Z3775,Z3775⟩⟩,⟨⟨Z775,(R (R (R Z5082 u26 26) u84 84) u90 90),Z775,Z775⟩,⟨Z1871,(R (R Z5739 u102 102) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z7050,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4424 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),Z5275,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2254,Z6737,Z2254,Z2254⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),(R Z4833 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5403 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u104 Z2491 104),(R Z6819 u28 28),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3594,(R (R Z7452 u28 28) u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u109 Z638 109),Z4989,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1694 65),(R Z5603 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2744,Z6918,Z2744,Z2744⟩,⟨Z3823,(R (R Z7703 u95 95) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z853 65),(R Z5114 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R Z5848 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4200,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R Z5150 u84 84),Z940,Z940⟩,⟨(R u121 Z2119 121),Z6014,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7121,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4719 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u109 Z2332 109),Z6761,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3446,Z7274,Z3446,Z3446⟩⟩,⟨⟨Z440,(R Z4887 u76 76),Z440,Z440⟩,⟨(R Z1469 u30 30),(R Z5452 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2596,(R Z6847 u28 28),Z2596,Z2596⟩,⟨Z3656,Z7515,Z3656,Z3656⟩⟩,⟨⟨Z695,Z5019,Z695,Z695⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5667 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u120 Z2856 120),(R Z6957 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3876,(R (R Z7757 u28 28) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4276 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R (R Z5198 u26 26) u90 90),Z980,Z980⟩,⟨Z2180,(R Z6410 u28 28),Z2180,Z2180⟩,⟨Z3211,(R Z7156 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4767 u76 76) u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1184,(R (R Z5350 u26 26) u90 90),Z1184,Z1184⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6786 u80 80),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3500,(R Z7322 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4925 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R Z5522 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2652,Z6871,Z2652,Z2652⟩,⟨Z3713,Z7581,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5062 u84 84) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1826,(R (R Z5704 u100 100) u117 117),Z1826,Z1826⟩,⟨(R u57 Z2939 57),(R Z7002 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z3979 u76 76) u84 84),Z7829,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5247 u100 100) u102 102),Z1070,Z1070⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,⟨Z3328,(R (R Z7200 u80 80) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2452 u107 107),Z6806,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3545,(R Z7416 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z571 u28 28),Z4960,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5582 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2675,Z6894,Z2675,Z2675⟩,⟨Z3782,Z7615,Z3782,Z3782⟩⟩,⟨⟨Z782,(R (R (R Z5087 u26 26) u84 84) u90 90),Z782,Z782⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5748 u102 102) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2962 121),Z7055,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4515 u102 102),Z141,Z141⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨Z2258,Z6741,Z2258,Z2258⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4839 u76 76) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1377,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1377,Z1377⟩,⟨(R u57 Z2512 57),Z6826,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R (R Z7466 u80 80) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z652,(R Z4995 u100 100),Z652,Z652⟩,⟨(R u65 Z1701 65),Z5610,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2780 62),(R Z6923 u95 95),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,(R Z7732 u116 116),Z3833,Z3833⟩⟩,⟨⟨Z871,(R Z5120 u84 84),Z871,Z871⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5859 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7078 u80 80),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4255 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R Z5173 u84 84),Z958,Z958⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7129 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4739 u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5334 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6766,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3454,(R Z7290 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z473,(R (R (R Z4905 u26 26) u84 84) u90 90),Z473,Z473⟩,⟨Z1479,(R Z5458 u102 102),Z1479,Z1479⟩,⟨(R Z2610 u116 116),(R Z6853 u95 95),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3665,Z7521,Z3665,Z3665⟩⟩,⟨⟨(R Z701 u80 80),(R Z5038 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u43 Z1767 43),(R Z5687 u100 100),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u120 Z2860 120),(R Z6969 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3880,(R (R Z7768 u28 28) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4292 u26 26) u90 90),Z35,Z35⟩,⟨Z989,(R (R (R Z5204 u26 26) u90 90) u117 117),Z989,Z989⟩,⟨Z2187,Z6614,Z2187,Z2187⟩,⟨(R Z3233 u64 64),Z7175,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4782 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1203,Z1203⟩,⟨(R u126 Z2390 126),(R (R Z6791 u80 80) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3509,(R Z7355 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z547,(R (R (R Z4940 u26 26) u90 90) u100 100),Z547,Z547⟩,⟨Z1557,(R Z5530 u100 100),Z1557,Z1557⟩,⟨Z2658,(R Z6881 u116 116),Z2658,Z2658⟩,⟨Z3754,(R (R Z7588 u28 28) u95 95),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z746 71),(R Z5071 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R Z5712 u102 102),Z1833,Z1833⟩,⟨(R u57 Z2943 57),(R Z7025 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),(R Z7852 u116 116),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4384,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),(R Z5253 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u43 Z2246 43),Z6728,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3341,Z7207,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4802 u76 76) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2461,Z6810,Z2461,Z2461⟩,⟨Z3550,(R Z7437 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z621 u45 45),Z4972,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z5591 u100 100),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2682,(R Z6899 u116 116),Z2682,Z2682⟩,⟨Z3787,Z7639,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5091 u84 84) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u40 40),(R Z5770 u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7061,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,Z4567,Z162,Z162⟩,⟨Z1118,(R (R Z5313 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2262,Z6748,Z2262,Z2262⟩,⟨Z3390,(R Z7249 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u95 95),(R (R (R Z5414 u26 26) u90 90) u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2542 121),Z6831,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,(R (R Z7484 u80 80) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z657,(R Z5001 u100 100),Z657,Z657⟩,⟨Z1713,Z5637,Z1713,Z1713⟩,⟨(R u62 Z2792 62),Z6928,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,(R (R Z7738 u28 28) u95 95),Z3858,Z3858⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5128 u84 84) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z7085 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4172 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5136 u84 84) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5977,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R Z3069 u107 107),Z7096,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4688,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1125,(R (R Z5320 u26 26) u90 90),Z1125,Z1125⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6753,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3425,(R Z7256 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4857 u76 76) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5431 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2572,Z6838,Z2572,Z2572⟩,⟨Z3641,(R Z7499 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z674,(R (R Z5008 u102 102) u117 117),Z674,Z674⟩,⟨Z1729,(R (R Z5657 u100 100) u102 102),Z1729,Z1729⟩,⟨Z2836,(R (R Z6936 u28 28) u80 80),Z2836,Z2836⟩,⟨Z3863,(R Z7745 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4264 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z968 u84 84),(R Z5186 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2163,Z6155,Z2163,Z2163⟩,⟨(R u62 Z3191 62),(R Z7136 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z267,(R Z4750 u76 76),Z267,Z267⟩,⟨(R u71 Z1161 71),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2360 62),(R Z6777 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3470,(R (R Z7297 u28 28) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4910 u84 84) u102 102),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5492,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2620,Z6860,Z2620,Z2620⟩,⟨Z3674,Z7548,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z707 7),Z5050,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1814 u100 100),(R (R Z5694 u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6988,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3885,(R Z7801 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R Z5223 u100 100),Z1030,Z1030⟩,⟨(R u43 Z2202 43),Z6713,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7185,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5362 u26 26) u90 90) u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u109 Z2429 109),(R Z6797 u95 95),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3522,(R Z7393 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z555,(R (R Z4947 u26 26) u90 90),Z555,Z555⟩,⟨Z1574,(R Z5537 u102 102),Z1574,Z1574⟩,⟨(R Z2663 u116 116),Z6887,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3762,(R Z7594 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z771,(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),Z771,Z771⟩,⟨Z1842,(R (R Z5734 u102 102) u117 117),Z1842,Z1842⟩,⟨(R u121 Z2951 121),Z7045,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5264 u102 102) u117 117),Z1088,Z1088⟩,⟨(R u43 Z2251 43),Z6734,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z339 7),(R Z4825 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6816 u116 116),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3589,(R (R Z7449 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨Z631,Z4984,Z631,Z631⟩,⟨(R u1 Z1672 1),(R Z5598 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2740,(R Z6907 u28 28),Z2740,Z2740⟩,⟨Z3806,(R Z7676 u116 116),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5103 u84 84) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z5842,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),(R Z7069 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4188 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R (R Z5142 u84 84) u102 102),Z926,Z926⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5998,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7107,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z194,Z4704,Z194,Z194⟩,⟨Z1129,(R (R Z5325 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u109 Z2323 109),Z6757,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3441,Z7265,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z430 65),(R Z4866 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5447 u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2582,(R Z6844 u28 28),Z2582,Z2582⟩,⟨Z3649,(R Z7510 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z684,Z5015,Z684,Z684⟩,⟨Z1758,(R (R Z5662 u100 100) u102 102),Z1758,Z1758⟩,⟨(R Z2849 u56 56),(R Z6942 u80 80),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3873,(R (R Z7752 u28 28) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z974,(R (R Z5195 u26 26) u90 90),Z974,Z974⟩,⟨Z2173,(R Z6322 u80 80),Z2173,Z2173⟩,⟨(R u126 Z3208 126),Z7148,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z294,(R (R (R Z4756 u76 76) u84 84) u100 100),Z294,Z294⟩,⟨(R u71 Z1174 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 Z2367 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3489,(R Z7303 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u43 Z503 43),(R Z4919 u84 84),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u126 Z1535 126),(R Z5509 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2635,Z6866,Z2635,Z2635⟩,⟨Z3708,(R Z7568 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R Z5700 u100 100),Z1820,Z1820⟩,⟨(R u57 Z2936 57),(R Z6998 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3974 u76 76),Z7822,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4311 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R Z5235 u100 100),Z1049,Z1049⟩,⟨(R u43 Z2210 43),Z6717,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3320,(R (R Z7193 u80 80) u95 95),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5368 u26 26) u90 90) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2437,Z6803,Z2437,Z2437⟩,⟨Z3531,(R (R Z7409 u80 80) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z564,(R Z4954 u100 100),Z564,Z564⟩,⟨Z1614,Z5566,Z1614,Z1614⟩,⟨Z2669,(R Z6891 u28 28),Z2669,Z2669⟩,⟨Z3776,Z7605,Z3776,Z3776⟩⟩,⟨⟨Z777,(R (R (R Z5083 u26 26) u84 84) u90 90),Z777,Z777⟩,⟨Z1874,(R Z5742 u102 102),Z1874,Z1874⟩,⟨(R u121 Z2956 121),(R Z7051 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4448,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),Z5292,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2255,(R Z6738 u28 28),Z2255,Z2255⟩,⟨Z3376,(R Z7225 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z363 71),(R Z4836 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1370,Z1370⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6820 u95 95),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3595,(R (R Z7454 u80 80) u95 95),Z3595,Z3595⟩⟩,⟨⟨(R u109 Z641 109),Z4990,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1695 65),(R (R Z5604 u102 102) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2745,Z6919,Z2745,Z2745⟩,⟨Z3824,Z7714,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5115 u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),(R Z5849 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3029 57),(R (R Z7073 u80 80) u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R Z5151 u84 84),Z942,Z942⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6030,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7124,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4720 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5329 u26 26) u90 90) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u109 Z2334 109),(R Z6762 u116 116),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3447,Z7275,Z3447,Z3447⟩⟩,⟨⟨Z453,(R Z4888 u76 76),Z453,Z453⟩,⟨(R Z1470 u30 30),(R Z5453 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2605,(R Z6849 u95 95),Z2605,Z2605⟩,⟨Z3658,Z7516,Z3658,Z3658⟩⟩,⟨⟨Z696,Z5020,Z696,Z696⟩,⟨(R Z1762 u100 100),(R (R Z5668 u100 100) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2857 120),Z6960,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3877,(R Z7758 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4287 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R Z5201 u26 26) u90 90),Z982,Z982⟩,⟨Z2183,Z6422,Z2183,Z2183⟩,⟨Z3230,(R Z7168 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4768 u26 26) u76 76) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1193,(R (R Z5351 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6787 u80 80),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3501,Z7337,Z3501,Z3501⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4937 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1546 126),(R Z5525 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2655,Z6878,Z2655,Z2655⟩,⟨Z3716,Z7584,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z723 7),(R Z5066 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R Z5707 u100 100),Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z7009,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3982 u76 76),(R Z7830 u116 116),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4356 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R Z5248 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u43 Z2243 43),(R Z6722 u95 95),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R Z4799 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R (R Z5375 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2454,Z6807,Z2454,Z2454⟩,⟨Z3546,(R Z7419 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z572 u28 28),(R Z4967 u100 100),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1643,Z5586,Z1643,Z1643⟩,⟨Z2676,Z6895,Z2676,Z2676⟩,⟨Z3783,(R Z7616 u116 116),Z3783,Z3783⟩⟩,⟨⟨Z783,(R Z5088 u84 84),Z783,Z783⟩,⟨Z1929,(R (R Z5749 u102 102) u117 117),Z1929,Z1929⟩,⟨(R u121 Z2963 121),Z7056,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4048 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4531 u102 102),Z158,Z158⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨Z2259,Z6744,Z2259,Z2259⟩,⟨Z3385,Z7244,Z3385,Z3385⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4842 u76 76) u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1381,(R (R Z5410 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u57 Z2518 57),(R Z6827 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R Z7470 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z653,(R Z4996 u100 100),Z653,Z653⟩,⟨(R u65 Z1703 65),Z5615,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),Z6924,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R (R Z7733 u28 28) u95 95),Z3835,Z3835⟩⟩,⟨⟨Z877,(R Z5121 u84 84),Z877,Z877⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5865 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3033 57),(R (R Z7080 u80 80) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4256 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z5176 u84 84),Z961,Z961⟩,⟨Z2157,Z6087,Z2157,Z2157⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4740 u76 76) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6770 u95 95),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3455,(R Z7293 u80 80),Z3455,Z3455⟩⟩,⟨⟨Z484,(R Z4906 u84 84),Z484,Z484⟩,⟨Z1481,Z5466,Z1481,Z1481⟩,⟨Z2611,(R (R Z6854 u95 95) u116 116),Z2611,Z2611⟩,⟨Z3666,(R Z7523 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R Z702 u80 80),Z5040,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u43 Z1770 43),(R Z5688 u100 100),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2868,Z6976,Z2868,Z2868⟩,⟨Z3881,(R Z7778 u95 95),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4295 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z992 u28 28),(R (R Z5206 u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2188,(R Z6622 u116 116),Z2188,Z2188⟩,⟨(R Z3234 u64 64),(R Z7178 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5357 u26 26) u90 90) u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2393 126),Z6793,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,(R Z7358 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z548,(R (R (R Z4941 u26 26) u90 90) u102 102),Z548,Z548⟩,⟨Z1560,(R Z5531 u100 100),Z1560,Z1560⟩,⟨Z2659,(R Z6883 u116 116),Z2659,Z2659⟩,⟨Z3756,(R Z7589 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,(R (R Z5713 u102 102) u117 117),Z1834,Z1834⟩,⟨(R u57 Z2945 57),Z7037,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4396,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5254 u100 100) u117 117),Z1076,Z1076⟩,⟨(R u43 Z2247 43),(R Z6729 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3351,Z7211,Z3351,Z3351⟩⟩,⟨⟨Z334,(R Z4812 u76 76),Z334,Z334⟩,⟨(R u121 Z1280 121),(R (R Z5380 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2467,Z6811,Z2467,Z2467⟩,⟨Z3572,(R (R Z7442 u80 80) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z623 u45 45),Z4973,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z5592 u100 100),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2686,Z6900,Z2686,Z2686⟩,⟨Z3789,(R Z7641 u116 116),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z823 1),(R Z5092 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1948 u40 40),Z5772,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7064,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4575 u117 117),Z163,Z163⟩,⟨Z1119,(R (R Z5314 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2280,(R Z6749 u80 80),Z2280,Z2280⟩,⟨Z3413,(R Z7250 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4847 u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u95 95),(R (R Z5417 u26 26) u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2547 121),Z6832,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3618,Z7490,Z3618,Z3618⟩⟩,⟨⟨Z661,(R Z5002 u102 102),Z661,Z661⟩,⟨Z1715,Z5645,Z1715,Z1715⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6932 u80 80),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3859,(R (R (R Z7739 u28 28) u95 95) u116 116),Z3859,Z3859⟩⟩,⟨⟨Z897,(R (R Z5131 u84 84) u100 100),Z897,Z897⟩,⟨(R u71 Z2019 71),Z5959,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),Z7087,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4182 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R (R Z5137 u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5979,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4691,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1126,(R (R Z5321 u26 26) u90 90),Z1126,Z1126⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6754 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3427,(R Z7258 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R Z4861 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5441,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2573,(R (R Z6839 u28 28) u95 95),Z2573,Z2573⟩,⟨Z3642,Z7501,Z3642,Z3642⟩⟩,⟨⟨(R Z675 u30 30),(R Z5010 u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1734,(R (R Z5658 u100 100) u102 102),Z1734,Z1734⟩,⟨Z2838,(R (R Z6937 u80 80) u95 95),Z2838,Z2838⟩,⟨Z3864,(R (R Z7746 u28 28) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5192 u84 84),Z969,Z969⟩,⟨Z2164,Z6202,Z2164,Z2164⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7138 u95 95),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z268,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2362 62),(R Z6780 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,(R (R Z7298 u80 80) u95 95),Z3471,Z3471⟩⟩,⟨⟨(R Z491 u90 90),(R Z4914 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1498 u125 125),Z5494,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2623,(R Z6861 u116 116),Z2623,Z2623⟩,⟨Z3675,(R Z7550 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z710 7),(R Z5052 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5696 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z6990 u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3886,Z7812,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R Z5224 u102 102),Z1032,Z1032⟩,⟨(R u43 Z2207 43),Z6714,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7189 u80 80),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u109 Z2430 109),Z6798,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3524,(R Z7403 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z557,(R (R (R Z4948 u26 26) u90 90) u117 117),Z557,Z557⟩,⟨Z1578,(R (R Z5538 u102 102) u117 117),Z1578,Z1578⟩,⟨(R Z2664 u116 116),Z6888,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,(R (R Z7595 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z773,(R (R (R Z5078 u26 26) u84 84) u90 90),Z773,Z773⟩,⟨(R Z1843 u40 40),(R Z5736 u102 102),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2952 121),Z7046,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5266 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u43 Z2252 43),Z6735,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3372,(R Z7218 u95 95),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4826 u76 76) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5401 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u104 Z2482 104),Z6817,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3591,(R (R Z7450 u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u109 Z632 109),Z4986,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1689 65),(R Z5601 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2741,Z6913,Z2741,Z2741⟩,⟨Z3808,(R (R Z7688 u28 28) u95 95),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5111 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z7070 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4191 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,(R (R Z5143 u84 84) u102 102),Z928,Z928⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6001,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7114,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4708,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5326 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u109 Z2325 109),Z6758,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3443,Z7269,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z431 65),(R Z4867 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5448 u100 100),Z1447,Z1447⟩,⟨Z2585,(R Z6845 u28 28),Z2585,Z2585⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z686,Z5016,Z686,Z686⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5665 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2850 u56 56),Z6948,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3874,(R Z7753 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4273 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,(R (R (R Z5196 u26 26) u90 90) u100 100),Z976,Z976⟩,⟨Z2175,Z6370,Z2175,Z2175⟩,⟨(R u126 Z3209 126),Z7154,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4761 u76 76) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1182,(R (R Z5347 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u62 Z2368 62),(R (R Z6784 u80 80) u95 95),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3491,Z7309,Z3491,Z3491⟩⟩,⟨⟨Z514,(R Z4920 u84 84),Z514,Z514⟩,⟨(R u126 Z1536 126),Z5519,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2637,(R Z6867 u116 116),Z2637,Z2637⟩,⟨Z3710,(R Z7578 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z719 7),(R Z5058 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,(R Z5701 u100 100),Z1821,Z1821⟩,⟨(R u57 Z2937 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z3976 u76 76),Z7827,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4312 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,(R Z5236 u102 102),Z1051,Z1051⟩,⟨(R u43 Z2212 43),Z6718,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3322,(R Z7195 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),Z1235,Z1235⟩,⟨(R u109 Z2441 109),(R Z6804 u116 116),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3533,(R Z7412 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R Z569 u28 28),(R Z4955 u102 102),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5573 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2670,(R Z6892 u95 95),Z2670,Z2670⟩,⟨Z3778,Z7612,Z3778,Z3778⟩⟩,⟨⟨Z779,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z779,Z779⟩,⟨(R Z1893 u45 45),(R (R Z5743 u102 102) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2957 121),(R Z7053 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4452,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5299 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2256,(R Z6739 u95 95),Z2256,Z2256⟩,⟨Z3378,Z7227,Z3378,Z3378⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4837 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1375,(R (R Z5406 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2507,Z6822,Z2507,Z2507⟩,⟨Z3608,(R Z7461 u80 80),Z3608,Z3608⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4991 u100 100) u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),(R Z5606 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2772,Z6920,Z2772,Z2772⟩,⟨Z3825,(R Z7716 u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5116 u84 84) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7074 u80 80),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4228,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5152 u84 84),Z943,Z943⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6041 u80 80),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z3120 u128 128),(R Z7126 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5330 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u109 Z2336 109),Z6763,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3451,(R Z7276 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z462,(R (R Z4900 u76 76) u117 117),Z462,Z462⟩,⟨(R Z1471 u30 30),(R Z5454 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2607 u116 116),(R Z6850 u95 95),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3661,Z7518,Z3661,Z3661⟩⟩,⟨⟨(R Z699 u80 80),Z5036,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5670 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2858 120),(R Z6961 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3878,(R (R Z7764 u28 28) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4288 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,(R (R Z5202 u26 26) u90 90),Z983,Z983⟩,⟨Z2185,(R Z6542 u28 28),Z2185,Z2185⟩,⟨Z3231,(R Z7170 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4772 u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1194,(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),Z1194,Z1194⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6789 u80 80),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3505,Z7346,Z3505,Z3505⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4938 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1547 u90 90),(R Z5526 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2656,(R Z6879 u116 116),Z2656,Z2656⟩,⟨Z3719,Z7585,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z725 7),(R Z5067 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,(R Z5710 u102 102),Z1828,Z1828⟩,⟨(R u57 Z2941 57),Z7018,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3983 u76 76),Z7831,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4367,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R Z5251 u100 100),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u43 Z2244 43),Z6724,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z331 71),(R Z4800 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z5376 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2455,(R Z6808 u28 28),Z2455,Z2455⟩,⟨Z3547,(R (R Z7421 u80 80) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z599,(R Z4968 u102 102),Z599,Z599⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z5587 u100 100) u102 102),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2680,Z6897,Z2680,Z2680⟩,⟨Z3784,Z7622,Z3784,Z3784⟩⟩,⟨⟨Z784,(R Z5089 u84 84),Z784,Z784⟩,⟨Z1931,(R Z5752 u102 102),Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7059 u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z4539 u102 102) u117 117),Z160,Z160⟩,⟨Z1113,(R Z5309 u117 117),Z1113,Z1113⟩,⟨Z2260,Z6745,Z2260,Z2260⟩,⟨Z3386,(R Z7246 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z387,(R (R Z4843 u76 76) u100 100),Z387,Z387⟩,⟨(R Z1388 u95 95),(R (R Z5411 u26 26) u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u121 Z2535 121),(R Z6829 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z7471 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z654,(R Z4997 u100 100),Z654,Z654⟩,⟨(R u65 Z1704 65),Z5633,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2789 62),Z6925,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3840,(R (R Z7734 u28 28) u95 95),Z3840,Z3840⟩⟩,⟨⟨Z883,(R Z5125 u84 84),Z883,Z883⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5868,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7083,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4259 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z5178 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2159,Z6103,Z2159,Z2159⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z247,(R Z4746 u76 76),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6772,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3456,(R Z7294 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4907 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,Z5468,Z1490,Z1490⟩,⟨(R Z2612 u116 116),(R Z6855 u95 95),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3668,(R Z7524 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z703,Z5041,Z703,Z703⟩,⟨(R u43 Z1773 43),(R (R Z5689 u100 100) u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2877 u117 117),Z6978,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3882,(R (R Z7780 u95 95) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4296 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z995 u28 28),(R (R Z5207 u26 26) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u43 Z2194 43),Z6638,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3254,(R Z7179 u95 95),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5358 u26 26) u90 90) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2401,Z6794,Z2401,Z2401⟩,⟨Z3517,(R (R Z7360 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z550,(R (R Z4942 u26 26) u90 90),Z550,Z550⟩,⟨Z1562,(R Z5532 u102 102),Z1562,Z1562⟩,⟨(R Z2660 u116 116),Z6884,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3758,(R Z7590 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1838,(R Z5715 u102 102),Z1838,Z1838⟩,⟨(R u57 Z2947 57),(R Z7038 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4399,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5256 u100 100),Z1077,Z1077⟩,⟨(R u43 Z2248 43),Z6731,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3352,(R Z7213 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),(R Z4813 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),(R (R Z5381 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6812,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3574,(R (R (R Z7444 u28 28) u80 80) u95 95),Z3574,Z3574⟩⟩,⟨⟨(R Z625 u45 45),(R Z4979 u100 100),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5593 u100 100),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2723,Z6903,Z2723,Z2723⟩,⟨Z3801,(R (R Z7643 u28 28) u95 95),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1949,Z5773,Z1949,Z1949⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7065,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4064⟩⟩,⟨⟨⟨Z164,(R Z4659 u117 117),Z164,Z164⟩,⟨Z1121,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1121,Z1121⟩,⟨(R (R Z2289 u100 100) u107 107),Z6750,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3415,(R Z7253 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4848 u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u95 95),(R Z5419 u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2548 121),Z6835,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7491 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z663,(R Z5005 u102 102),Z663,Z663⟩,⟨Z1723,Z5652,Z1723,Z1723⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6933 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3860,(R (R Z7740 u28 28) u95 95),Z3860,Z3860⟩⟩,⟨⟨Z909,(R (R Z5132 u84 84) u100 100),Z909,Z909⟩,⟨(R u71 Z2021 71),Z5962,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),Z7091,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4184 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5138 u84 84) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5993 u95 95),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z3092 u64 64),(R Z7098 u95 95),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4692,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1127,(R (R Z5322 u26 26) u90 90),Z1127,Z1127⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6755 u95 95),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3428,(R Z7261 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R Z4863 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5443 u100 100) u102 102),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2576,(R Z6840 u28 28),Z2576,Z2576⟩,⟨Z3644,Z7505,Z3644,Z3644⟩⟩,⟨⟨(R Z676 u30 30),(R Z5011 u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1736,(R (R (R Z5659 u100 100) u102 102) u117 117),Z1736,Z1736⟩,⟨Z2843,(R Z6938 u80 80),Z2843,Z2843⟩,⟨Z3866,(R Z7747 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5193 u26 26) u90 90),Z971,Z971⟩,⟨Z2166,(R (R Z6313 u80 80) u95 95),Z2166,Z2166⟩,⟨(R u126 Z3206 126),(R (R Z7143 u95 95) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z269,(R (R Z4753 u76 76) u84 84),Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R Z5342 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 Z2364 62),(R Z6781 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3472,(R Z7299 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4915 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5502,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2632,Z6863,Z2632,Z2632⟩,⟨Z3677,(R Z7562 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z713 7),(R Z5053 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5697 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6993 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z3895 u76 76),(R Z7813 u116 116),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4307 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z5230,Z1044,Z1044⟩,⟨(R u43 Z2208 43),Z6715,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3318,(R Z7191 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u109 Z2431 109),Z6799,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3525,(R Z7404 u80 80),Z3525,Z3525⟩⟩,⟨⟨Z559,(R (R Z4950 u26 26) u90 90),Z559,Z559⟩,⟨Z1579,Z5546,Z1579,Z1579⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,⟨Z3764,(R Z7596 u28 28),Z3764,Z3764⟩⟩,⟨⟨Z774,(R (R (R Z5081 u26 26) u84 84) u90 90),Z774,Z774⟩,⟨(R Z1844 u40 40),(R Z5737 u102 102),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u121 Z2953 121),Z7049,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4416,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5267 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2253,Z6736,Z2253,Z2253⟩,⟨Z3373,Z7220,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4827 u76 76) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R Z5402 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u104 Z2485 104),Z6818,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3593,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u109 Z635 109),(R Z4987 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1692 65),(R Z5602 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2743,(R Z6915 u116 116),Z2743,Z2743⟩,⟨Z3818,(R (R Z7695 u28 28) u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z851 65),(R Z5113 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z5846,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7071 u80 80),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4192 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R (R Z5146 u84 84) u102 102),Z938,Z938⟩,⟨(R u121 Z2117 121),Z6002,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3107,(R Z7116 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5327 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u109 Z2330 109),Z6760,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3445,(R Z7270 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z436,(R Z4884 u76 76),Z436,Z436⟩,⟨Z1461,(R (R Z5450 u100 100) u117 117),Z1461,Z1461⟩,⟨Z2586,(R (R Z6846 u28 28) u116 116),Z2586,Z2586⟩,⟨Z3652,(R Z7513 u95 95),Z3652,Z3652⟩⟩,⟨⟨Z687,(R Z5017 u117 117),Z687,Z687⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5666 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2851,Z6955,Z2851,Z2851⟩,⟨Z3875,(R Z7756 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4275 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z977,(R (R (R Z5197 u26 26) u90 90) u102 102),Z977,Z977⟩,⟨Z2177,Z6374,Z2177,Z2177⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7155,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4763 u76 76) u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1183,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1183,Z1183⟩,⟨(R Z2370 u45 45),(R Z6785 u80 80),(R Z2370 u45 45),(R Z2370 u45 45)⟩,⟨Z3498,Z7313,Z3498,Z3498⟩⟩,⟨⟨Z531,(R (R Z4921 u26 26) u90 90),Z531,Z531⟩,⟨(R u126 Z1541 126),(R (R Z5521 u100 100) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2651,Z6868,Z2651,Z2651⟩,⟨Z3712,(R Z7579 u95 95),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5061 u84 84) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R (R Z5703 u100 100) u117 117),Z1822,Z1822⟩,⟨(R u57 Z2938 57),(R Z7000 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7828 u116 116),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4347,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,(R Z5243 u117 117),Z1054,Z1054⟩,⟨(R u43 Z2213 43),Z6719,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3326,(R Z7198 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 Z2443 109),Z6805,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3534,(R (R Z7413 u28 28) u80 80),Z3534,Z3534⟩⟩,⟨⟨(R Z570 u28 28),Z4956,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5580,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2674,Z6893,Z2674,Z2674⟩,⟨Z3780,Z7614,Z3780,Z3780⟩⟩,⟨⟨Z780,(R (R (R Z5086 u26 26) u84 84) u90 90),Z780,Z780⟩,⟨(R Z1897 u45 45),(R Z5746 u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2961 121),Z7054,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4473 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z5301,Z1103,Z1103⟩,⟨Z2257,Z6740,Z2257,Z2257⟩,⟨Z3382,Z7234,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R (R Z5407 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u57 Z2509 57),Z6825,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7465 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z646,(R Z4992 u100 100),Z646,Z646⟩,⟨(R u65 Z1700 65),(R Z5607 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2777 62),(R Z6922 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R Z7728 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z864,(R Z5117 u84 84),Z864,Z864⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5858 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3031 57),(R Z7075 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4232,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z954,(R Z5155 u84 84),Z954,Z954⟩,⟨Z2136,Z6073,Z2136,Z2136⟩,⟨(R Z3121 u116 116),(R (R Z7128 u28 28) u95 95),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5333 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6764 u80 80),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3452,(R Z7288 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R Z466 u26 26),(R Z4904 u84 84),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1472 u30 30),(R Z5457 u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2608 u116 116),(R Z6852 u95 95),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3663,(R Z7520 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R Z700 u80 80),Z5037,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5671 u100 100),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 Z2859 120),Z6964,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3879,(R (R Z7766 u28 28) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4291 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R (R Z5203 u26 26) u90 90),Z986,Z986⟩,⟨Z2186,(R Z6554 u28 28),Z2186,Z2186⟩,⟨(R Z3232 u64 64),(R Z7173 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4779 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1196,Z1196⟩,⟨(R u126 Z2386 126),(R Z6790 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,Z7349,Z3506,Z3506⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4939 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1554,(R Z5527 u100 100),Z1554,Z1554⟩,⟨Z2657,Z6880,Z2657,Z2657⟩,⟨Z3742,(R Z7586 u116 116),Z3742,Z3742⟩⟩,⟨⟨(R u71 Z742 71),(R Z5068 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1832,(R Z5711 u102 102),Z1832,Z1832⟩,⟨(R u57 Z2942 57),(R Z7020 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7851 u116 116),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4372,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R Z5252 u100 100),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u43 Z2245 43),Z6727,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3339,Z7204,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4801 u76 76) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5377 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2458,(R Z6809 u95 95),Z2458,Z2458⟩,⟨Z3548,(R Z7427 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z620,Z4969,Z620,Z620⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z5588 u100 100),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2681,Z6898,Z2681,Z2681⟩,⟨Z3786,(R Z7628 u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5090 u84 84) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1933,Z5769,Z1933,Z1933⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7060,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4551 u102 102),Z161,Z161⟩,⟨Z1116,Z5312,Z1116,Z1116⟩,⟨Z2261,(R Z6746 u116 116),Z2261,Z2261⟩,⟨Z3388,(R (R Z7248 u28 28) u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4844 u76 76) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u95 95),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u121 Z2541 121),(R Z6830 u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R (R Z7472 u80 80) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z656,(R Z5000 u100 100),Z656,Z656⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨(R u62 Z2790 62),Z6926,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3854,(R (R Z7735 u28 28) u95 95),Z3854,Z3854⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u71 Z2016 71),(R Z5871 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z7084,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4260 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z5181 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2161,Z6107,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z261,(R (R Z4747 u76 76) u117 117),Z261,Z261⟩,⟨(R u7 Z1149 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6775,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3458,(R Z7295 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R Z488 u76 76),(R Z4908 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5471,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2613,Z6856,Z2613,Z2613⟩,⟨Z3670,(R (R Z7529 u28 28) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z704 u80 80),(R Z5043 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1788,(R Z5691 u100 100),Z1788,Z1788⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6980 u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3883,(R (R Z7792 u95 95) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z996 u28 28),(R Z5210 u100 100),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u43 Z2196 43),(R Z6646 u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7181,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u43 Z2407 43),Z6795,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3519,(R Z7366 u95 95),Z3519,Z3519⟩⟩,⟨⟨Z551,(R (R Z4945 u26 26) u90 90),Z551,Z551⟩,⟨Z1563,(R Z5535 u102 102),Z1563,Z1563⟩,⟨(R Z2661 u116 116),Z6885,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3759,(R Z7591 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z764,(R (R (R Z5075 u26 26) u84 84) u90 90),Z764,Z764⟩,⟨(R Z1839 u40 40),(R Z5716 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2948 57),Z7042,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4003 u76 76) u100 100)⟩⟩,⟨⟨⟨Z88,Z4400,Z88,Z88⟩,⟨Z1079,(R Z5257 u100 100),Z1079,Z1079⟩,⟨(R u43 Z2249 43),Z6732,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,Z7215,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4814 u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R (R Z5397 u26 26) u90 90),Z1341,Z1341⟩,⟨(R Z2477 u64 64),Z6814,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,(R (R Z7445 u28 28) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z628,(R Z4980 u102 102),Z628,Z628⟩,⟨(R u1 Z1663 1),(R Z5596 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2729,Z6905,Z2729,Z2729⟩,⟨Z3803,(R (R Z7650 u28 28) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z843 65),(R Z5101 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1950 u40 40),(R Z5785 u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7066 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4068⟩⟩,⟨⟨⟨Z166,Z4676,Z166,Z166⟩,⟨Z1123,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1123,Z1123⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6751,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3420,(R Z7254 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4849 u76 76) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R Z5420 u102 102),Z1427,Z1427⟩,⟨(R Z2556 u117 117),Z6836,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3620,Z7494,Z3620,Z3620⟩⟩,⟨⟨Z665,(R Z5006 u102 102),Z665,Z665⟩,⟨Z1724,(R (R Z5653 u100 100) u102 102),Z1724,Z1724⟩,⟨(R u126 Z2816 126),(R Z6934 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,(R Z7741 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5133 u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5963,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3057 121),(R Z7093 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4168 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31518 ok31518)
