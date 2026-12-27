import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s27198 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080980466318344216) (lf 90117) (lf 90117)) (node (lf 12148121765) (lf 116561655005256) (lf 12148121765) (lf 12148121765)) (node (lf 118761216090248) (lf 8191210135125922136086) (lf 118761216090248) (lf 118761216090248)) (lf 62129856716849)) (node (node (lf 81000834017446539126980612) (lf 9150566931048665137180) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1053967664244621398) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965257) (lf 855785095276511268) (lf 7583965257) (lf 7583965257)) (lf 3162383)) (node (node (lf 12013723795) (lf 9150485879449511854132) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 8191102041038283653128) (lf 12550824083) (lf 12550824083)) (node (lf 14564360392) (lf 1071957878195994672) (lf 14564360392) (lf 14564360392)) (lf 126452897726475)) (node (node (lf 2147721228) (lf 900822184887844922) (lf 2147721228) (lf 2147721228)) (node (lf 4765294659) (lf 855760899578249228) (lf 4765294659) (lf 4765294659)) (node (lf 4353927054535982366758) (lf 999903577860980798) (lf 4353927054535982366758) (lf 4353927054535982366758)) (lf 15301640203))) (node (node (node (lf 1335431) (lf 15435874328) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 136352864600136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314800843) (lf 8781388857392947822624) (lf 129207314800843) (lf 129207314800843)) (lf 679987)) (node (node (lf 253969) (lf 98967589650476) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 828755801064947750) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 99516339626117) (lf 1026919677798563892) (lf 99516339626117) (lf 99516339626117)) (node (lf 279253416822489110) (lf 936823494653018120) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 6376054863) (lf 1071961177267748926) (lf 6376054863) (lf 6376054863)) (lf 10470088732)) (node (node (lf 10805829783) (lf 12482953274) (lf 10805829783) (lf 10805829783)) (node (lf 97926090784102505085681668) (lf 720657311219318804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 8781623065464292442182) (lf 66528037642343) (lf 66528037642343)) (lf 10469212184))) (node (node (node (lf 11074084997) (lf 9150395794262824747036) (lf 11074084997) (lf 11074084997)) (node (lf 11879620745) (lf 8855473095452583051340) (lf 11879620745) (lf 11879620745)) (node (lf 13960323274) (lf 999900283084193824) (lf 13960323274) (lf 13960323274)) (lf 13798705064517816729654)) (node (node (lf 927837191354318982) (lf 8486457131592242069548) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 9150666053121420951658) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 8191210143922015158310) (lf 119311307530389) (lf 119311307530389)) (lf 3162431)) (node (node (lf 86871553228934) (lf 128654940913716) (lf 86871553228934) (lf 86871553228934)) (node (lf 12416639157) (lf 999873891047030792) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 972891881070067792) (lf 6913040483) (lf 6913040483)) (lf 109960223064128)) (node (node (lf 87045020344130017658339344) (lf 1035944469373550656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177416278150) (lf 8191075027137100775446) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 58830449360938) (lf 918834384642424856))) (node (node (node (lf 79791760533807327459983364) (lf 9150485866255372320796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 9150611997831264501844) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 8781541979780278698016) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 10805715081) (lf 9150666019036560490540) (lf 10805715081) (lf 10805715081)) (node (lf 132503030833297) (lf 8191029983444245594120) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401673) (lf 936849888971980842) (lf 5973401673) (lf 5973401673)) (lf 3211601)) (node (node (lf 12550660253) (lf 8412670160794827784246) (lf 12550660253) (lf 12550660253)) (node (lf 35738356244511) (lf 828753600296828940) (lf 35738356244511) (lf 35738356244511)) (node (lf 57731139018789) (lf 7674737351848366751806) (lf 57731139018789) (lf 57731139018789)) (lf 1026937272333533268)) (node (node (lf 12013854883) (lf 15704342592) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 7305703369191469744150) (lf 57730333745221) (lf 57730333745221)) (lf 132507192090855) (lf 918844280247222296)))) (node (node (node (node (lf 155655) (lf 125351037157400) (lf 155655) (lf 155655)) (node (lf 15369412773) (lf 119860189937736) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 8191246163922941165590) (lf 58829979639883) (lf 58829979639883)) (lf 62129789599792)) (node (node (lf 95118293082253) (lf 9150611967044938924060) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299260428) (lf 1053968763756265558) (lf 26391299260428) (lf 26391299260428)) (node (lf 132505178595533) (lf 999900283352629284) (lf 132505178595533) (lf 132505178595533)) (lf 3293455)) (node (node (lf 1220629) (lf 8855355988668131672116) (lf 1220629) (lf 1220629)) (node (lf 3557179412) (lf 855785093397463048) (lf 3557179412) (lf 3557179412)) (node (lf 136354006204616) (lf 7969903263730184568880) (lf 136354006204616) (lf 136354006204616)) (lf 100064618266648)) (node (node (lf 10805813389) (lf 8855337977568157040698) (lf 10805813389) (lf 10805813389)) (node (lf 14161600707) (lf 972854491232108556) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 972886377069330500) (lf 135805726941351) (lf 135805726941351)) (lf 15704342539))) (node (node (node (lf 1597603) (lf 16107044888) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 116561923440716) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173398221003) (lf 747685506053357600) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 2023603)) (node (node (lf 647215) (lf 9150404810258172526636) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 855785095410728998) (lf 14698586323) (lf 14698586323)) (lf 3195173)) (node (node (lf 810733704834072708) (lf 12080300084) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091763) (lf 1071931485487398920) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610177917086) (lf 118759604551748) (lf 122610177917086) (lf 122610177917086)) (lf 900818890580885556)) (node (node (lf 1564831) (lf 8855473085556978401338) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 891813891221798932) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 8191327260602071187536) (lf 62129454227529) (lf 62129454227529)) (lf 1026915279751708696))) (node (node (node (lf 738671712145571973) (lf 9150404801462079504412) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 101166882275492) (lf 128656551526476) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758972044) (lf 7969849211738563002400) (lf 13758972044) (lf 13758972044)) (lf 136356019617974)) (node (node (lf 3288473613) (lf 1026915279752052780) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 5903588682303826657288) (lf 1450033) (lf 1450033)) (node (lf 14295908500) (lf 7969885243834116915238) (lf 14295908500) (lf 14295908500)) (lf 3227973)) (node (node (lf 18143619768341) (lf 900819985864589366) (lf 18143619768341) (lf 18143619768341)) (node (lf 136351858475188) (lf 6493929530858903093260) (lf 136351858475188) (lf 136351858475188)) (node (lf 15504023779) (lf 999917876880851032) (lf 15504023779) (lf 15504023779)) (lf 126452897726528)) (node (node (lf 88521290514576) (lf 125351037157440) (lf 88521290514576) (lf 88521290514576)) (node (lf 48933166964805) (lf 828752501456273430) (lf 48933166964805) (lf 48933166964805)) (lf 129207851638955) (lf 1116992771199516696))) (node (node (node (lf 9731907717) (lf 8412670146501176623132) (lf 9731907717) (lf 9731907717)) (node (lf 129205167038635) (lf 126458065109076) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 972865487422292000) (lf 16040730831) (lf 16040730831)) (lf 3318163)) (node (node (lf 14027071633) (lf 8633895980591412068404) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 7010483398720960593928) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 855777392252665898) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 14698373277) (lf 116560447045686) (lf 14698373277) (lf 14698373277)) (node (lf 105015911309471) (lf 765688909446594572) (lf 105015911309471) (lf 105015911309471)) (node (lf 57181383196708) (lf 8781541996272953114686) (lf 57181383196708) (lf 57181383196708)) (lf 126452897726550)) (node (node (lf 8338730055520019054755) (lf 8043699260418551283784) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 8781442895090918227990) (lf 48933703852041) (lf 48933703852041)) (lf 132507192058031) (lf 1080973869248479256)))) (node (node (node (node (lf 548883) (lf 704536) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 125357748158536) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 936831192845123606) (lf 113813212455107) (lf 113813212455107)) (lf 132507191877809)) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 1117021358502264918) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 7305766427282834440228) (lf 132505178579089) (lf 132505178579089)) (lf 3227925)) (node (node (lf 46732801155093) (lf 8043735278220454035508) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 972878683709308936) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107578442) (lf 8781650074967428808752) (lf 6107578442) (lf 6107578442)) (lf 126452897726488)) (node (node (lf 1302559) (lf 8855355991966666555450) (lf 1302559) (lf 1302559)) (node (lf 1017928978064261315) (lf 8191029990041315360788) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1108016365720846502) (lf 114356189265988) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 16643981323))) (node (node (node (lf 2483101701) (lf 9150359765465805717532) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1117004865827684428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 7674638256163890004000) (lf 44535388921925) (lf 44535388921925)) (lf 135255098540210)) (node (node (lf 1433745) (lf 1116987273641459756) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 936849888703545382) (lf 14698569875) (lf 14698569875)) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 8634103146174271488052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617327796375) (lf 891787499989942280) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376005665) (lf 909835988728627270) (lf 6376005665) (lf 6376005665)) (lf 12080701492)) (node (node (lf 14966841503) (lf 918844280247222336) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768159698950) (lf 101165002719252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004680) (lf 999917871512141912) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 98961818288152))) (node (node (node (lf 319495) (lf 9150422815860589019164) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 1026937269984608340) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465223) (lf 972865486348386336) (lf 5436465223) (lf 5436465223)) (lf 8121139288)) (node (node (lf 5435957257) (lf 119858310889516) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 7969660047360073564168) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 8781587019075087368230) (lf 48934106488855) (lf 48934106488855)) (lf 3211591)) (node (node (lf 48930482233367) (lf 7527172402059630149686) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959832618) (lf 6272613637970259607564) (lf 3959832618) (lf 3959832618)) (node (lf 15772475619) (lf 1071978769453793374) (lf 15772475619) (lf 15772475619)) (lf 524299)) (node (node (lf 2617548835) (lf 1026940568519524416) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 828753600967917590) (lf 57729796874311) (lf 57729796874311)) (lf 129207784521898) (lf 109955995140120))) (node (node (node (lf 106507) (lf 9150539909450900865052) (lf 106507) (lf 106507)) (node (lf 1053937981860438178) (lf 131955623329876) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972615) (lf 1071944679627227168) (lf 14966972615) (lf 14966972615)) (lf 3227913)) (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 7969714090555602108424) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865689) (lf 8781505956480817807402) (lf 66526426865689) (lf 66526426865689)) (lf 3342697)) (node (node (lf 102265185861778) (lf 119858981978166) (lf 102265185861778) (lf 102265185861778)) (node (lf 105015575691422) (lf 101164465553420) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369781412) (lf 909831585313407038) (lf 15369781412) (lf 15369781412)) (lf 136348502523990)) (node (node (lf 55528894341157) (lf 9150503904843137646664) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614601) (lf 936849887629803542) (lf 114912455614601) (lf 114912455614601)) (lf 1080995317913796782) (lf 1026932871938015256)))) (node (node (node (node (lf 1204357) (lf 1117018059967332376) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 9150639012831959007304) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 8781623039076013375510) (lf 129206375243971) (lf 129206375243971)) (lf 974931)) (node (node (lf 918820095555379332) (lf 136349911810076) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95119165653132) (lf 9150612001129799385178) (lf 95119165653132) (lf 95119165653132)) (node (lf 8855378520966094717072) (lf 8781505953182282924068) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3211543)) (node (node (lf 83418980840616371656237060) (lf 8855392017465150701620) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101167217803412) (lf 7674701293364533772296) (lf 101167217803412) (lf 101167217803412)) (node (lf 1826911) (lf 936853188446388286) (lf 1826911) (lf 1826911)) (lf 954848891969896476)) (node (node (lf 4228112407) (lf 9150539925943575281722) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 7305631310497920057364) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 8191291226307494019142) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026906483658555416))) (node (node (node (lf 4630683653) (lf 8412526031313100505116) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 8634103159368411021388) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099844) (lf 101165807730720) (lf 43985633099844) (lf 43985633099844)) (lf 8121147447)) (node (node (lf 1695879) (lf 9150503889449974857772) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 128658296356966) (lf 16040468655) (lf 16040468655)) (node (lf 48384216547396) (lf 1071957877524906022) (lf 48384216547396) (lf 48384216547396)) (lf 3178801)) (node (node (lf 84023517438318590189256710) (lf 9150620987438333214772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 936823496263729160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6308888608) (lf 108864000032838) (lf 6308888608) (lf 6308888608)) (lf 981884783385329718)) (node (node (lf 2214830097) (lf 1117004865827602496) (lf 2214830097) (lf 2214830097)) (node (lf 127007486173379) (lf 6051252714582900473878) (lf 127007486173379) (lf 127007486173379)) (lf 61030076604459) (lf 1080962874132037656))) (node (node (node (lf 1368199) (lf 1080949679992602652) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 8634058127770183745620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 7674737335355692335136) (lf 6375989323) (lf 6375989323)) (lf 16711884985)) (node (node (lf 9731940489) (lf 8855473077860397006892) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849709) (lf 828744803935240200) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 1071947978162110502) (lf 1777753) (lf 1777753)) (lf 3342663)) (node (node (lf 48929945329673) (lf 109963377180726) (lf 48929945329673) (lf 48929945329673)) (node (lf 104466155454634) (lf 8191075021639542636556) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772442787) (lf 972881979022803006) (lf 15772442787) (lf 15772442787)) (lf 1117002667811340360)) (node (node (lf 11476967587) (lf 1117018059967332416) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 8781397859094644441110) (lf 57729259986953) (lf 57729259986953)) (lf 62129856929839) (lf 128649974513688))) (node (node (node (lf 42333143932933) (lf 1116978477548617756) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 1080983764853276758) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 765702103586127908) (lf 1712209) (lf 1712209)) (lf 3178765)) (node (node (lf 1220755) (lf 12080119860) (lf 1220755) (lf 1220755)) (node (lf 12550856883) (lf 7969732104954111623176) (lf 12550856883) (lf 12550856883)) (node (lf 66526426767385) (lf 936849889374634032) (lf 66526426767385) (lf 66526426767385)) (lf 3162487)) (node (node (lf 119859250970770) (lf 126456051843126) (lf 119859250970770) (lf 119859250970770)) (node (lf 4362584096) (lf 972878683977744396) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616103) (lf 8781587032269226901566) (lf 61029942616103) (lf 61029942616103)) (lf 1053962168632688730)) (node (node (lf 12148056227) (lf 8412670170690432434248) (lf 12148056227) (lf 12148056227)) (node (lf 972891882211819656) (lf 1071957876451164182) (lf 972891882211819656) (lf 972891882211819656)) (lf 1076488969238724782) (lf 116554004594712))))) (node (node (node (node (node (lf 155653) (lf 1117009263874179096) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 1117002666804428872) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 855766399552307222) (lf 1663051) (lf 1663051)) (lf 62129454063665)) (node (node (lf 81000834017453136196747268) (lf 119857237147676) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26391299309604) (lf 1080989262411497558) (lf 26391299309604) (lf 26391299309604)) (node (lf 5436416017) (lf 891813892295540772) (lf 5436416017) (lf 5436416017)) (lf 3211535)) (node (node (lf 14161207443) (lf 109963242962996) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 747672311913824264) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16644776148) (lf 972874282441408560) (lf 16644776148) (lf 16644776148)) (lf 85763786211335)) (node (node (lf 1946320908) (lf 1053944574500143162) (lf 1946320908) (lf 1946320908)) (node (lf 5033730115) (lf 7674701295563557027852) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 8781650082664010203198) (lf 131407143526599) (lf 131407143526599)) (lf 1117019160485757030))) (node (node (node (lf 1597575) (lf 1117021358502264856) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 954875276960628812) (lf 11745419427) (lf 11745419427)) (node (lf 129207314768067) (lf 828753601639006240) (lf 129207314768067) (lf 129207314768067)) (lf 64877763379250)) (node (node (lf 385041) (lf 819749694476828716) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 828759099599880230) (lf 5839167571) (lf 5839167571)) (lf 3178785)) (node (node (lf 117108525670533) (lf 1053941275965440052) (lf 117108525670533) (lf 117108525670533)) (node (lf 531458844581576726) (lf 972852292208853000) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14967062734) (lf 108863999754308) (lf 14967062734) (lf 14967062734)) (lf 10469212171)) (node (node (lf 12819112095) (lf 119859250413626) (lf 12819112095) (lf 12819112095)) (node (lf 97926681079912863791333380) (lf 828753600833699860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 999907975907491910) (lf 62129454243913) (lf 62129454243913)) (lf 94562295316504))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (node (lf 12416491657) (lf 9150621000632472748108) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260748) (lf 101165808025632) (lf 114362968260748) (lf 114362968260748)) (lf 16712130791)) (node (node (lf 1187857) (lf 8634031084182186917932) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (node (lf 14497259730) (lf 855775195645329446) (lf 14497259730) (lf 14497259730)) (lf 3350935)) (node (node (lf 100065692762246) (lf 9150666023434607001652) (lf 100065692762246) (lf 100065692762246)) (node (lf 136901614297269) (lf 1071931485487693832) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181475939) (lf 999913478834339920) (lf 7181475939) (lf 7181475939)) (lf 116557292929088)) (node (node (lf 88521290514576) (lf 1053958868151468096) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035941177349128326) (lf 720658410730946582) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131407411962059) (lf 954863182198259736))) (node (node (node (lf 9740205138888510980100) (lf 109961632350236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 936836690403262496) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 11879456905) (lf 131952938975276) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 675614717875765256) (lf 16174686353) (lf 16174686353)) (node (lf 8120901719) (lf 972878685991010346) (lf 8120901719) (lf 8120901719)) (lf 3244369)) (node (node (lf 14698143901) (lf 8486457137089800208438) (lf 14698143901) (lf 14698143901)) (node (lf 35738356211759) (lf 828755799320117260) (lf 35738356211759) (lf 35738356211759)) (node (lf 57181383442500) (lf 7969885257028256448574) (lf 57181383442500) (lf 57181383442500)) (lf 1035944471588290644)) (node (node (lf 15235080355) (lf 1117024657037197376) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 7453277321781414592534) (lf 48933166948361) (lf 48933166948361)) (lf 132507192090831) (lf 954873077803057176)))) (node (node (node (node (lf 286731) (lf 126450683002904) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 8486529204579442917448) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 891795196571336726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129386946608)) (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 1080990361923141718) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 101166076461092) (lf 132505178595529) (lf 132505178595529)) (lf 3326223)) (node (node (lf 46732801122323) (lf 9150503893848021368884) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140413874196) (lf 101164197117960) (lf 29140413874196) (lf 29140413874196)) (node (lf 1794139) (lf 8191291214212866113584) (lf 1794139) (lf 1794139)) (lf 109960223064088)) (node (node (lf 10537312397) (lf 9150485882748046737466) (lf 10537312397) (lf 10537312397)) (node (lf 15235342531) (lf 5903633724897170210836) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 108858631045188) (lf 131407143297191) (lf 131407143297191)) (lf 16107044875))) (node (node (node (lf 873787397950718084) (lf 16643981336) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503581351) (lf 1026932871938097228) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173263995074) (lf 8781397864592202580000) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1859795)) (node (node (lf 81605370723245044590002182) (lf 100067101294636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9150639028225121796196) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 101166210383910) (lf 14295916739) (lf 14295916739)) (lf 3227941)) (node (node (lf 954848892909928580) (lf 8634058110177997701172) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 7674737322161552801800) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966964382) (lf 122058139484228) (lf 14966964382) (lf 14966964382)) (lf 954862086109429812)) (node (node (lf 1826975) (lf 126456320278586) (lf 1826975) (lf 1826975)) (node (lf 56630687899719) (lf 936849887495585812) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 972891875701358672) (lf 66527500738633) (lf 66527500738633)) (lf 1116987273641295896))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (node (lf 96768164659336) (lf 9150666036628746534988) (lf 96768164659336) (lf 96768164659336)) (node (lf 13960323212) (lf 8191210140623480274976) (lf 13960323212) (lf 13960323212)) (lf 2039929)) (node (node (lf 5435957261) (lf 1116987273641639980) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 7969624018563054534664) (lf 35737416622125) (lf 35737416622125)) (node (lf 14497259668) (lf 8191246172719034187814) (lf 14497259668) (lf 14497259668)) (lf 3260741)) (node (node (lf 13745439023113) (lf 954863182198341686) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 7969669056758351577100) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 118759604682840) (lf 15772459235) (lf 15772459235)) (lf 128651921014848)) (node (node (lf 10805821584) (lf 131948912230464) (lf 10805821584) (lf 10805821584)) (node (lf 57729259987013) (lf 7674584207470803320854) (lf 57729259987013) (lf 57729259987013)) (lf 130857656139978) (lf 12214255640))) (node (node (node (lf 13490004101) (lf 8486457122796149047324) (lf 13490004101) (lf 13490004101)) (node (lf 129205167055019) (lf 9150639019429028773972) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 8781623044573571514400) (lf 13893198023) (lf 13893198023)) (lf 3350935)) (node (node (lf 14027202705) (lf 9150404814656219037748) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 720650711733633032) (lf 3959857203) (lf 3959857203)) (node (lf 5973385289) (lf 7969849217236121141290) (lf 5973385289) (lf 5973385289)) (lf 3162467)) (node (node (lf 12550660243) (lf 1026920777310191670) (lf 12550660243) (lf 12550660243)) (node (lf 105015844192430) (lf 828759097855049740) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876194) (lf 7674755366246876266558) (lf 1876194) (lf 1876194)) (lf 131948912230407)) (node (node (lf 1351717) (lf 8412634141893413404744) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 855785094336987158) (lf 57729796874249) (lf 57729796874249)) (lf 131407411994831) (lf 1117002666804314136)))) (node (node (node (node (lf 548899) (lf 14630469656) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 8855473093253559795784) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 8781587010278994346006) (lf 120410416455883) (lf 120410416455883)) (lf 16174948529)) (node (node (lf 112711552835717) (lf 9150638988642703196188) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470564) (lf 15704342614) (lf 96768634470564) (lf 96768634470564)) (node (lf 132505178546321) (lf 7969849213937586257956) (lf 132505178546321) (lf 132505178546321)) (lf 3277077)) (node (node (lf 46732801187861) (lf 8412670159695316156468) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217918116) (lf 999900281473581064) (lf 101167217918116) (lf 101167217918116)) (node (lf 14967070923) (lf 1071953475720249392) (lf 14967070923) (lf 14967070923)) (lf 136348502523928)) (node (node (lf 2214846487) (lf 8412670162993851039802) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 6125039689778361270292) (lf 46734412128323) (lf 46734412128323)) (node (lf 1071983720075411622) (lf 999917870841004100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 774704900767711256))) (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 13690912844) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 7969786161343779700768) (lf 44535388921869) (lf 44535388921869)) (lf 2023543)) (node (node (lf 1695889) (lf 11543248940) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 972878685722574886) (lf 1744981) (lf 1744981)) (lf 3162411)) (node (node (lf 954862087519248516) (lf 8855464075059188760628) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642742935) (lf 8781541966586139164680) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973352481) (lf 936857586492899398) (lf 5973352481) (lf 5973352481)) (lf 100064618348598)) (node (node (lf 1318945) (lf 1117002666804314176) (lf 1318945) (lf 1318945)) (node (lf 113812943986883) (lf 7969930269934786052116) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282196226605860044872) (lf 8781650096957661364312) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1026919677798285336))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1035944469373567060) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 999887084515262496) (lf 6376005711) (lf 6376005711)) (lf 8121024600)) (node (node (lf 3288604689) (lf 8634103141776224976940) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 8191020976244990836744) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 8191327237512327004198) (lf 52232641372183) (lf 52232641372183)) (lf 3227975)) (node (node (lf 48929945346057) (lf 7822320307239519846454) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325107) (lf 828750301761896460) (lf 12819325107) (lf 12819325107)) (node (lf 15504007363) (lf 130854232637544) (lf 15504007363) (lf 15504007363)) (lf 954873077803057159)) (node (node (lf 2885984291) (lf 1117012562409111616) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 7305658333195195957270) (lf 44535120453641) (lf 44535120453641)) (lf 1071985919098699946) (lf 116553870213144))) (node (node (node (lf 352267) (lf 116558702215196) (lf 352267) (lf 352267)) (node (lf 1053944579064430763) (lf 136353669906516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714439) (lf 828753601907441700) (lf 16040714439) (lf 16040714439)) (lf 3260681)) (node (node (lf 3422724115) (lf 1026919677798383668) (lf 3422724115) (lf 3422724115)) (node (lf 12550840499) (lf 8191075019440519381000) (lf 12550840499) (lf 12550840499)) (node (lf 8120901705) (lf 101166881472560) (lf 8120901705) (lf 8120901705)) (lf 3162479)) (node (node (lf 119857371906194) (lf 9150611981338590085174) (lf 119857371906194) (lf 119857371906194)) (node (lf 860289795624386718) (lf 891813890684928012) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876132) (lf 7969930293024530235454) (lf 1876132) (lf 1876132)) (lf 704519)) (node (node (lf 10773132750418740527108) (lf 112163608428616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119310502125705) (lf 972878684648833046) (lf 119310502125705) (lf 119310502125705)) (lf 8855513644349823500462) (lf 1080976068271767576)))) (node (node (node (node (lf 1335429) (lf 15301640216) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 128656283091016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 828752502127362080) (lf 129207314784459) (lf 129207314784459)) (lf 974899)) (node (node (lf 918828891648401540) (lf 8412526040109193527340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 96768634421388) (lf 125358956118106) (lf 96768634421388) (lf 96768634421388)) (node (lf 1080978823360118928) (lf 972867685371641892) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227927)) (node (node (lf 99516339626131) (lf 9150539922645040398388) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7969849198544423469064) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 972881985465417790) (lf 6376087639) (lf 6376087639)) (lf 1026906486007955484)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 7674566191972782178324) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 936857581124190278) (lf 62129454243941) (lf 62129454243941)) (lf 1035913683047514136))) (node (node (node (lf 4630814725) (lf 8486313007608072929308) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 9150611993433217990732) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099788) (lf 891813892027105312) (lf 43985633099788) (lf 43985633099788)) (lf 7986798679)) (node (node (lf 1433759) (lf 112161729380396) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 9150666050922397696102) (lf 11745452199) (lf 11745452199)) (node (lf 48384216547348) (lf 855775193229410342) (lf 48384216547348) (lf 48384216547348)) (lf 3244337)) (node (node (lf 84023517546404981246148614) (lf 126455917625396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 8191327221019652587528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51682952740896) (lf 1071965575314260038) (lf 51682952740896) (lf 51682952740896)) (lf 1035927978913873974)) (node (node (lf 4362346525) (lf 13690830912) (lf 4362346525) (lf 4362346525)) (node (lf 927851487757353094) (lf 828750302432985110) (lf 927851487757353094) (lf 927851487757353094)) (lf 60480320979018) (lf 1116991671687872536))) (node (node (node (lf 1630343) (lf 1116978477548437532) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 119860995244116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 7969885240535582031904) (lf 7449731147) (lf 7449731147)) (lf 136905708208312)) (node (node (lf 10805715085) (lf 9150620983040286703660) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 7010438362724686807048) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 828759099868315690) (lf 5973401685) (lf 5973401685)) (lf 3162443)) (node (node (lf 48930482233353) (lf 7822338321638029361206) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 828752500785184780) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 999903577189679166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 13422878792)) (node (node (lf 12013838499) (lf 15301640256) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 6494019608349008805910) (lf 48933703852101) (lf 48933703852101)) (lf 62129856897071) (lf 131948912050200))) (node (node (node (lf 42334217805837) (lf 10469687324) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1117012562409111638) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465229) (lf 828759099465662500) (lf 5436465229) (lf 5436465229)) (lf 3195149)) (node (node (lf 12013707411) (lf 7527172400960118521908) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 828753600028393480) (lf 12282388643) (lf 12282388643)) (node (lf 103972048106303450790821912) (lf 972878686393663536) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3252619)) (node (node (lf 1286173) (lf 128655075131446) (lf 1286173) (lf 1286173)) (node (lf 35738289045536) (lf 999900281742016524) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731273252903) (lf 8191327250706466537534) (lf 57731273252903) (lf 57731273252903)) (lf 1117012563415990362)) (node (node (lf 15369281699) (lf 8634031099575349706824) (lf 15369281699) (lf 15369281699)) (node (lf 114362699792520) (lf 7305766419586253045782) (lf 114362699792520) (lf 114362699792520)) (lf 1974385) (lf 981901273039798296))))) (node (node (node (node (node (lf 286725) (lf 14227767320) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 13422477384) (lf 15369347237) (lf 15369347237)) (node (lf 58829174317131) (lf 82470351962134) (lf 58829174317131) (lf 58829174317131)) (lf 62129789796432)) (node (node (lf 95117487743109) (lf 8634103132980131954716) (lf 95117487743109) (lf 95117487743109)) (node (lf 26391299309580) (lf 1117018059967332438) (lf 26391299309580) (lf 26391299309580)) (node (lf 101553901283135817486237712) (lf 936849888569327652) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244303)) (node (node (lf 1466515) (lf 8412634130898297126964) (lf 1466515) (lf 1466515)) (node (lf 1482805) (lf 792708305771692040) (lf 1482805) (lf 1482805)) (node (lf 136354006204616) (lf 7969885249331675054128) (lf 136354006204616) (lf 136354006204616)) (lf 85770966892568)) (node (node (lf 17594132365324) (lf 1116994970222854202) (lf 17594132365324) (lf 17594132365324)) (node (lf 5033746499) (lf 8191210129628363997196) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 1071961172301643838) (lf 131407143526567) (lf 131407143526567)) (lf 1117021359509012586))) (node (node (node (lf 1335443) (lf 15704342552) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 8855392030659290234956) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300482) (lf 7969741125347505913888) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023651)) (node (node (lf 385031) (lf 819749695953223724) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 8855473108646722584676) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 7305703377987562766374) (lf 6107603027) (lf 6107603027)) (lf 3244321)) (node (node (lf 117110136348821) (lf 1080962874132316212) (lf 117110136348821) (lf 117110136348821)) (node (lf 531454995955236886) (lf 999873890375729160) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 122610177917086) (lf 111063023042628) (lf 122610177917086) (lf 122610177917086)) (lf 11543085067)) (node (node (lf 14966595743) (lf 9150611983537613340730) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115941660810297348) (lf 855785094202769428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 8781650087062056714310) (lf 66527500755017) (lf 66527500755017)) (lf 954857684640038936))) (node (node (node (lf 11074117765) (lf 819740898383806492) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 126457528238156) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260748) (lf 1071957877122252832) (lf 114362968260748) (lf 114362968260748)) (lf 16712130743)) (node (node (lf 1140957193) (lf 9150539918246993887276) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (node (lf 118761551708308) (lf 8781505954281794551846) (lf 118761551708308) (lf 118761551708308)) (lf 3178821)) (node (node (lf 100066162565254) (lf 131953475846196) (lf 100066162565254) (lf 100066162565254)) (node (lf 16711622839) (lf 6051207673089068548108) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 114361558171728) (lf 7181492323) (lf 7181492323)) (lf 9060401216)) (node (node (lf 88521290514576) (lf 1117009263874179136) (lf 88521290514576) (lf 88521290514576)) (node (lf 1646665) (lf 6272631657866327261206) (lf 1646665) (lf 1646665)) (lf 131407411962027) (lf 100061329932312))) (node (node (node (lf 9740205143286557491204) (lf 8633995046589074866204) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102815948431523) (lf 8634112170965712289876) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 8781587015776552484896) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (node (lf 1080961229026328720) (lf 6051252706886319079432) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973401625) (lf 999900283755282474) (lf 5973401625) (lf 5973401625)) (lf 3342673)) (node (node (lf 12550643859) (lf 8634031089679745056822) (lf 12550643859) (lf 12550643859)) (node (lf 11732412989545260630046) (lf 7969759128750899150860) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57181383442468) (lf 8191246185913173721150) (lf 57181383442468) (lf 57181383442468)) (lf 1053958870097805396)) (node (node (lf 12013887651) (lf 16107044928) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 7674638250666331865110) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090799) (lf 109956934729752)))) (node (node (node (node (lf 548875) (lf 131948912230424) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 8855464086054305038408) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 8781541974282720559126) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194321)) (node (node (lf 112711552868493) (lf 8634112140179386712092) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 1117019159478976598) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178579145) (lf 1071957877390688292) (lf 132505178579145) (lf 132505178579145)) (lf 3178773)) (node (node (lf 29139004497941) (lf 112162266251316) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557064724) (lf 891813890416492552) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083914) (lf 8191327243009885143088) (lf 51683154083914) (lf 51683154083914)) (lf 116557292929048)) (node (node (lf 88521223348365) (lf 109963645616186) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 828744804740546580) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 972891874627551300) (lf 135805189808295) (lf 135805189808295)) (lf 16643981319))) (node (node (node (lf 872488965) (lf 774704902110019612) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 1035940071327055948) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398212802) (lf 7010528447911373914144) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1859763)) (node (node (lf 1187975) (lf 102266124582956) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 891813892429758502) (lf 14295916691) (lf 14295916691)) (lf 3162407)) (node (node (lf 954862087519248530) (lf 9150566944242804670516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 7969885227341442498568) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376071249) (lf 12348883012) (lf 6376071249) (lf 6376071249)) (lf 1026919680147488820)) (node (node (lf 12819095703) (lf 128655343566906) (lf 12819095703) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 972878684514615316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 999913473465630800) (lf 66528037642313) (lf 66528037642313)) (lf 11543085080))) (node (node (node (lf 73735) (lf 8412553052910864777244) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 131955086458956) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 891800691847757856) (lf 1695823) (lf 1695823)) (lf 66528373178456)) (node (node (lf 2214731785) (lf 11543429164) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 5903624711100845686792) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 8781541983078813581350) (lf 52232775721031) (lf 52232775721031)) (lf 3342661)) (node (node (lf 48929945346069) (lf 100061330014262) (lf 48929945346069) (lf 48929945346069)) (node (lf 34088820293674) (lf 675616916899020812) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789635) (lf 1071975470918910040) (lf 15369789635) (lf 15369789635)) (lf 136348502523968)) (node (node (lf 10805805200) (lf 136347495612480) (lf 10805805200) (lf 10805805200)) (node (lf 40136939708425) (lf 7969732112650693017622) (lf 40136939708425) (lf 40136939708425)) (lf 130857656139946) (lf 1116994970222805016))) (node (node (node (lf 13490069641) (lf 8634031075386093895708) (lf 13490069641) (lf 13490069641)) (node (lf 129205167022243) (lf 128657088397396) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 999887085186564128) (lf 14966972619) (lf 14966972619)) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187619) (lf 7305631303900850290696) (lf 3557187619) (lf 3557187619)) (node (lf 8120901717) (lf 8191210146121038413866) (lf 8120901717) (lf 8120901717)) (lf 3178857)) (node (node (lf 14698373279) (lf 12214517814) (lf 14698373279) (lf 14698373279)) (node (lf 105015844192414) (lf 7010555458514021908492) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369781412) (lf 7969903271426765963326) (lf 15369781412) (lf 15369781412)) (lf 131948912230411)) (node (node (lf 29140078338083) (lf 8633995070778330677320) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745161) (lf 101165136642070) (lf 57730333745161) (lf 57730333745161)) (lf 131407411994799) (lf 13422362648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953265466703896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 9150620998433449492552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509478091) (lf 8191327228716233981974) (lf 129206509478091) (lf 129206509478091)) (lf 132507124760752)) (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (node (lf 792728653582860428) (lf 16107044950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080978823360118984) (lf 8191210142822503530532) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3326229)) (node (node (lf 83417800140907063963435012) (lf 8486457135990288580660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101167217918100) (lf 101164197412872) (lf 101167217918100) (lf 101167217918100)) (node (lf 14698569931) (lf 104465953226814) (lf 14698569931) (lf 14698569931)) (lf 1105944)) (node (node (lf 4228128799) (lf 8486457139288823463994) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 828750302298767380) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108012517094375590) (lf 118754235842628) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900805692213133336))) (node (node (node (lf 1409392645) (lf 6715425576528734748700) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 9150566957436944203852) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 8781442900588476366880) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495)) (node (node (lf 1302663) (lf 9150485875051465343020) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 8855491124144743727206) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 999900283486847014) (lf 46734814781461) (lf 46734814781461)) (lf 3195179)) (node (node (lf 47832447000599) (lf 9150611980239078457396) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 7969930263337716285448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6308954192) (lf 972886383511928902) (lf 6308954192) (lf 6308954192)) (lf 900819990092513334)) (node (node (lf 35736342732825) (lf 13422362688) (lf 35736342732825) (lf 35736342732825)) (node (lf 127007083520195) (lf 8191291198819703324692) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196226605860028488) (lf 1071978764487688286) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 1035926877187244056))) (node (node (node (lf 1122439) (lf 1026906483658850332) (lf 1122439) (lf 1122439)) (node (lf 58826892337187) (lf 1117009263874195540) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449747535) (lf 87967910101024) (lf 7449747535) (lf 7449747535)) (lf 16712130777)) (node (node (lf 5436088337) (lf 9150611975841031946284) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 6051207670890045292552) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 4353854988144777773078) (lf 999890383721447462) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3260743)) (node (node (lf 18143619751945) (lf 8855337975369133785142) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325099) (lf 7010483400919983849484) (lf 12819325099) (lf 12819325099)) (node (lf 15504007331) (lf 891817184522174526) (lf 15504007331) (lf 15504007331)) (lf 954873081225707592)) (node (node (lf 2886000675) (lf 14630469696) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 7674593214670058078230) (lf 57730333745223) (lf 57730333745223)) (lf 1957999) (lf 125351036977176))) (node (node (node (lf 614411) (lf 1053928081825906716) (lf 614411) (lf 614411)) (node (lf 1053944578930204834) (lf 1035947767908483158) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040845519) (lf 7010510435711887654948) (lf 16040845519) (lf 16040845519)) (lf 3293449)) (node (node (lf 5570207763) (lf 1080962874132135988) (lf 5570207763) (lf 5570207763)) (node (lf 12148170915) (lf 720650714149552136) (lf 12148170915) (lf 12148170915)) (node (lf 5973286937) (lf 891813893100847152) (lf 5973286937) (lf 5973286937)) (lf 3285391)) (node (node (lf 119859250970780) (lf 125356540198966) (lf 119859250970780) (lf 119859250970780)) (node (lf 35738356162593) (lf 909828289194442764) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 8191291221909447508030) (lf 1892455) (lf 1892455)) (lf 1106006)) (node (node (lf 10773348927598900822020) (lf 954873077937373256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119311039013001) (lf 999900282413105174) (lf 119311039013001) (lf 119311039013001)) (lf 1080995317913600174) (lf 1117004865827602456)))) (node (node (node (node (lf 1597573) (lf 1053968763756265496) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 9150666034429723279432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 7969732118148251156512) (lf 120410416439491) (lf 120410416439491)) (lf 811091)) (node (node (lf 918828892453732493) (lf 8633886968994110799916) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (node (lf 1080978823360086160) (lf 8191327236412815376420) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3277079)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680279) (lf 8191210127429340741640) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087631) (lf 999903583229689918) (lf 6376087631) (lf 6376087631)) (lf 1053928083772227612)) (node (node (lf 6375858207) (lf 1026922976333447226) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 7969714097152671875092) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 8191327255104513048646) (lf 66527500755045) (lf 66527500755045)) (lf 1080949679992307736))) (node (node (node (lf 9463472261) (lf 8633886960198017777692) (lf 9463472261) (lf 9463472261)) (node (lf 12416508041) (lf 125358016593996) (lf 12416508041) (lf 12416508041)) (node (lf 42336164282380) (lf 936849888300892192) (lf 42336164282380) (lf 42336164282380)) (lf 7986798647)) (node (node (lf 1695903) (lf 954857684774584364) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (node (lf 46734747664404) (lf 7305766428382346068006) (lf 46734747664404) (lf 46734747664404)) (lf 3309873)) (node (node (lf 84023517546408279848181766) (lf 8855491096656953032756) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 972852293282758664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5906235424) (lf 936859785516154954) (lf 5906235424) (lf 5906235424)) (lf 12214919222)) (node (node (lf 2214797329) (lf 981901273039798336) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 7010483406417541988374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 60480320978986) (lf 12080021528))) (node (node (node (lf 1122313) (lf 10469507100) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 8486529211176512684116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 8191246169420499304480) (lf 6375989319) (lf 6375989319)) (lf 2040049)) (node (node (lf 11879456909) (lf 9150638997438796218412) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 675614715459846152) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 792726999885283370) (lf 66526426882133) (lf 66526426882133)) (lf 3195211)) (node (node (lf 396334361072549908) (lf 9150503894947532996662) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 35738356244535) (lf 7010501415318493364236) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 104460584517694) (lf 1876069) (lf 1876069)) (lf 13691314252)) (node (node (lf 15235063971) (lf 15435874368) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 7010555464011580047382) (lf 57729796874309) (lf 57729796874309)) (lf 110620845065368920025317422) (lf 136347495432216))) (node (node (node (lf 80999653353768227677749252) (lf 8412697168098940895260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 14630469718) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448841) (lf 7010555471708161441828) (lf 5436448841) (lf 5436448841)) (lf 3244301)) (node (node (lf 14161191059) (lf 7822320306140008218676) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 747672309497905160) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026697) (lf 999900284157935664) (lf 136903762026697) (lf 136903762026697)) (lf 3187075)) (node (node (lf 18143888187405) (lf 131953610063926) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362469408) (lf 101164465848332) (lf 4362469408) (lf 4362469408)) (node (lf 61029808136231) (lf 972881980096708670) (lf 61029808136231) (lf 61029808136231)) (lf 14630838362)) (node (node (lf 99517413499043) (lf 8855392028460266979400) (lf 99517413499043) (lf 99517413499043)) (node (lf 118760746303624) (lf 7674701301061115166742) (lf 118760746303624) (lf 118760746303624)) (lf 62129856913489) (lf 1026937269984591896))))) (node (node (node (node (node (lf 548869) (lf 119852807929880) (lf 548869) (lf 548869)) (node (lf 12148056197) (lf 8412697192288196706376) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 1071939182068793366) (lf 58829979623499) (lf 58829979623499)) (lf 62129789796400)) (node (node (lf 112709673787525) (lf 8855464061865049227292) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741830492172) (lf 15301640278) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912858317001) (lf 972878685588357156) (lf 114912858317001) (lf 114912858317001)) (lf 3260687)) (node (node (lf 1728659) (lf 8633995059783214399540) (lf 1728659) (lf 1728659)) (node (lf 3557179428) (lf 7969786148149640167432) (lf 3557179428) (lf 3557179428)) (node (lf 16644776136) (lf 8781541988576371720240) (lf 16644776136) (lf 16644776136)) (lf 98965106622488)) (node (node (lf 10805813397) (lf 7527172404258653405242) (lf 10805813397) (lf 10805813397)) (node (lf 13624729795) (lf 855760901994168332) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 936857579513495620) (lf 135805726941383) (lf 135805726941383)) (lf 15704580202))) (node (node (node (lf 1597587) (lf 1117024657037197336) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 9150539935839179931724) (lf 15503515811) (lf 15503515811)) (node (lf 1053955576194228418) (lf 8191102054232423186464) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 2023635)) (node (node (lf 647199) (lf 8633895976193365557292) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 9150621013826612281444) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 8781442903887011250214) (lf 6107619411) (lf 6107619411)) (lf 3277089)) (node (node (lf 117110136283269) (lf 1116991671688151092) (lf 117110136283269) (lf 117110136283269)) (node (lf 531458844581478422) (lf 74773770567688) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 14967062686) (lf 114361557975108) (lf 14967062686) (lf 14967062686)) (lf 98965106720820)) (node (node (lf 1302679) (lf 125356808634426) (lf 1302679) (lf 1302679)) (node (lf 97926681115943860034904068) (lf 101165002424340) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 8191327257303536304202) (lf 66528037642341) (lf 66528037642341)) (lf 94563771711512))) (node (node (node (lf 11074183301) (lf 8043600157037493141532) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 9150639015030982262860) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114362968260748) (lf 7674701306558673305632) (lf 114362968260748) (lf 114362968260748)) (lf 16577781943)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761551708308) (lf 1071947978161815590) (lf 118761551708308) (lf 118761551708308)) (lf 3195205)) (node (node (lf 819742003734659206) (lf 136351522422836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622837) (lf 6272568601973985820684) (lf 16711622837) (lf 16711622837)) (node (lf 106993846205060452603936802) (lf 1071971072872398928) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 125353386082368)) (node (node (lf 10805821596) (lf 14227767360) (lf 10805821596) (lf 10805821596)) (node (lf 44535120453701) (lf 6493992586751244533782) (lf 44535120453701) (lf 44535120453701)) (lf 131407411765419) (lf 1026920777309929496))) (node (node (node (lf 9740205143287027277830) (lf 9150503880653881835548) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129204227498147) (lf 9150621005030519259220) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 8191327234213792120864) (lf 14966989007) (lf 14966989007)) (lf 3260675)) (node (node (lf 11879587985) (lf 7822239241346715402292) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 828750301493461000) (lf 1466419) (lf 1466419)) (node (lf 48934106505241) (lf 1071957877793341482) (lf 48934106505241) (lf 48934106505241)) (lf 3277145)) (node (node (lf 14698127507) (lf 9150539923744552026166) (lf 14698127507) (lf 14698127507)) (node (lf 105015911309487) (lf 8191120057635816423436) (lf 105015911309487) (lf 105015911309487)) (node (lf 55531914428452) (lf 891817186803892286) (lf 55531914428452) (lf 55531914428452)) (lf 14228185172)) (node (node (lf 15235113123) (lf 16643981376) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 7969786155846221561878) (lf 57730333810761) (lf 57730333810761)) (lf 132507192058063) (lf 1026930672914726936)))) (node (node (node (node (lf 286739) (lf 136347495612440) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 9150611991234194735176) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 8781559988681230073878) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194289)) (node (node (lf 95118293049477) (lf 9150620974244193681436) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 15435874390) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 855774093717782564) (lf 114912724066449) (lf 114912724066449)) (lf 3195157)) (node (node (lf 46731190542357) (lf 954862082821095476) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 936849886690279432) (lf 99517816152213) (lf 99517816152213)) (node (lf 6308978770) (lf 999895881279586352) (lf 6308978770) (lf 6308978770)) (lf 9060401176)) (node (node (lf 87971467526284) (lf 7822338323837052616762) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235375299) (lf 7969669061156398088212) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 999913472794427460) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 16644104312))) (node (node (node (lf 1409359877) (lf 8633850931400998748188) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 1080976068271849548) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 828759099197227040) (lf 1679437) (lf 1679437)) (lf 1728691)) (node (node (lf 1302673) (lf 1026915279751872556) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 9150666049822886068324) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 909828290939273254) (lf 14698569923) (lf 14698569923)) (lf 3309863)) (node (node (lf 954862087049461892) (lf 119858847760436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 8191246156226359771144) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376071201) (lf 130854232637508) (lf 6376071201) (lf 6376071201)) (lf 1053941277911760948)) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 999900282278887444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 8781650092559614853200) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 900818886352863256))) (node (node (node (lf 188423) (lf 8633913981795782049820) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 136353133035596) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 936836688792551456) (lf 5436465227) (lf 5436465227)) (lf 8121139304)) (node (node (lf 3288473609) (lf 9150566939844758159404) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 828743704423596040) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 8191291208715307974694) (lf 52232775720983) (lf 52232775720983)) (lf 3162439)) (node (node (lf 18143619768329) (lf 12214337590) (lf 18143619768329) (lf 18143619768329)) (node (lf 4161232946) (lf 6051252709085342334988) (lf 4161232946) (lf 4161232946)) (node (lf 15369789603) (lf 122058139566174) (lf 15369789603) (lf 15369789603)) (lf 1105984)) (node (node (lf 1335331) (lf 704576) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 6494001593950499291158) (lf 48933703852103) (lf 48933703852103)) (lf 130857655943338) (lf 12482723864))) (node (node (node (lf 900799099506311300) (lf 8855392004271011168284) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837765199746654370) (lf 9150666041026793046100) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040714443) (lf 8781650066171335786528) (lf 16040714443) (lf 16040714443)) (lf 3211529)) (node (node (lf 1204243) (lf 8412553066105004310580) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 7674566185375712411656) (lf 3959873587) (lf 3959873587)) (node (lf 5973385241) (lf 855777394668585002) (lf 5973385241) (lf 5973385241)) (lf 3309929)) (node (node (lf 14698373267) (lf 9150566945342316298294) (lf 14698373267) (lf 14698373267)) (node (lf 105015844126878) (lf 792710507210866700) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369781412) (lf 8191264200311683235902) (lf 15369781412) (lf 15369781412)) (lf 136347495612423)) (node (node (lf 55528894275619) (lf 8855355999663247949896) (lf 55528894275619) (lf 55528894275619)) (node (lf 119311039013063) (lf 891813891356016662) (lf 119311039013063) (lf 119311039013063)) (lf 1080995317913796814) (lf 954875276826345496)))) (node (node (node (node (lf 1106053) (lf 1080989262411497496) (lf 1106053) (lf 1106053)) (node (lf 30239724199971) (lf 126457259802696) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 972859989864153110) (lf 120410282221763) (lf 120410282221763)) (lf 974947)) (node (node (lf 774704907479523460) (lf 9150666010240467468316) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96768634470540) (lf 16643981398) (lf 96768634470540) (lf 96768634470540)) (node (lf 941365585509941392) (lf 855774096133701668) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162391)) (node (node (lf 83418980732527781374738436) (lf 8634031088580233429044) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517749035156) (lf 1071957875511640072) (lf 99517749035156) (lf 99517749035156)) (node (lf 122060489244874) (lf 891817192172601406) (lf 122060489244874) (lf 122060489244874)) (lf 810733703893778460)) (node (node (lf 6375612447) (lf 8634031091878768312378) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 7010483405318030360596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720617126) (lf 7969930297422576746566) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 954848888546885656))) (node (node (node (lf 4630618117) (lf 7379508363183486566428) (lf 4630618117) (lf 4630618117)) (node (lf 11208532105) (lf 119860458373196) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 855785095008075808) (lf 44535388872717) (lf 44535388872717)) (lf 8121147479)) (node (node (lf 1433735) (lf 109962706092076) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 9150639029324633423974) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 101166210678822) (lf 48933972254741) (lf 48933972254741)) (lf 3244331)) (node (node (lf 84022336846697872777953286) (lf 125356405981236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 8191291192222633558024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6308954144) (lf 999907981276201030) (lf 6308954144) (lf 6308954144)) (lf 100064618528822)) (node (node (lf 2214830105) (lf 954875276826345536) (lf 2214830105) (lf 2214830105)) (node (lf 127007486189767) (lf 8191327227616722354196) (lf 127007486189767) (lf 127007486189767)) (lf 1925227) (lf 1053941275965161496))) (node (node (node (lf 1237127) (lf 1035913683047809052) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 14227783764) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1071944679626932256) (lf 5302214727) (lf 5302214727)) (lf 16712130745)) (node (node (lf 5436219409) (lf 125355869110316) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 6493929528659879837704) (lf 11879702701) (lf 11879702701)) (node (lf 4353827965996922093590) (lf 8781650069469870669862) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3293511)) (node (node (lf 48930482233365) (lf 9150485880549023481910) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550824107) (lf 7969714092754625363980) (lf 12550824107) (lf 12550824107)) (node (lf 15772442819) (lf 936853181466968126) (lf 15772442819) (lf 15772442819)) (lf 109960223178824)) (node (node (lf 11208532131) (lf 1053967664244621376) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 8191102048734865047574) (lf 48933166964745) (lf 48933166964745)) (lf 62129856929895) (lf 126450682822680))) (node (node (node (lf 1155085) (lf 1080949679992782876) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 1053962166686400598) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092566125297862) (lf 828755800930730020) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326217)) (node (node (lf 10134659219) (lf 1116991671687970868) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 828752500516749320) (lf 12148170899) (lf 12148170899)) (node (lf 8120901657) (lf 909828291610361904) (lf 8120901657) (lf 8120901657)) (lf 3309935)) (node (node (lf 119859250954386) (lf 8634112154473037873206) (lf 119859250954386) (lf 119859250954386)) (node (lf 4362584112) (lf 936849886958714892) (lf 4362584112) (lf 4362584112)) (node (lf 61029942616135) (lf 936853183077679166) (lf 61029942616135) (lf 61029942616135)) (lf 704523)) (node (node (lf 11611185315) (lf 8043735289215570313288) (lf 11611185315) (lf 11611185315)) (node (lf 118761216090310) (lf 101165136936982) (lf 118761216090310) (lf 118761216090310)) (lf 1080995317645164718) (lf 13690830872)))) (node (node (node (node (lf 1204359) (lf 1117019159478976536) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 131954818023496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509461699) (lf 8191093047033168429088) (lf 129206509461699) (lf 129206509461699)) (lf 811059)) (node (node (lf 918828892453707908) (lf 9150395803058917769260) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 128657491050586) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823225868432) (lf 6494019617145101828134) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3293463)) (node (node (lf 117110136283283) (lf 981883680853770292) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 891787497708224520) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087583) (lf 104465953521726) (lf 6376087583) (lf 6376087583)) (lf 1116978478555529244)) (node (node (lf 1319071) (lf 1116994970223034426) (lf 1319071) (lf 1319071)) (node (lf 55531042021381) (lf 8191075026037589147668) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273498697) (lf 972886378143219782) (lf 57731273498697) (lf 57731273498697)) (lf 1116978477548142616))) (node (node (node (lf 10000343173) (lf 8855247889082935050268) (lf 10000343173) (lf 10000343173)) (node (lf 12416589989) (lf 8634112166567665778764) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082829) (lf 972878685319921696) (lf 114912724082829) (lf 114912724082829)) (lf 7986667575)) (node (node (lf 1695919) (lf 8412670155297269645356) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (node (lf 48384216432660) (lf 7969849215037097885734) (lf 48384216432660) (lf 48384216432660)) (lf 3326257)) (node (node (lf 84023517546408279781031942) (lf 9150639001836842729524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 8781623031379431981064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 972888582535184458) (lf 1859683) (lf 1859683)) (lf 12482723851)) (node (node (lf 4362346521) (lf 1026937269984591936) (lf 4362346521) (lf 4362346521)) (node (lf 1035937878814244998) (lf 7969714098252183502870) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 60480320782378) (lf 100059853537304))) (node (node (node (lf 9739988966106397196292) (lf 7822320292945868685340) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218878664867) (lf 8634103163766457532500) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 891800694129475616) (lf 7449731143) (lf 7449731143)) (lf 2031856)) (node (node (lf 14026940557) (lf 128654404042796) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 7969669054559328321544) (lf 16174686381) (lf 16174686381)) (node (lf 48934106603545) (lf 891813892698193962) (lf 48934106603545) (lf 48934106603545)) (lf 3178833)) (node (node (lf 396334361072533512) (lf 112162400469046) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 35738356244527) (lf 738667311682322444) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731139264549) (lf 1071961172301348926) (lf 57731139264549) (lf 57731139264549)) (lf 13690830859)) (node (node (lf 11476983971) (lf 1117021358502264896) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 792716002353086486) (lf 44535120437257) (lf 44535120437257)) (lf 13503521126143666798638) (lf 524312))) (node (node (node (lf 81000833945388945089052676) (lf 8634058096983858167836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1035953265466703958) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 792723701350400036) (lf 7583965261) (lf 7583965261)) (lf 3326221)) (node (node (lf 1237139) (lf 8855337974269622157364) (lf 1237139) (lf 1237139)) (node (lf 12550824099) (lf 7305658325498614562824) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204616) (lf 101166881767472) (lf 136354006204616) (lf 136354006204616)) (lf 3219847)) (node (node (lf 2147721236) (lf 136351656640566) (lf 2147721236) (lf 2147721236)) (node (lf 1597507) (lf 1071957875780075532) (lf 1597507) (lf 1597507)) (node (lf 4058752127208773959718) (lf 8781623061066245931070) (lf 4058752127208773959718) (lf 4058752127208773959718)) (lf 14630469643)) (node (node (lf 125906229436579) (lf 9150539933640156676168) (lf 125906229436579) (lf 125906229436579)) (node (lf 972891882211819656) (lf 7969849206241004863510) (lf 972891882211819656) (lf 972891882211819656)) (lf 62129856913457) (lf 1035944469373550616))))))
set_option maxRecDepth 524288 in
private def p27198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb41ef84371d7b018475dce5d00fd3ae60d781469d6f0ae430782e49d6b152c2b54eb38c220b92739c0571ce53ac62a085669d5f0aac7234e6f856e06c47374de78362379a756c12b026603ec1894eab8bee17d42a885d09d530e041d64ea78bc60302743c1ad00ae3a1a752c141004e0eea751c4751d21379e1628de69d4311c41e04e9f8d2219f274ec5510b293a6e21b807e9d3311941dd401582721a7400a4e97816202bc1b7434f85de0d3a09fc4d3027d3a5608d81f900553a4e25b81169d230b142fb4e8f83621492746c5d10a96156410a4e8b835a0512744c1dd042939de33880629ce30e041d74e6988ca0f0a732c02502020c5410a4e6386b60de2721c2c506e1390617483068d6f068c0e541f383e61aac35b4e3981d2125a713c0f702810cf61e28506866b0cd4314833c844308846face43075d1bfe0288e268cc7014c33146fd832638e237dc0751cc51be60c98e768def016c73846f583263992379c1931c811bc60388e688ddf0fa46fa4063809a018a02fc04d00bd0196026806480c30134030421b80a2086a040c0710101020e038808284b701cc12d43af80a60eba03ec07100f9103603a840c875b014c1d643b180a60ec210fc051043d08860288220827f013c09f4139809e04e209dc04f027504f6027813c826f013c09b440b80ea102a03fc07100fd0976039825c881f01d420746ab8df61aaa348c6fb0d21190637e86408a8f1bf42a346b98dfa1ae2330c6fd0cc11bae37e86f28db71bf436d46c38d861bc2372c6c30dc91b3636186cc8dd31ba437b46e78dd21bba363c6f50dcd1a9e37a86a68ccb1bfc33246a98dfe1b1a333c6ff0d51190637c86408a8f1bac2a340158cce0052332c6650029198633080148d4b033402686a483ab01440ea4dff808e37fa6e9c05b1ba5371e02c8dc68463016411843bd80b60ef20a3c057028d01be02a806e8283015c0a043bf80b60efa1e0c05b078137ae1c38dea9b7301646dc4e87858a3932742c63d0c451a96352805e9d07155c0154e8181ee050e02b8142828b015c0a242d18546034c1ba82d09cff015c0d081448787016c1e14e7d834a14aa73dc1a5039602cc2954e79891a110273bc0f1029204da73ac2eb0c4539ce0d080c085ab0afc2fc40ab8156180416a421d80a20872738c0eb08ca0302737c0eb08ce0302736c2db01811a4e37a869283830dd40e042a78d9e19b20e1c17b0385075615381d48dbb1bfc36e4e3d85660302369c2e10181071607381c48d0b02ac71e81388d0302ac34086850dfa1bec33686d300c2001c1d6469f863e1a7a735c63f0c4539a601680809ccf02ac34086fd0cda018a732c04d029e04e2731c5b9081d1ae634080aa85ab1ae416a4e279c4e0872033c04d00cd39060a780cd05421a7a718c04d1c6d1abe026803307ca018234fc04d0d3e1ba4357821b001e0014718469f809a19d434f8e409c6700540558e330cc9398605f849c9cbf015c0d781408d931bec36446d98d861b62341c68301551a9635281c09cbb19c433e4e5b894e146c2874e598352395e15b836e84b301cc12c4e558dca1b0c33f46898d1202aa729c2eb06110dce0d483729ca316743274e4f85d60d3a726c4690181392e23a85288cd703643354e4985d60c1a359c6fd0d651a9635286718df619c271dc0e90395388e01f8df28cf71bfc33d46b59c460b4a356c6ff0d691a2e055807f0d021bf433c466b807a025a334c6d9015619ac34546638d5a1abc33186690cda1b5c71d4e478d0a02aa71dce3b00c5391637d86d29c871abc37486d69353095c4d44e4180be000c09b4e3f88c60302343c68701551a6e37d869a9c7b1a6c37d86848d0f1a1c34e81368d7b19a435e4e3b800e0eba34bc6fd0d2d38e60278031019a053c71bc05f06db02ac1b6866c9c5b38b43564e358dfa1ab2367c6fd0d9d38ce37f86829c6304dc02f8e2f8d2e38b637e866c8d1f1bfc3474e2b8cd21aba714c5430b75389e35780ab0cd21a220eac1d50435389607f81789c4702ac35cc6b906db1bf4340436b86da02ec1b54e21817a0dba0f1c1e103c618c270fcc0d17a615e46054e1d8116112a70dc6350b4a193270cc2c906ed385e0df87a89c2b0bc418a4e1383620dbc05f852a9c2307740154e0f837e0de2706c1bb06f1382e09a83229c1318c4703c025004e156a26ac63f09ca04d426a4e05857a09ba701c2bb04e1127e20d8440892b1254059849e9a07128c25c4b8997120a046814e0188e237926ffc30f01f604a26eac3871ba937f62358387085937ee07b81289bf337e459a83d1165937e66fa8b3907aa2caa360c6fd0d8137de05980bd038937d61f383cf16610eee02d83ba9be70154070806e9be31b5434ec6f50d3937be17983129bdb02e401541dd83b607743184deb80b611ac1dd4de988da10b26f3c475018137960d285249bc7190c32d4de181c206840e24ddf81ee04aa0e6c0ad016a07220e3c1cd015e071a6eec4670939376e05d81c89bb3039c1724dd7857217da6eac46b0849149e10485728a47149c05e85229ba711941f883ba9ba3084c0ff802a9b9f13dc3284dcd880e14326e5c1df04dd372620385109b8f162c6dc4dc58c6e13a43284dc3820e05ca6e0c6390ca136fe25584ad005536f6328861b060d36ee177835d069936e60ef82bb046136de28d84a70a19) (q (ReplayFast.packedGroup 6 0x72c5e0872b00b601541fe4ccb9dca134439d8fef02a61da41a2805b016a016466580b70e120c7c1b88d649fdf016c02b805516762b842688b2e9dcb3b943a2870f1f4702d40568055037e072c5794ee58e8a3b9438780b5015a015c0df81cb17813b9639d8745016a02b40e5870f037e054c63347698e76369402b805b00b2352469b8bf5196a134432d86430ed215ec6a74da5817202d42954bd7816a02b402b8bd71b4a054c0ad81cb177536965eb80b5015a015c5f9814f039630fa5ebc0b5015a072c5eb805700aa3666588815115b11cee05c80b50a561cea667cb91199e2b3c02b805519af052456c4ccf80ae2e445ebc05515cd2e465c8814f02aa2e325c8cb9502962eea39dc6590e7602e40568d431603197424e4ad3829e310239dc715017202d405684fd0a561cec56981cb199d2b4e05a80b90a56007c00b8ad3025e0d0c5804ad380ae01545c88ae102922b4a5c8c0571b4a05545c84b01816a02e42958b01016e015c00f801706e21ccc66b8da502aa2f5c5c84cd780ae0154570831f1639333e02b805515e636945e0473b99ae1c5405a80b90a562c0402d805900aa1d04772873b199e3664308824e9b6b2c4c5fa814b175d1cee05a80b90a56015c39d4cd78e2a02d405c852b00ae335c32c87411dca1cee39d8fa30ed1369605a80ad003e005c0a5814f03962e7c5ebc347025d2c0605a80ad00b2015c02a8b0117ae053c0e58c2699af02e405b805b00b215d42fb8cd59b323354665857719ad36666cc8da30af236926ccc57b0afa36d2667c05b00b236b46cc857b199d3b9605c80b700b6016432185950b2e19747724741816e02d402c8057066a191419d82f906dd1cce0df87328e571c2c0df87408e0b1cac3824fed80b6015c02a8bef161a053c61d420f841e3cce79983129fd7016402b82f106753fa602d80591fcf15242ca4fe58c763d227f1c1111e95001e33986d507a60eb400380608b93171c2e4858e8dff0a8437f46638cc608727f0c62b0c5e07a27efc1a702813f761c083c907593f6e0e88fd9855e087273bce770dc53f5e01e80d900dd3f5600e8023005236fc26343bd88e60ef27e9c0bd0166072a7e8c0b3016217e27e7c0db0312025a386c38f0c61170e23785c3071e109a383c141067d1c16382870d02261c1a395c72b0e2e044438c472b821e04343954fcd80f606127e5c6350c9939a61fe8e6908013f2627e84c29f8f0e6c7e2c5430ac53f0e30e84b50acd3f0620d84489f7f15242b54fbd882a111a7ddc2f7023e0c5a7dcc5d70a8a16ea7dbc095052d3ed657d8cab079a32b27d9cca1195e16e465c4fb184020c627d7c4f30ca13eb628c85389f57043c7c94fa98c7a15143114fa785022d8a7d2c3851c653e8e09a8bf49f4311fc29a4f9f841215b27cec2e918f93e6e174830898fb04341844b6d84fe09ec5b64b5d96ba09f463e4f998a8615927cbc4ed1e453e562778f889c1718fc7054f938946137c25d4f91880e17027c7c4a509de044425d4f8d83d639227c5c4ed1b813e2625284ba9f0f38bc09b4f8584ae0d320f2c1e503ce18c27c1c52b015e126a7c0c0eb09353dfe02881d10cc13df603a84590d712b2606480d31591364e6c9852d0a66314a6c9cd930a6231427bdc0dd051a026a7bcc0e71eef068c0604f7581ce06940604f7388e60f027b8c2b305163dbe0ec826e9edb01040374a138b56169c5094a0d8b4216942ce8a0c9ed712942874f698a86159a775c2cf06ed0c9e77583ac86430c8430d83269ecf011c0974f658b1608c27b1c5b908192f6611c8bd89cbb397403e4e9380723a4a7b0c2bd01813d7e067805e9ebb19943374685809e1a1212cc1d304fe09627adc5530c8e18c27acc0b3016217d27abc08d052d3d5614f81d304f6096a7a9c45f0aee0eba7a8c1a702893cee2358f3a9e9f037404d4f4d812a063a7a5c4a309b612ea7a4c5410c453d1e2a085649e8b0804189413381f205c2096c133003204b27a1cf2b09853d0625484c29e7f11d42fb4f3d81be126a79dc38707793ce604a829a9e6f187c2b34f3581be026a799c62d0ae13cc625484c49e5f12a4264428580e201cc1424f19812a3c62796c4ed0ca13cae315856a9e53137425d4f278836145a792c62106a13c8e25d86190ca13c860df853c9e3f048c2644f1d8a9e15340154f1b8c6e138c3284f19831e112c0d984790a793c5e25485168da70b643694f158c6e1942789c4d90ca13c460928316850b0b3c14241838226060a787c20906253c3613485cc9e17152c2b64f0984d20d62783c2eb06a13c160ec82709e0718cc3284f0188fe10ea77fc071030306ec0c04efd8a861702715c4a50a210dce15e835506e5002e02886d71c8a38ac723800b04393bee03a845b0d713be606d80c09def19ec3684ef5875e3bce15380629de305f403e4eef8aa2172a776c033079a0ebc775c2a700c13ba601e80989dcf069c07f81709dcb15442fa4ee3820a0bcc0b84ee18c620774015854d04293b7e1ba81950d493b760658037086e020276dc17102ea041c28b4ed9835a050276bc1b10a553a762fb8e9d0be93a0e2ac8e829dab119c2954ed38a16148a768c02701f603f41e185838b06161c3184ecf81ce072a766c0bb03953b2e15b82e49d930e2c1c486309d8f00640a04ec588ca0ef2761c2f106253b061f9806e9d7f) (ReplayFast.packedGroup 6 0x265a489c9131dfa245a5dbc28f0ae6313a5d9cb9d176614c45db4c4f80ee40ac627502f897640b63108308909f3c1c427502b84a6100c81381831e0e213c77e884ca04f094c201826102da030481381831dfa1c6a814c2a301ae1ad2813c1830e39364e15f85f4989f01dc47c818110852e6e26c8b9b0a5a14cc6c984b7173d2e6e5cd8d8f0a5e313a477c94106a3170430f854306a223ba5dacdc111d91cbe27584ed12011cb63968efd0e5d2e6e25b8bb50a5e2e6a812c4ed09de1eea7fbc1bb0a793a560cf81c89ccb081c74a4b6d81ee3992582c59d1609001e068800696bb2db45ae4f8388ce3e0a768c4731da137e623c8df899bf0f6466f47839fee1e0a509c59d14253a6e0658e9a9ef30adc7bc4ef1806a3bc275fc0cb1d7d1bee22d86fa9cbb113c72e4529835614a23a4c1ab0e911c0601a8700a04706840a04fdf81fe3f7a564c0cf159140862cd8f469ecb0b0c7b246f9809e1be2378c0c50de1407e17983589b970aec6e55013a026026280ec0450429406e7978428a033091430a40058afa001280bc61d0a214056809809b013e02cc0b48428a02700740218f2f0855404623a82bf0181403e2a285c0a01b07c4143468185f20cda006c5a70ca500063408001001a0c9a717c62d0b29198e7178060813b037c04e4005800a198a747c4751d1d402e16b8214a0130e747b450079b7a210a802c63b0c6e2afa801c8170fe60e744004a3f9e8e15942a18a3e9fe316a42d185ad154d37e61e987109487285c2eb8a1a8a7714ec6fc46ef8a762ce43778b3c8a773fc429d4a1594ce0e745214a0d8b3616a42d38a149417283c5068a0a981700b46054ff387ea3f5a7ecc1d1055a086a774c0d91dd13e8e0d581329ebf15540154e5d870610c42054e0383be380a605c0c51cba017a5a1c03b07ba15841d1452988da144c2944b418aae10642e545f1805e3d7a0ebc1d7046117be2f780bf0be12cce1348292960b18d43274b0385d2188a57fc57d1fb12bf60c4809895bb129425c47498a2605ca3a2c19b09a604e209bc19b026d1cee167837c8e232d041ef83e51b351a7e0cc869e8e0305f4063807e8dff10d403f433d806a031c3a242a18c561322005c3c5017202b419e873b1fe61274005805500b63e8c5768b3100b22bfc3068b330af2016c02c874880170f1405c80ad093a016402b805508ba1c0457e8add164e3e8c0cd84d315d6002c582861118162d0a005c57b0542034c00583b1001a004c37f4701878a117405c80ad093a016402b805507020f2c57184d31f46066c57a8b030c1a016c02c80550b262d0c02582af0afa1c4438083b11c8a06f47234ff38e763fca577caeb15de0f1c5764ff380b601548018ff3163d400e66f8b27078e2ce27f9cb2b07ba2cc266fc3d11fe51cee1e2873b00b6337c32c850696832d046c3500184ae36ea7ffc51b0ee93ff624e8ffb8cba14221ebc3d7161a0f8c69143d787ae0f24585473b8e763fdc02d87828e770f1439d805b00aa2cb27fcc3d507c22c7a3c1c7831b120fb46c5478387c61e0a7fbc3cd07b20f5c6ca4ff583e20c327f8c3d707b20f4c6d54e9f96620f245934b2d965a2c8c1e58b3c96830fac6c54b3f989a0f4c627478387ca367a2cbc61b061114ee29d83e907d6367a29dcd9707da366a19ece9f0e121e0c1e2805b00aa0cf42838b2c867b1c245a08783067a14ec59f8c0b1fe215f42cb4c0b8baa016c02c85770e93164c38881bf0e912cfe1e280b9015a015459f849d18152cfe1e287090a0e2cfa7f9c3cb16412d0e5a183cb16512cfe02a8b350c1a2cfa7f8c05900aa2c0a2cbc5d50e12016c02c85930b2d3fbe2a4856c98172c841e58b388d3f0ab434f47838f06015c60583cd180a3e8c7f78c549817016c02b8c0b1f46317c7f7c14f0e291e0e1e2870907da0f6428380b9016a016c2958d9c8b2f194c3c145938b2e18942c94fa3816a02b40e54ef5805a38da74fc709168136965f6814f1871337e66f83e5079a34e266fcd2307b234b25e0c613049d2b8666f827d19e91d160be8744867b2b841f583e9067a0f14384805b0a0e367a570c70915c22d0627984e10ee12b8602d833d00aa2cb41e28ae0965f02542254ae18e12141a19ec70900aa0f441e983cf067a2cf23abc38508151d1603f8e9f022d1cce1a287408e131ccc38a8709029e1d5c395c4d90a6d1c2659780b5015a072c384847900b601543a283fb0e551d1605c80b500ae14ac5e040058026001477a4733816a02e402b80550e6614ac57047338e2a1ccc09a87451b4a3e8a399c0b5015a072c05c80550e6614ac5794733965e02d4056871503961d5c00f80170e561ccc27e8ccb025e0d145a04b2f816a1c2405c852b165d3bb61748fa89dcb00cc0308da38746333e354866e97af15042b14b4180ae01546674b2f80b601545a08da307d62cba5a0c3d307a22d023abceed0e121d5c6d2805b00aa2cec1e98d9c8eaf1c2423c8ee51dda02d405680570e162f5c1a281cb0e561cd45df81350ead3bb638484790e763b9602d805507fd332e32283431fd530261c08eec8e1336943844769979a2be40a78c1c8e771cec27284f50ead1cee38584e10e1d1c2639d80591812334c02b8c151dca3fbc3b480b7016a02b40e58c67029e0d14384831f06e235ea604c73b1dca332c7f7805700b630241eb80b5015a))) (q (q (ReplayFast.packedGroup 6 0x7dc0154f578da63d5c0604a77871a041c6f6842c935b118c26184ab095210b22ccc6490c61097e12f85070b312136231849c84bf097c80b884d091a42022ccd09104be405c42682bb1bfa094c2018a770942189c3158599209a26b44a04a7784be405c53b908502521312848c25f202e213426184ab085a1224840501784be405c78c908504ca42245978463085a0e3c6df908f0cbe19541ab8630a11f19742468506a11b0474015508b8c7225b2844cdbf0985421e32283450cb5421600e8093210710b4231844aa103112c14686148ddf11bc377471d8e3a215283fc4f320fb13dc3f35049817a0dc281ec46f0c29405e132825f1e3240f46df825f207a3c641299049202e0d4282cca871b6e2a6a824c265099203e4489802aa07b006400e8bb782e602f4216425f8952105c2098bb720b240f404a816702c63c7c82481d904be0a6c06080eb165d40f62548bb7207a41ee82980f9099141de2718dc0976f104c20b816902de41dc5db507980161d6a83bc4a9002e414a834c00b0eb14176084817ea0a704a42644bb782de09942548bb70056023422584c901d6414a823ca1f157a167c5584a77804a009c13b80bf085929660d4836e935b26b45568ab915260bac7f2435194ee2a7a000c3510002411c52c8253202f100c5cb9016a0a3123c0604f198046414252cd06914b229de201905c94b3296453b8f19021240ba53bc4db14ed41d62718a50a0e7136c54250718cba2b12310c621060d41be16f829aa0db08b42c9506b804e00740975069a08e1cb2828c0b90859411e597898388c6260a50cc38f08591cb6129840317310d46000872d04a6100c1a88b9704a6100c50c901694f3128c53c50179dfa2a6a1a8c72d06a2094c78389ac909b11bc15f884c972f405c2e0435180021cb41a88a1990d209dc05f8983885a244e1c7856a90d3079c823435184a6100c48983511c5624aa426c277005210b2396c72d1432094c201884d14e229b47df9050909b21340008b971432094c201898310d12136201872d143225044a28fbf1099419e0d380ff02e54196074849ca087146c29b4a19972e0004129840314312b3623785f490eb137443a4a199732419450c8acd1dfa222a566c113159a410a832c86914d9416e77e85c11112185c7964f8b8b2e193a41acf8b10692e5e82d84630ec22e5a831cdb71529409e2a4902a972f094c201844b00ee418c5cb90271431418e4a08a6d13c2225408990618376061282fc5410b36158a82ecdb71525416e000872d1bfa094c201842d1b260e3c82d856b2056413282dc941112a29b482bd04b152540d6127828b049940ae321858e9eb733e4617853119f93ca608981110f41367627790348e5b27443964b9f9b6e295a4e8c46f09121bbe16f86148a7714ec377487f95462afc5108a970756146c6ce487d925e36dc4944869953e12948154747837614da396c2df000221a414d872d040a1d1a436c4a31e511d1e12984030cba21b477e844b08f2123453187471fee21f2436c253080621b477e89be90db3bf471589d08e5b100c2258479091a197453689e10e5a3fdc43f4869800210b41ab838f071a094c2018077051e10fc2b8905710da3bf44ed8b9f030221a25cfc18310fb38ac43e486d8cba27845cf818110d92e7e5cf861490ff38ac43f4b9f85aa3d6c5cf505784a62e62000c00102d2104c20b816702c6025482b829b20b20b7471e5059804202dc13b505783b2080c8245055802e04ba829c047053541462df904f8bae29a2826cefd15622aa42eb85be8c9b193431b8928a0572254089902aa097044c7a5504984ee02dc0154f9782263e5a823c1d90ad9411626e8f14a0873bf45594f2982263ca2815ca931e522b12813cefd204e3d2c089888aa04f3bf45434bb382263e6a5cfcac51f1625ea5ccc941172f3bf449b4b93891a0fea5c5c61d0971270e0cf80c0932f07ac1864001938600024c1c56b0a7e1702477c113061900063b08000909b3ee449d40018002100c426484f943229b2426c253132e094c477884f04a63bf4426811313052b362768bb30975260e129817f0e35213e4278113109e05fc4c1472980161ca2000c0010ec308142b9400184ca05bc2258413082e094c20180010ec2410a50ccefd14c50006132816f0896104c20b904500021274056902a8e8f13ac2768a0e8e5b13ac2768a188e373bf44ed400188961cb41aa84790826094c20183c5091e2edc00b903b0002409a025c4ed09b61dc2000c05b00b2015c02a804b1d2a1c6c3a3811303763fdc5c58b9f17262e5c5cc8acd09de136c0cd82ad08ba0314000504588f2104c1298403091a124432e8bb7206e1c6c7fb87468e5b09940b7844b0826105c12984030e5a410e5db902ba05600aa4cbc913132e3bf47838992a08308142b64bb38c3a1702426cf0710991c760db87d48e371c6c77e871c8eab002c3aa47618eca3bf43b047058e0a2eca81fc4810a791d2e089817f837605fa3a3c7471dfa1d2a15dc1df057609da4c1cf07130540f600d801904ee02ec0b8503b81f204c281cc1bb13c540de27584ed09b6280a81ac4eb09b61f92819c113097d40c627187f8a05703ac101829a989f0b7414d49c3882602344e14bb784c205b406049c3851e01dc5db857304a6100c4e18efd10d206044df49c390da06044e149979e0e) (ReplayFast.packedGroup 6 0x11bc2158489120a100c7d78e2b15453ebe27684031c562a7431a86509f2f090430a4017872e13ac56e40018002016c20180171c562a8c54d88d11d0b13b4728c1f11b79005e715892e8003016c00080168ddf123459740178dde10a2000c01700022e6270cc51b150d2e6616f8fb697270e7425e487d84e20d6243ac1f11f3120e66db8a96906b21f40b9443b821e1ef2144c6290c5a163a12cc289087621d42dd42118dce1b5a0c1c2e91d09016e0c1805b02d221ca03cc5d50c29016e32e8183138e01e412c8183042205bc02d8403107220d2548c3070c3e0b9c2e085bb04a617541ac861512630d6c70c483994da231c5398a01037613cc7d7861706fa170413d8dbc906b060c48e42598806084403c8183123a29b44638a6303e23e6471485d504b2197453942598b56280424686152122271a0c1c65d042201e40c1816902de016c12c8863113213ac5cc8fef03d6401a02dc16900b51d6617c874b8c8e0cea12cc25902261d2c7a589ce8e971d2c12cc2590cba251a12ccf97042201e40b7818302f6016c48184ed1c363efc49d405b891a112c2b5866b0c5a2e4c02d82588c33191c5484259889615ac2b9862b0c4a011477041838c3241c430c818300f208443ac8169106a24c40f882588e3f04443ca42598826100c32e871f1dfa38a412985d51c823da40b6884907360be4430825906b120d632e88408eb319745594619830618644a0818300f2104c201875902d220d23acc8390a860be42e08e2904a61754796816910fa0d6441b871704b30d9c24680c105c618520c1c2111ca2060c7cb82590eb207c447747598cba237212cc65d1555060e10880791ca242643ac909b0226197412c81f103063da4185807707360ba4225848d12ad426e3ac81131f3619744b947598826100c84d8efd04a60be4089865d04b221f41ac81f106ce060c7b480770736112c24684910eb2030284dc1130cba3d2c542509984223e5c728ce5112813f1e0d9837c9ca3394432e8fc69cdb0b8c7364fc7928e13b45da4f2d8b563f1a728c8f9080624dc77e82f904a60d641ad88a10376060413e837a926b18f4728488d83e2229203cc16900f221cc03c82111452231c03d8181138d2216022809e90eb175423c886585921852417c6150b2608ec1fd407982d222041088079108624d4432882f1e5a2214489842708c611bc482865d111a224c31a865d112621d43284f2d83e20e74796865d11253cb62b3861d10ea12e249ac16900f2220449a8913084e118c23789050cba22645ccc8910c6a3cb249ac21102d201e442186191262100c49a81f30cba222249ac65d10cd24c632e8830913b07c4720443d896e3da20f9c39d1dfa10f413f900880f3084403c81f30cba3e5c523893511b91c361c6870c83e72204201889d03e624c249ac07b030524167f7889b8b2608cc30a407980f208447cb889b022619740c1807b02fe26e244dc11304b319740bf88b080f3084403c8881114207ce0b78403121a1cc403d843d08760e5c23c890307f615ac2b980410c5618b43128ee080f301e4108840303e609641ce843d00f6197444f42598cba242a0f9c65d126901e6108840317320d2c44d890d073a38a4155843d201201ec03c81d303e6096244dc8f3120a226c84bc07b030118660b484ed0c3120e60b48838926322744988907073a01ec21e4b999f2e2e6284ac0450131084632e82108e5b0ba4839421182d21cb4439872d042224744e390938eca0b9c18381eb05264246164908583760df282bc2df0525403e16482929f9716747e54a91845a1652396c211039a1cb241ec1eb0ae5073616f81cc8ecb06ec1ac835b03020dec03b82c9052d1d0e089884e8e5b1d0c0b4872d0eca2aac548893e8ecb13b43b2861910791d967cb89408e5b08443a1816908061cb480788890eca219a807d00f13b21d944dc500f8e9624d44858765873a10f43b28f688e5b13b43a181690e5a3e5c30cc6510c32194c6de84b90ac2222a791c637139d1d960f5807705311d8e16f81eb05251cb6276890d126e2e6c494421184ca1cb4791825302de3efc3b1876504211d8e201900f0ec60842791cf23128205a482b8894842315ac2b9838f042200aa839c1eb060d416e128902d9dd20a6a791c72d04a6100c2e0853f2081213e81684bc8e5b094c201884f0cba1cb4129874302d2100c82d8efd1e4613b4548c893148e2a44089839d094612f2791cefd112a044c7918a47073a12fa82dc72d02d2100c842905b09da41ca842caab150221b4442505b84a6416c842904b150942160898f22a07711f421c4b9b894627461ce84b891030e1c23584268ddf118c377474382d2005a0e6c2050525005e00b8403039a1d0a423c2e9094e188a3a1cb9f14b5073600081cd033e005c05e842d2126009c00e813108061d0c32e844b00ee21f45cd81831c56211c6e0888090fb0be41b483588e87005c38cc40310f9073600b81cd02e51c164e38e0d10e5073601389d10859012e1ac81a902e5005e000816d02de104c20b801700961d0c38c90850399012e3698f5721020a4c14b81db087e0d641628614802f000432e9091002e40ec0e6843f0095073616f82968097012c0e685030e09424e21f8613052d4246000841302da05bc20b904ca10b01dc0c050818da600ac0498296a09b1b4c14982970126)) (q (ReplayFast.packedGroup 6 0x11224b7c0df0939224e15982708adf082c2b74707872200aa1a8c1690e0e0d444498a371546197453e8aa108fe204c272853d037e2752449c89312de136426184a1153237245194a998a3613946e687f692df2a4c27288249127224c4b78a9914663cac29e847f15292a6628d8db70a6e101c4dd81bf0fed25be5618a4908fe25ba449c65d1073293c562840710710d461a8844911262a6422084790a7a2b3428d8f2b939e06fc408489381221df44494f2389c613cc5024d8789ee20424b7c96f0a692ede27a8f20959b110422484790a6a2a6626c818b0995201e27b88069523136426548938ad618ac2a7854d211a1322444c5950b2211cc1dd47079e5622221a8c529060a05a46fe835104b2100c3838893085211bc548470784b20d44383816908062a646db8aa320ee25c254cc169112610ac1c684c902123e6c4b6470782d237f4201865f0e0e0d9c5668a91a04e27847dc8a9d1b6e2a3a4f0d06315411c1e32282f906b2380c0b081650e0d225603d906090cb0b3c8424609859e18221a8c86506a205a444a498385020c324b7c51b1525244e325865e91273cac2b584c9071e10b407c80bd08c6260c0b9488f89b2194a12cc25906a209644a0825902d22254432c9e102fe0434412482f9126277c84b88dc8e43141c26147198bf2185212cc65d04b10c2e0f8830a84b31c644a382590e321c84215838f071a0074014842908de118c78c8dfd0002100c432888f211213242b5891304a620bc77e85c10a8a2a9a489c2df03160a5a447c2590e4210a405e88490855219612c87210e3210ac489842908c6100c4328ab2905f20bc283486593ce23940f88a908e431c643908259125a100c6db89268e431c8400088650942096438c84030a222a8a432c865130520d60c5844a8e43000438c82590e42223c41a84030992042441c8f9b12dd20d62018efd04a620d42644a858086037404b472184b21c640008721202e223c2648109106a07347cd89728e431c6412c84030e422a646db8a849733380c1ac483581f220d24d6c0910895260e225818b0991219684789ac8e33219412c871890cb09644328982969f11f429a498388560e34444800090cb260c000825917322d3c4328f231bfa150c45981f10ca22edc26c89b5135a0fda432c4031c523bf42ea8253111218bc2558359085a0d6c2448864976f16ac2b24b998002223c4444b4fa02e2e624c1c2590002100c82c8fbf120b241449ac6350c6e2a3a482cf2b1e26130a447c4ab095a2eda444c4c309921364084859690eb19ac2254849804e05ca419c3e707c20f546c347658c5a0d623b1c44b0cd60fea390c9831226112c21680b3017a025c00c81728617424418547178b56193a12cc00104b205a44f387171131097e2a781fb0ad9096612c800104be1d8c00084a90992042426184d90e42165e2cb86508e4300047df84a90992042426184d902d21c840bf88371c3620ea12fc25904be000425481691102244c213846308de241446b86510c6a224212fc00104b2097c3b1c4a91f7e130c4ee86351e25097e489842708de24d212cc00102d2097c25487630eca100c41982590e4221d4418886103e22224714859f0baa223c7208849045a21ee6f5859290eb1c5c4f342599066150c000816904be12a43b18765080621d4433885b106207c412c8f69086e130c26c853d037e1e7a43ac001095205a40b7883304be1d8c3b2887b137222c403d81f1202a13240e387dd025206dc43a487b800212a40b4876310f61d9243ad071169d20ce3b18ab28ecb210484c88f68ec7097c00087630eca21d400081691065235e26c84c290eb12a40b4872111ae276c45988750b5626d246bc40311ae426c6de865303e216ac45b48d7895205fc08484c509b2194446b8617037606042e0827d06f91d96000816904be1d8c3b28833911620cc26c8f40906736f40f888328ecb097c3b187651eaf1f7c6e289ce8ecb000420187651c52175449ac1bb02fe0df408482c92036118c30a4765895206ec0c0817f06fa042426284d91b7a0a0446b476382d2210c000871711f11c8683d848d0992010c225471b8f66371449047178952426212fc763082600040b6816f02d2097c38b872108061d3c38d8f570e4f0be41b383588e43104c20b816d02de05a4849872120991c5e20984170e2e1c9c82647178826105c3b2871720991d9620984170e62420417f87648ec705a449a876313ce226443dc17f021a20aa3b1c9350002404c43d84030e37253c38d82e904a61d8c183509b89b24174798487b800212a40b4840321363bf4129909310963704271887aa13725d4836cf9b21363702809d013080622044ed8e291dfa175412987631f32167483689dca02712a40b49012a137042426c84c4a0270be4201909b1dfa094c1ac835b06ee0b24149829703d6404c18680b30212406a84dc88b213305fc848c109099124d60b48934a0e312a4803c047099124d64408403128e23e442189371c523bf42ea82530eca18a431682f90b1e23b449a893a9f8f0be4322863090cb21941bb405b86e20d62000c00100b6296c2018b9e94a7138c5294faf85923f1a53dc4a5094629ea374c11110251b5e37486d69e6f0e741cd89ec9d0b3cdc18348df9282237c7428ac4800319740004889906221d4444400180b60004489842d1bfa) (ReplayFast.packedGroup 6 0x201c01187b0900f201c011850b173d237e2719025121d22f627184ed1179201e0b4868b0e9b3c6c53e473983e24244186468b8d16332c72d8a9689ab332c47589270a36129c26a87ba8d17332c0b48aa2804700040928315062e008c39c8341040e07e43a68dc11cb61cdc345474d89b2138c27b84c50e1e36fa39cc023024a05a418a874d0682049418b81691b821ce4345474d89c6201a011c125062e081c0fc8ccb0d16008c389874d209a06fc73183588d17081c0fc843d9b7e1322204c1f9040e00aa006c647045a154c1da8594800307cc66581690d1613b420488df1e5a10f425290c31072240c4868001001a2512000c48d0002110428c877b8806143221ec8d1087a24ba3bccbb51b8210f445544098d16247c27686530b3a1de420484a50ef510264098a9d037e191c204477993aa1f7c3bc8f94923f13b448f897b9b8225ea48fc4ed0ca6169c2d590931b8225c44af897d12b238ac246891e8e670dc416282c10b251a2e4de8a5a88130de41ad90ba83e707cc143cccb03fe2aca0f9cccb218a07cc0b4894715463e3c41541f3a18a07cc1798ccb02d22a8c865873283e7332c4728ccb218a25fc56281692192407c12982f302f61e343c889e7154607cc5cb84091ed6147c863836321960c5c0f5828705063da406480370d15432e0848f95105543261ad90c79056383c4f350c5999629ca7facdc11e2a25aa21ec1f11fea10f46de50c389da36f456e85610ca5430620690bf8db619e2849c39d2012424c25f44438316110a85ec0d70c020a9435a50bb86821a02858c2e30926185284bc39d073627ba5ccc343212d1a0617c8b990d0142a6048818ea14f0b3c5f34e6b85d239aa852c4db173507ce20381f29b93146c6e45097824a0c526e8c51b1ba1424e08481eb062d423e23f853ca0ef139429a505189de4116088902e9f8b04441864f19868e196a6e8c1bf1b93139429b4ccb8cba05a46e88dc9199537464668e5b11a137266e4873b037e204c72d88109b932a8472d8a949997275472d89ce973f416447c88690f791886310850e949313ac1cd8adc946f150c2de49f588da14924ebc4db1a0524f62439050925707c418349238b3e3d1a489c1111f35234e46982cf13ad241e76483c290730e7456e47fb873a3f123fcc043025d1ede3fc89f509ca1f8a0ffc16903fd1e1e05e84968f0b040c0a1475d81d2072c1a8c0bd093507fe0ff864b10721fec1a88ccb122607fa1a8c1ff0c9620e41a8878714910d461a881ff0c9620e4524877d0eba42bc3b3477b89761de6084873386820c520ffc77b0e661de485281ff0f0a20e23bcc77b158a1ccc3db892b0ef229223dbc65d06a21ccc51b8907122e24f423f87b7124613bc847477b973e372441c877b149137263998a37125d2e7e3fd8733173e42940ff88390cbe332e24684411e3229220ffc56b0ae605940b0854d214e07fc82c8708973f0d445cf90b114e52e7e3998351173e28dc48e4b9f8e66129451b890d20b2373251bc2f3068e3c3a4fbc46308511fee4fb87fb10720d443aa8a488f0b1e1452449f78ff620e4179821313ee13b451b800b14930bcc10990a8946f194431a8fbf142d27de3c790a8923f100c22047fb8ff6197484b41ff83fe247c6e847fb86a21fec51487fb146e1fec4f984eb137628cc3fb851b10d306fc29b47fb86a21fec43489bc923f332c48f49bd9cb6295a3fcc4e109ea1fe2434c8690ff5247e015904d016e0dc480f4869a15e21a23fdc351123e1fec4de491f923e2822109c12104260c5a48fc39709d612e42518a7c8e670c143994869802e286a41ec4a70a3613523fdc9f70ff611f45db473382d23efc39946e994b60ba437483088e672e7c48f873306a2292451b8aa1153a23444ea847f0bae1822399d0a50e66058484c856b10d218b48538359016e0dc2399d0a5107a15ac39990a6973f197441e4a499cb628cc8578a56923f0d4448f8a6d1492372454f491fa14a15ac3c390a691cf239c83b890e922311b4213483d82d220e641c8b9f125a0d444889045123d20e6849883d10722a8a85bc2270b2920f65cf90b709da194430d883d060d42e60ec8892a16f0d4452d4b9fa1262e7c85b8dc9894a396c6e48a92a16f396c5194b9fa16e0d445368407173d42de1a88a28a16b06fc1be50b382221faa858ce2b149e101c56250af894a3722856c407172d42ae1058572a15315ac853c54f0a9a312a852c01d01222a62851c4eb12ad1cbe397890109d6246a397c72f09e623f2849c169212542866d58c690a6236c284fd01306b140de81b8f231006139452a486990d241368268c4aa1270d4429190930cbe00060008e78a13b18e431a8978a127148c8499096a137050419a5097a12e42662a6856aa12f2a64048808b2132110424e80b9212d426654c80911e32425e12f8c4aa1270d440008449012215ac2a7854d20f2312a47dc47f090223ea847c51b0a69420e2a285d70b7942062ca858f045617d2831c4fd1e854166497851b125119363d8864ca09b02dc13847b189ee138c3d8502789360fea80dc9251b8a1ee21a8c3510ad618ac2a7854d0992047409181250e6200aa80bc7ab09ca232a625c1650055311e6238d750a66312a623c52f0a5a311a80acc491ae614c46bd501385fe0c040154f2b8ca218e431b894c959b146c6e64a99a106)))) (q (q (q (ReplayFast.packedGroup 6 0x439e07081ca9fb711ac1c383c28d6315e47ed86b10d8616ba36bc6d70fbe06dc42e46d7837e06ec3d045dd8dae1772872c44f09093cce1a382091e65438e1798630a1c311b42124b9985e22e6286fc5510b2143762f185cca1b7108c28b4a378a8628dc2b24f3d887e3cf286cc57d0af234e286bc26b04c2000286ac19f01d238fa869c18b02e5399e0268e668d7f035c16984850dca1afa868c19b099e04e27eec45d1fb9433e22884d11fb9433622b838507593af61f184351d7904fe0cd813ea0ab171c6c94bcd81be118c21f8099003a10923bac14f17991d9e659831f1a35198e06686f9005e198a005c00b0eb73c6c3ba473183d60932384c5511e19002e3ba87310e2a1c24005878f0eb613f47f187668efb0be419d47098e121dd405a80ad00ae015438a84e503962b42384c77520aa4334867878f0e123d043be50cf9e2a1dd2866c4e50e29415600f905495a72fd45698b1295ff117c0e88afea197171c21350c9879a3642862c62d0c4a0cea7aecf5d00c5000e2698002946f28dc0f582530525430e323872f0c5a0cfa85dc269203d42de78682690ec90c9e0a48326a0f302542244ef1818e3bc26fac0f720451a1e027868695ff15f46fa8afe864f064c09c400787be00cc0304003829e001c1e9869d0dea004400183269307260c1be506985be08041284fe9840a3fba7bac03f00dd36f60748e4c86f70b3c1bd48e9821e12ea43fc2b91ee91d562a48f9e8adf191c7f48549001a15bc53c4729975a2c440a58bf28e1702ec05e85f489e713cc104856d0c5a084c83c8b9e89e713cc3858095040a41ba385d0ab04be1cd438590990ae615ac0f5862b0c5a1894264811d0056015c05a80b706de42dc394470ba156142443f801f00aa015c05680b5025e072c3aa9069001613b4385487fa156097c2b5854d1b7a13cc7df856b0a9a23a443f4b2d8f062cb2474cf3b1d8a110243fc509206e23a443f50b7867208d419f4a9f9526146c54f5025846e0cea770c2db0bca18524f4c08b088d13ce3b084f2937b191c116888881b3036404d44f384be13cc83c90ab1b7e15cc2b584c90c5a189408e8ee092cf18b431283388e3308940f444f39d6a42ac7df84f3137a15cc4b3907501621c624dec09b1e6a4092279c56b0c4a18b42b9873505b608cc11f89e90ad615342b981eb2156097c2798729137a36f60b3802a976b162431848e991d219424dec9bd1b7a2ed24b3d0751d9a1c62397c6470b2913ce3978e4109e51cd675a80008e531ca40058e410e6913ce2798966a14712a42568178a12702c47665091833e05e283ac18f01f23d9a38ccfd31c721c62802c2fd02f13d7e7af89e691d340144744cd785ce0c525c8cb9115ce335c567504d84f60dda820c4ab099140f62f085cc9f4f372c43d4ce39d2e072a63bccdb1f4e31da5bccce319f609f45bc50259fa218527ffc42d1f2b122481e42b386ba23b2139c2b304e52b7615982b90b9926f64de8adc8f0f02bc3c34ed9990e2de41408cfa95bb29cc56e8aa29d3700dc74d4b9d83b209d25c7c2f306291c2e568870a95bf02fc1374ad195be2e74568814f171d04e60788138937b26f45274adf9db22b7c0aa8bbe9db305240a58af0857b0af413b425b8b72096a1c6c38d0849254e19d8ed9066d13ce27989529f1f0b142fc4ccb999623927afc9af06ba25fa796c417088134366338d7b06ea34324abcec5077a185243fc52310fd254e4a984ed12ad386e3238a790c61371619d8cfd820618c2665cac504ae26ba586c3d107d62c3264dc5d10bca09ba5cfc56d0c5a15342a78317172f046c0154b8985ea0bdc0154abba13a194253cc2fb05fa00aa379ccb5162633f45fa86f31881293628d8a5693d30cdc19d81ad06dd1df67ff877c93a736fc015811d098926f6510839714e525ee04a844692cf428c4b3496593ce277470d89b4927f346c67d8375187d24b61ae87ce8f6f36743db491f9026245e28d8810921f287c23e8a4c91ff191447f490981f603f431848ff85fa0cda475c1a306dd005e4dc89d3138a005c4d944eb88fa13aa474c635151d239e484847d11fd13ae1cb84eb1b19152e2a5904091bf18bc26148dd988633fc1ba8d1e919f09c415f82b30c29230e05880af06e122f6112833a9153093c7b68248914f167c55d4847894a29e2403c40906251ec631b8a9489ab0e7426a47799712326a26ac39b13e10c2e1ce839b13d107fe271802389ee2022000c023000207fc143ca871b8a206a0f9c4ed20e9008e1438001800218bc0f988d70002008c18584d505f20b9c18381f1114d135618580231996237447581f28617008c00082f319960c2c49f41f38046000417c82f303e61354276891712ca227446144d580020be40f9802312f50c2e17c8dc111d1008e3d8877909aa000417c82e70c5e0c2c01188068f63135400082f905e61ec45da47798ef2135400082f905ce24ac45e88068ef3135400082f905e6332c46f877911cd135666584d50a86000417c890f1152232c31f8169108e233a487c4d503e623ae00082e70c5e0c2a26ac00105f20bcc66584d502d224b2452c62b095622223d3c5531ebd1a2e2aa90b6804713dc27187a680031a2c45284f709c6008c00087a709b223360f8830d0212132a453cdc1114d2296011868b1ca23c5446648079e2a370445240238d16) (ReplayFast.packedGroup 6 0x19b434b86cf00e201340cd845d0e8a134c71b8011027a08641d8422188be15f411051b3803a3a628d8c41b1f4612c409580431f8113c652b84f110212f162e885cb168f0afc2fb4b45978a2d145a351af868204b20aec13502b946b613681e8a357308c5e8814f15f546a616082309d8706a41b8434386863b0a8d3c47f0c15469622884848cff00dc1d0867f00fd19a60298668a12f3d8c2c845899d061742181cc7319020c7c5e441e3845a16242c281e3060527ae1ee89ea944b16a42d38a2093fb425c4fe839914491c1e09187069597053c0a88aca8d870f942b086c2a34718b42b551a19232156c703801b025105c60b881770356145a506c45b14192f1603b8b45178a0a045ed519f80ee09f463b519d9d920eea6edc01b004a04aa6b5c0b11bb527ae21b856113d5245621b84351ad520ee41d8915021e044c3da49158ffe043448a519b86ba26d2667c56100ca333c1d24f8f88c61092779cef321992dce03a8b7285ab0b547c78358a3330d1c7a2519781f205ca8cac0f9033e05ca8c9c0db2323010c04c415d821a0572855c3431c293fc676483be94171b5c0e38c3e914f282c7f888a70b56169455248a79fe22abc2ae8ff1114d41be014826f04ea0afc5a04669954e117c334503184d20a62802c20320dd3a9e2b590ab1e39343e2f0870898f317947534b6f8402440a081c631222a040c0a04919804e0074094483f9232043c088883e923321bc086891896d3238423f88b894a713dc687442988c610fc21444ed89da294a5afcc7916de2d7c13d8b689bbb225c08689429a1f13942778a549a172fc45d5814b161d2e365c68dad0bfe342a5c6c5fd0c02343a56cc51b15292b3e6ee880309b6203a394c2f9200905663948acf171a056456c4acf82a605345674ddd89da40c25a4c0eb1bb92b5e56b8b48a31f000417490731e15463613485d0a317049c8389156a30b106c2e850d3841a049c18b4f778882112406fc0df012d3d8e3168625066d3b061628f769d6703e48694cdd81a6461263fc03f1d8131e663c8cdd04fe31fa63cc28104fa31e2509c2b91d6528361c18f629417282c5098a0d143946262f785f708de1742001c0cd0005461e20a8eeea2af0bcc18b4e7780660f7c8ab4e2d80660f7c73b41d183a200c47165185854a391a8c1c389099139c622883c71ce13df60cb8f7c9c9b03ac726518188da087a8bfc5c721f92ed623385248b0b16145da4e4d857239328bec0cd02b6018212dc2ab04b545ee1e38ea8a2f3184424e51778aa2171c2c851758b1645ce1f78d98a2e30fac06884531ccd45be1f78deaa2db11cc1e1516b81ce39ca8b4c44f070610328b3c2c308e617ca8b2c60321bd0cae1958582a2c7192c2834211842216ca67ec10119f938b67168062a2c3065415186b8a2bf01cc1548e46a2bb11a4295515b870e374a8acc65d0a0d455e06880628bf30afc23785c70bf145562898dfca25b02240c74bc786263854023812a934f0b7c89648b393ba26ac1ae8978915b25d44ed835d134d22ae45988ab06ba22b2496c7cb125a1f7a0ebc1d704a12d2661f8ae702a62eea5a2cb4504fe09ec5a44b45968a09f45e35153887620126d2cda5161539de0688e7721bd43960a7813c954f0e047a94a15942a2a9a343c0f10d0d04c60218130a1bf10c48724e559caa1212794c5e121bd21ae00883ac908706a41ac483b8f3621ac088883a88773ca421d8842a2a303947ba49f98ac227e28a7c96913360d744e349a1934225b41ae89cea29b0f4c1e38b269b2f0f746cb514b845a093a8a4c3411c29451e0868596a28b0f0c1fb4f0f86820bc478746c3805a16d487f86c30ced3e9661b814f17d51c461ec871096e7115c7d24ae195c22dca683cca70af6341a717c6291c5d450e32e85f4a28313f4265513f9e763b14223513d8942132289dc24b22733f5c14d5137854215c289ac027095e405680a8516a2670adc0d480c0a2633f242558a98a25f09a4599829901ba0262896c201052544ae20a84409217242c48d4de581c23db2485c39d1215087e2898de4827703c409d41d183a2087a894c67b0e01449e046829a854f0a9c03251258d9e1b12891cfdb088144860cc8138a23f039c14d400781a2001a88ec2590a2d446e2d08816a23321c408888409273249c088880e903f207c0888938a22f03740c740ab81ae02aa88ac647067d444e65b8bf7063e347a888c35d1b760ddc129900ea21f022414d4b038a862c0a886c35d06ed28de1648a36a21724240155109866e0cec0d68dc502813e8e7d18516813f010c04f487f88ea21fa883c3c51e45008601480210036427a06cc03d01b140f62a8903ca20b10fc0218f34a2070d0476151018bc23bba546ca8d103e137c533400588be00126d1c033070610d46d190ff818a018a87ec2bf04ed366623283c0960f0e642b14af9858a17d256bcd9902b6053c5f94ad595aa056c0a78be695ab2be456b477595aa056c3ba4af982a22c1a56acaf902a22b5287dc025025143e64848128a1ef07941374edb83520d5476d50f58a1605ca879c5f50b2112660758498a1e30ab435c50ef870a115c1d750ed805a0182875c4d10fc940560d5817081570a94055467f8d9a19fa65dccbb0af632442b08d5490af1e6c0df8856997731d42b08cba988f311c80a4dfb807e37ea874c03f025d)) (q (ReplayFast.packedGroup 6 0x13940ae4b7582122a42106c1bb1fee180c1be41fd8f1e0cd202ac4c900aa12b4255820d03fa00aa572cd3916fa353c6a28bf7183234b23bac77515ca30740a98bb895cb1dd45724b71a3fe2dd4219843116e12dd6692843716e947fe5bb8d3d086a349a8fbc507099541f683e8a0ea3bf04945c74ad595aa30ca8edca790675262e4c58e53120147661138fe0940f281c48051c1849a09248ddc0e300dd46160929148a29b0ae48dd4a0783e222d238fd0910e3d0c2e1858a06a023376c18b400b801640424e1c00b138544ce00591f68963002c2584e118016384286dc00b23b52176005885ca1ab002c8e0508d80164232736c00b1cd91c1e00587068f4f002c3d34c79801631e271fc00b1c7d39360058e4c9d83002c760443d801610f2864c00b2265386e0058e1a9e3b002c78e50898016422284fc00b213d36f60058dbc90ff002c43f4ea780163a9a5cfc00b173d312e0058c4a93a7002c4e94b8980162e2253cc00b14f124f6005893c8813002c20450138016404a71ec00b1c793d860058f609ef3002c7bc46d380161b4a77cc00b1df139960058e649bcf002c6f34e6f801639ba060c00b018100ae005802a9b7f002c6df50918226043c3d74fed9fbe0ce27d7ce411f3607ac0848f391f5e3d3250ecdc31e1927c650e89f11dba3fb2826c00b1e9a2cbc86a90789fdb11fc6c64a37812a0a62303ca370c0d3f962518fe48b130e7482f449f801605b420d849f0922481463c826b0b9d021e005816f1e4e106c1aa85890b9e379c2488087088d1d96134876523193fae1aa841b230a173c2a88ea29db73c9c0b4862b08363b6c8c24edd93fe13545074e83801612c486d802a9bf318c46e1c00b1d05201e00588069ad3002c0fc84090aae47da67ed1df23b13316848818e8263002c844813098b304a409680fd098530662698edc972f002c0908b969803002c8b28269231a173c31688431c991e3e67e81408ee30e041d04767894612ea02ac055062d1d6e60d8c890a6232123a7c3cd18b11d0609284c88e27142c21240558c5e1322005c05500160d1c3ad878e8e1f0804788463784123c2a05ccd85198a15ec6b440b586ba41346dd40ad824a132a050d1ff18010166050806080ab015402c87131e361c3a02ac0550015015e3b38bf280ab02d405681cb00b21d3c05c80b500ae01547f681bf177618dc3b884d30a562b4a31bc05700aa2b5c26c86371e063faa31bc6370ca11cf60928715899202de317831480b31d043a780b7016a02b402c805700aa0dc439e8715039606fc8d58fa5063e2eea598c4d3183126468ff8bfe8e6f12a46e146378c6e18e439b498993122ce48648d9a857f172c2e882bf21ed26266fc914d1661261e4c8898708fe26224c8c47d09022642902c48909220302677cd851ae216e4677401f804e007c8a48e652205000e6a78d3908ba34e46218d4517ee000c58a40ab88aa02aa901cc6d0a6636b25adc27b16b5365e1e58d96a40336546cf83c71b5547e606b80d5185d422e2e591f8959f18dc8454a5394a62b3a8ffd1ff09a6133c6b151ff9aca13446bd51fd876a0a228fdc4b700720e928fcc2bb052d47de31884b1896212bc0154c2998e2317c2be8c28a3eb46342378f0ca3e7141c7a051f1816602bc295516584d20a5a865c46f21953bde06b83dd22c93b768bd8ef71db9214e05780bd0939212e4258852a3df146c50251ed84b23c5a631d1ed18c614b4850510b80aa00fc88551ed8a5e428286ccd5321b232da8f5cb8f1c2a0daa3dcc5570846174a3cec83f0f3a044c3dc51e98346439a8f3cabf158e166c55951e586d6346202fc02f019a055402f51dd879a47728f1c50307ed4786075849ca3bf3c8c27287eaa3bb3aa401982a6a3b718bc25584ad08123c428eccf23101e13d45014bfb899a133c5fd51538c5218b42c85119812a2a6238cc2670ab21c62632c4ad025130de0d5817491eb11a424e47db90b223d408687da986b11bc212443b8876454c439810d12392fb64538d4a90bb07dc101802a9097212c42e47bb8f764464087810d12351eee401879f02261eea159c2b311e12f265fb8bc90ac22fb2425c35d109530c661a8c310bfe319261ac6030bfa30d25d2cba5186e05245f551d7855a0aa465051d58fb606ec3ce5039a072225a0f2c62d0c5218bc0f282bb21fa16428aec1b122b943960c990e4a29b0f448a65135882e44d28e9c0cf00cd47460d281ca8eaf115c3ab51cb87de472a8b4c43122d108660758218a2f711448bd51678b16459a509c0eb142543fe0d08e3aa1db0314876402d805a43fa79ec4631e7941562379054a1a305348684fdd899a3f728c9c18d2325473e1fa9150a32b061c8ca4e25834e38926e2c2fd1b8942f622a90bca39b190c2c84b6d80322db253bc51514ed472e2328e3883af075c1274afd81b62bf2708c0471c2147260138142a38f144c6f451c5857e171c7824221855e0882553c3cb154d470e312862d1fe14706091811d0f4d382e1ae8e0aa11b42642b5862b0a9e132478f908ca37f13f47a04e0b85de382a2f9c229045a17ca474c4a311d146f62cf8541160d46ee161824ea373043c7e651b7a35236e41ac51b599ce2dfc13e8d00a2f32afc56385d715893e967d28b089deb31145fc814f162d38de038804d018a3bd210cc46922f104f6062802d00be) (ReplayFast.packedGroup 6 0x1e7441f88009183230480089948e3f424438f88369ad735ac77c50db856a08c23a0d0db0e8121666df82651fc11e660df88588e3b1e640dd871ca3670efc1c484c2a26346fc8984ebd818a3af2117c2b5045d467e15b8dd89ebb03a48e8470789821c1a667c04d1eb900c60188cce96e7014c5b94bc785e22f1a75ec0371d7940ee1cb903aa2c30b248cf485581a64582002c2af00091e6642a81bf0f3146be6968d39078e35128d0c1650811313e0468c4e94470e4431385948fdf0e6c1cc895b0fde04d4511405b9086016a8a3c29b228e0a628b1ca371e72451e16b8276a2772324099c427017a04ca4c7c39b0732263a139c273049144562cb8409063106b611681aca12f11a41fd5071a41237ba836c64b14a6194a816c411210140a6881811f08114096567864e93ef27dc1fb4f59844e3d62808ca6d1336271c80088c69fcf2ac42ce8abc9e9f0a447a74fd182863a0425684c49eb309940f44f579b7e09948ec4b0997d6054c5844f4388d217d2484c6491211390e0d48e429d87007c5678f1298fb2b3c63e4e658b3a22ca731d01f02c2435c0604b9f9b720a4a2b7c2df134e36e4100856e82d7009c00c909f04c205ac06049bf87de0e424c9c59d101125865298650917f264c4b08a5f117e40044df4213842608245cf4e51891a11047968dfd07f538663da83789c0f3f448584763891a1d8c73c44ed89da16740f94d8782660c523d8c19d0f61337e6c3820703f2337a6c3c313063204845c44cdf972e2e2418a4c7d833a1942616c4f712592cae12b8c2c963f3b0c586c2f31bde3c141ac4a5d85ea40422afc3070abe29743114aa59e3625b2545c39d13752a0e245861491eb123473c8f4111e9289604e8a2494ff269c10082df1b7244ea52ec4a120d91e563ca82928e231c4466f8b1f07ba2caa49acb0d161e0f6469949119c322a6a482c10d0fc51fc68d9806e8f63007c692476b816208ac45445ad8f4e16422d2c0b305c915be816824a82070114023818e803f24442d2801f0ade3ad408189048adf15bc2d685a10fe2285a2b7c5a50f621dac3284103845a15bc08148f59bfa0fda081c5490c8e3f9c2c883b702051f963f2865090db02c405f849a8207191c3858af902051ffe7ac88f48b4b007c12f8ea7003224446df85a50f5f047426445a59222007c753801904be36fc2d285270f5e131c26c8fbf126916962d2801f23463a9c0138fbf0ffe21b2488c7f10c96294c49a486d8ae639a4121856b0ae639a431290248fff136449a47e58c3618d4183893a8f6b06ec42b47af81ee04a402385728f37244412c4795a12a0a5a2d2c7f10c96007c27991631e463d0c0e38795068246bc2d2879b1fbe2b423cdc2430ae51e5600f864b09e6458c7918a0a8b4b1e542d2879b0ffe1ed4436880a8f2b1e543d787e510da1f8a515cf1d0ad51246248848901811fc67df801e8f53381c484407b8f321fc403d87a8944b036420047639fb61d8a4e4ce6d0495007e00f86351392373c40d49cb85be2cca00fc9c9003e2aa24e4c01f0b3a208427b8935926a19424cec2df04d23eda499ca7f1e962972479d1a121f123262548fa2910f12a431848179b7e386a249c401007e132a245c48b092603023bbc26505251dce1b38369018110ae21580931531165e093859689e306ac29544e98c56435426244e397e2053c58744dd85f23fb2143c60f0495008e27884dd09d2201200fc0231e3624a400f834118fa484a011cf57004606762718d868047008c1438f1510221ddc3b985fb03390836254820c901b11948ce476d9e3624a20cec1bf03390cde07c81768047008c2ce85a7066e3c6c545471b88ea0ae4060433780461c6c3b685a7101a06dc116876b0c8e272c8a3892505e20d0473183368edb008c2d3876c8fab18bc78f8a788e37008c38d85a710ee1db63b58f148e37008c2d3876b0e363c544e5471b803e008c2d3876b0e36406a3b5c4f709c6203238dc0230b4e1c6c0df8f150eda1dac0cece510a6e14f41be8379033a114c814471b9e3620322cbc11f005506b619b81ad067508be323822e835b06b40a080f71c2908be15b82b9212d07fe117872e803f191c178801f068208b44a940239506008c0ff85a10b5a452488181091cca04942cb8a5d0e3629fa3d9cdf900011c6e2d08f931029165e0068596841b41c474441ff9392008c0ff820d0e361ecc78d8809037e423c515837d05920b3c79c88c88f6707ac78d8e491339165e3258a24841b168490589db045a0be440d8e0f06b63f7c88a40238046221c3d9820d154a18d46e78816841b0834499834118f908362cb88168047222c3d985a100460d0463e920a8047083478d8022841b23cc2cb87d48047008c1064c7d9bde081c5b782f90c8e08b419d8b6d100e1e9c764872e8f67222c9068a830f660d04323822d05e20cdc1ad8e0d13933c6c4e447b3a41e3c6c63e88f30f6613dc1065213845a191c1788ee70675484607b833a98fb0bac63e8808a41f3c6c4ce520d95061684905cf1b14fd2a0e78d8a82a413081c903cb8f240b03e409550b388323dda480d0b31201466e8cd8a20a3ff108c2e5519b92b233f46e04a259422289450f4c1d8bd617b40604981983a26044a44d25959e19424c0cc1d2336260260ec98d06ba25625dccbff1636053c6244597821a13dc2cb415d836e))) (q (q (ReplayFast.packedGroup 6 0x14ac78b48a7914e2b0652f80af1b0d229e56088a71b2b07e41039088914f2b040fc82071f564104560820903f2081c7cc8d9521c6195445350e38c86141a6cacac1061e08240fc82071f322e247d58dbf03d60dac0e390e31b2a3e94764870d126a23244298ed5123e2c746ad83cd1ac9365645688b31f4e3d1a453c1c71b2a229c91750e3a41618c27ccd1c91f5536564968c7d0f561e7c41387dd03760dea560c3131582365452f4eefa46a22aa756c1bb0fa12d765ae8cec9b2b02bc7714ac186260bd47dd91150ae60c647408b8915822a141284b8986d6071c4c08fa50fd92b0618c831304a218bc740862d163624d456083c1164302fc2d24b1b892a47bc6ca91e095832b7c1b581c7126a0e1c1dc88c9089214ac0bb892d123e46e20bbc36b15a63e949178a890b5222b207dc1c701f63d141008fb105e6038c83481771d5a007402182990536098c16e85011d022b5c3f681c715ae24b41b58b1b077e24d43db8ac12362125258dcde31dde40dc5908b1a81c7297c7eb80e3053505de07d8f4505ee0bcc31782f51f62049c0bb8faa81f73e6407d820703f2438c5c450f79302346a871c02702560c545c7862f02ed3e9e459859f11592e265c4802b01f20c5255bd03d220217847d348a3a06e14245c791eb114624b455b48a3862a18a43178b8f1722297c1208237016224fc02b90f716f2228a5b6cb6d02853e6607d8207041207e46df8fab0aae492432e8f9914be090407288c30c2a1784871924a9293015c49f8948a0ff41fc40c524b8c2a17842ab8c9b23360e1c9258d1f1a2e0f4468c524b916622b42cf91ae9f33492432e80fb040e07e47d590b30aae009c6df8f9905e618c42838649220217847a0838711361e1c0b94f99a492197407d81f9040e3eac0138dbf038e44d40a18f989937326c2e5524981f607e41038fab0aae009c6df924905e618c49258a5f015e47c47418172a497009c2ab8dbf2496108c0b68e830a5611d42e5524b804e05cc05d8adf0e42190c0eb5249804e05de89a8176a3731fcc6ba5135804e46e27f3c6430a462b4c488922e9f330dac263850715ae24b45604adf817602bc17247ef8f6a1f5a07dc1c706320c4c6f7862f0c5218b41b580fb1d5a00fc3f782bf0cba466c28490371d0237ac56b892d1ab22c6c1e68d628fdf03ec78583191d5a00fc6f7836b038e3a0428087b715ae24b46ac8c4917fe1c7456091b1092a1fbc3f48d729583148c48f8d7a956f12548cd8509206e1fcc6b940fb86260c6407d8def05ea165c55481768ba70f0456f85d2955f3e648108ab694f729ec25d4aa988462322537c8e114de209a532cac11f322aba2d3d135005515a67cc8569147e3d1c1ce8a648b433f9c2d085a7155124464888a8892fb25f4544831ea373108c80a4a6f949629bc8dc8896a48f293c53991b9113149165628a4f14e64024559524394a6140c91cc52324713a8e114909a8f731ee47518e82a48310642e8523f88da173a91ec18d089148ee2eb8aa89b57189c1da858d07220fdc0368daaa4732d2c6a4458d849e16341fe523791ca48d644c920d1f9a293a919c39d14dd48c633591cf089548a6914922f962a310c0a78bf6922348942cd8910a44b2a748dac51b151d3fe65448ad310513a7e1da838b0b3136ae20c849a9b2b10441c84b4b9546146c54b4b3984de4882596cfdb083e126c1fb49f79fb627da593c3b52449297e7b6806f007e0c6251cc989236a22da4aaca5f072e28e24a8c95508fe2542591c881207a3cea590cd7307be35621f4c3e916460fb41f083e716411e0e59687831ff23a7a1f4cb2307d20f8c1ed8b3887d32c9c1f48d90967b37946ca4acb96962b2c5ab4b35892a37ac2328449011612724f8c49513e12c8e5918b3507ba0f7c59e4b35966a0f946d5522d8c2609423f4c7e908fe1f82915c62f0956165c18b521f9ee2487a90acfdf0669174e6f585d2a1bb437421250e38c92438a67ecbed098f131c67e4fab97123eaa3f9c47d09021fca263cf23242902de05b84c6a453247c6a7522789022a22912c23b1c5d488e313839087af0f5c5014eef90a6086471f8eee9a5b34b42bc857b1a7534b66568577197130166a28d2d086e2df25a6cc11180a10dc5a64f739bd624d22e9cf730ba513ae2408a4b09d629ba910d1890b99487e90e8dd72312155c6f6521d9b8617326cace23063131a66348b3d029e305a591cd951b1a0fac591431f9a3a2fd418f8cb4a437009c00e812aa2673ab418c50b985e644ca145c28b217147be23291e0948747bc50449899486287a388c711131148662d185a915513a7e3c18e9ea42f08d44445137a26e485c1f583dd1615485e58a83df1a59485627a84e1101d484e2698d3aa21f0bcc5c7920b221d483e3168390a41718b42a985551f57165c18a49a993522362501d20b1a5120562d1881490c3280c43089ff1f561faa906c82b036e22626efc80f036e21e256cc25711892a2656c8aa092ef0c4c18a80471bbd207640e8977026a2a22549cd3b197215ec6a944db94da136c549520b96220f3469a51d99bee419249ac935235d44de6a28b0f07ca349a887c4c10c612e2e5c585629e3b0dd437c8bce9df30be489a8a789b0f3b8c6c34de98da6443c060477780520b7c42e8776932b37a412c4571a26e15c4091811d1e3920fe3d4812a8f3b) (ReplayFast.packedGroup 6 0x2dc66f8027003a2e246f1865b168a488a5d2c0b1016617da5c4c73d0a012d166e185ee963712545a243ff87fe02dc41c85c3015a2c6c11b8a530a4e02b466f836b144631f47af8d631ab235f465f857b14292db62ab8c9a9447154c5114b1b86262526317862d11c70e4466f43ff816e20e44a488e30c1a0ffa471c0ad206e238c3c18d871065252641c894916352c7e15c82e4929325241fb4b1b816e20e40569037092a20cc471494988d22c9a2d2d14d0bee16940eb4839816e1cf428145c38b863ec410080b719be00a48bf818b0531170e05b8cdf0e7a11bc2e1836b10720c4c104870d1ea22db458f865d1bc617dc6eb80b1017621b416181cb07ee1edc58d8948963f07ac3248b45163e284c2f08dab09292db632a850296bf40444b44b5da29e1d9c4d04b4587ee20cc8cd4b1f98fa491241cc46f10722c7c1fb860d164f126c03683fc963f02dc41c873d08de1edc4718b1b9066125c072878291c70dac87b4839816e337c39e883908de140c29585230cba108c3854839816e337c39e801d08de20e479a8a130a02140c1fa865d04a2126c18780e9031d20e626c80b719be1cf4013846f0b861404281865d20aa20e42fb85ef0176108c0bc4839816e337c1fd80d923463d44314873d06d638bc8408b27046e108c18c81091582238c41c892d123e2d743d64839907204d43b38968907328cc53e8a5710722a1a471c36b168a22ac4718bdd0c062ff2560c36b16be22ac6018d771ace35746c08c19170d2aa6538904f14d912661f48499049d20ce5608833155236441e78d8a95832b04900430b8aae12ec25f8f8909420e44211830a961317842f48b1e9583365c6c683d11b112aa61ed83c91b35298607582e49477108c1c84a27870e0ecc5e24289870e0a22505c3b51789237e27f90370a462d2c6bd484b9096237c53049b798fa332a3fdcc7d158a29cc17b87fb149d263e2a98dfd205925ce12890db049905de0bb898091d3148c2b089111ab516865a58523199633b2177c9a512e62aac17785a091bf0e5c1cd8a3a90970e641cd8a268b4326947c288d486f73f2c459434d952e29cc474889881f731f42f780fa85ef16848f342b59612346a05bc2b5069a081c90380b685eb1f2c3e787df0f5a400441240b7869a02dc17a82010cba24b43ef86d70f5a0dec41440b7869a081c15a9207016e0bd41a6820903d6071c15a836b12960c5417b865d02862e9442588df09ca2a524a6cd4b122235224a5c2072409237e45690211165211636b8536816f0bd405b834d040e071c15a8de3240a0c5417b8143172208dc1f98e2e89db13b432742f585ea0ad4904834c85eb263c15a8845125a0dac17a4845869a08041b58209038e0ad44c78b6d15ae294c1208237127e015c4a5884511d22532413c59b104d0d3615a80b706320c4c6f7913305ce18a4021806b11be401432f8f191d02136414c8253136e24b41a687ce936f0dac0e38fa51097212c4d088e9229d263e15a850291bf01ac3168f9f1bde0dac31481c71d02237c56b8f19125a294c6498d59189235f42b0871c91bf01ac12885030cba2b7c77142f594a6346a15ac2b505ea365238ac8ad1cca3d7a17ac0b705ea0ad4103820103f213f438a82f3171e36fc08f88df07ea090430a898f163e233c1628358931f370c2f0859891bf1c545c782b5040e07e46df859705e63d4405b84fd09b20bd41008e9f07f611e4309824f236e443c905822b0c660e4458f84230a52237c48f853492b7071c38e807b16b1237e0e38ad30ca22d2a3e4ca871cb62a6a38ac715056a02dc27e82f5041207e426087c907ea090430a85d5023e165c46f90151552100c63e8a0a91bf0dac2918c7d1ebe2d2c68e47c9816e3a0426082b5061e047c27e82f503f2165c05b820704023a7c1fd8613049e372c3e4860d24391f261b581c718fa1f247af8fa485eb0ad410381f91b7e263c26142b58626237c18982f50c5a37bc18c80b709fa3e7c15a865f05be269c124905b0b2e0aec20c8e78856b02dc4ad83f5245a094407582b492b737bc18c80b709fa0c4c17a862d0c5e256c33583f3131e112c4db8dcb047618542ea82c3046240f463e85970722100c505cab31c522b124dbc319062604246f78e2f0492183c1b58c7d1dde347c6968abe931f02dc27e865e92b70c6405b831305ea256c058859707f609341da823092b702dc18982f51f760ad41fd824d04a20b6c11883b522290ad61268251056a0b92453c3c71ab91f361e883cb1aad158e05d8adf03ad083e6b68ceb0b7235fa0bbc8ad11663e9c2a08563237a0e6c4c7895b06ba26da07dd1791a4102de05b8f450c5203ec453850101f702dc7d88f4505ea165c10082f301c641a41b582f702862e240bb8935070e232429180fb123e24b46ba8d5b07be2c7207dcfb1041e3d1417982f7028603ec5c441779e8a080431780e320d218b458d825081f7071c49a83871192148c0bb40b7816e41c405b80fb0f9a0c5431488a78cb6229a3e6cac10f99229e81b8a0a8f9b0dac0e38e8115ae24b43db86d7189103ee28080b781f602dc09380fb0f9a07e484447cd81f63e623e4cc7d0f9a1f2417788a69f33237c1894d8781ca297a453cc7d125a1eac3e68f85104503ee8ac80fb114e0bcc6f78b8f163e07e408f8597017602fc0b98f411b0e1c3432a865e9b0f)) (q (ReplayFast.packedGroup 6 0x1cf484c80fb116622b48a78541134218ec0bb84a30ece0d3c311438f82c63b542218314863329ac56c899885df48ec55642218402458a07dc3ff016e154c07d83b50b1a40ac22f40fb87fe038c3aa80b718fa0dac07d919b1ebe1cf481b84ff158e2acc2d48d7c81f7154c81585c3166a1102071c02907fe0dac05b82210b860e2c7cf838f01c6172c23e82ef0402126407d42ef805208841c58f9f071e038c05b83ff0b860ecc2e5847d07120dac13a82ef156228f423f831909d6158c1f880d91aae24545c1431999de234c30542ef86d608841c58f9f00520e3c07180b707fe170c1d985cb08fa1cf413a8c7d0712009c26d82ef093207ac2758f190c520c540a181090ad20c645af839d0b42166c52245a19e9628ba2b1c4010ac621b437b81d68ad3083c5ff8ac30b362072275c3f307de158c2958517122235bc6ba8d83163a356c2fe8e2c8933126418944db98fa1cf42e1836b1aba35c46c2917909b63c64314831303d615a226dc3f307de25cc6bb81eb086228fa23ec0b70e7a453c4d0817708f91266314897307e63c6223ec8b3134218ec39e914f094622b45ae8f49069f042466b417789be24b2071c38f04420e2c7cf80b70e7a170c01483ff093205dc1a7820101c50d3e24a836b04ea11f44c48d7912a20d3c4c3447d89b611f490c8ab088fb12542d4859f148227f423e8d5689b735746c28cef12aa3cdc554449984420e2c05b85c307fe172a1c7c221016e1cf41b583b5092a31f41c8919b206e13fc1c74391876a289a1c7cf5f09d635ca18ccf6909b50c2e0f592448443088418583ff0b1a0c641c784991e310e3e05b8221058e0c4c1c78f4507fe16343588237004e0c2c39e820902860c5408481eb09b22d742d083910a7e0fd441c85170a321dac5588fa114791dae2b2836b0ace34843b587cd8af215dc65e476b8ed60e743b38a2c8ed7258c53688c113811ac61fd886d0c0f29840eb45a1894212ec53488bf204229c22c6c5532446163a1c7c22106160ffc05b873d071e0c64280865b0933189c3128390871f154c8158498863331f48bc8f5f00520dac1638f4504ea332c67842c78c5e483a110c0b7061600a41ff838f0b1a40ac2d086b100da0b1c11082011f62062c8a3430f9b0a359c64b8aff19850c0e2cd8606858f27dc1fb841d093508861ff838f0b1a40ac2d086b101b23ccc185802904ea009c0a1806d016e1cf41b584d907ea20e420e86550e1a088411b8241061e0b1c4e1818e84430dac2c68f3300520c2c13a80b70e7a100c1ff838f2056168426c80270d62050c1fa88390caa1c34173876b083a03641e2831902120c0c1108d5f1aaa2e046ab8d5d19d2323c2fe857704fe2362181cab1117e24cc7dc87671501088606c802904ea009c0a1836b0442092411880bb0a562b042b08c8084430dfc11d8d1f0ac2326463a8c91060608823b5c8ad229e22cc7f289a08d630fec2318f8110da075a2d0c3ff071e16348158f33016e1cf418585a081c7038c4b945a1892a100c1b585a10f9a22b48a788b31f4e0e6c6c583ab134116864c0836b131228045088e291abe0e744f6458d816e0e3c1858c7d07fe0dac7af85a11f3e117c8bc82f71b09117e39e838f0b2647f42c783130a0608dc119858c85df3d7c3fd82ee86170ffc2ab85cb0aae0ffc3ff902b06161dac0368b2d016e0ffc2ab87ff20560c2c3b584230a460f1431b873d003a009c1b5817b09b2050c1fa883904023ec4084921d1b72092414688a708be24446ba8d83192a33042fe88e90d61229e8a789a11f2624b241cc52306d605ec06c8cc502122d7422f89111aca35d46ad8d83170a15dc2fe84371481117e2918d851ace35dc6ae8b871b02300c029845f00e2032c74d92251512066c33c85db0d711dae01483fb12e608043b5430b816e1cf43db83ff0aae1ffc81580b70e7a108c41c830b0402038a185c4950c6e009c1b580d902ee1f34185810919891f3645387cd1aaa0f746b048a79ace229c6bb4839804e00a44b982010ac605e2185c30b14011ffe20f80b70b4220e459383f68f4f039424d476b8aae00a44368b388b431cf424cc4ff16350ffe05b83ff0b86126466f898f17fa17bc1da87ff0881126605b8cdf016e0ffc2e1802907163d9424c876b0cba00a487e89a718fa0e241b58f5f0f4e16823b5cc9b04020b7c124449987fe02dc2398499141617bc2fa83b505721daa505c38b0b8611cc50584730782289e39e88df8a02378a24cc0b707fe1cf41c485c306d6126463e85ef1ebe0ed43d388de893318dc1ff80291eca0e2c00e80b70b8611cc24c82011416470224cc3ff07161264451c3b5144d126605b83ff0e7a00a47b28389003a11cc8cd8509206e470424c80d923922cf45f688a3061e160a2e1c38719bd0ffe1ff85c317122ff6306844097bb12fc7e184b8971302dc1ff85c30cbe263c2f786430bde110466f84690aa642024c7d0791293337c2ab88e3a0de49022e1c3ff0b86197405b83ff18fa1cf47af85c311c612348f148e386d6142481b919b1ab2358c1e383cb0c1a35da2e1c0b719be106420b85ef0cbe190c4c743ff87fe19742e147a78a2e11d427845c38b8602dc5c4894906260c540fc820702361e9c47186271e8a2d165a285950bde2f1405f8b38968b372c16182370ba23d0c1fd47a78f4e2d125c4c3ff0b86) (ReplayFast.packedGroup 6 0x2de28384c7038e3d440b98523169602bc6698da71b66319c64e8c1500de0abc03a845b0dfa2cea00bc2f501160d1c81e91010bc209b400b831322ae02dc18a8597076a108c2c98239047a18541fe847909b2182e5a58534862b022c17a91010bc2005c1898315016e0d1c2d2cf510a06294c275431581160bd488085e1002e0c4c8ab82f3068e3c442b48503076a164c11e83fc862708fc11a86150b2612341da8f8f02de102205bc2f50bc2005c567808b207a09b48ab80b70b2e0ed42c9823d1e260ff205bcacf01160d1c4b040178c16022c1a382f50bc2440443d8239207a09b411a85a50a1240dc30a846322ae343c8828479047a18dc7a8831302d215a42948b41070e2d2c71c8017016e3432189c509206e071c35886f70ef20c5418987ea8def3c843d546b18fba0c54458460b81160d1c17a85e1220221ec81e826d046a169481b8d248b4b48ac390459984ca16622d0c5450b79166610082f300b60b5c149456985e6022c188812102362e5c6e185688b1b46848ab458985e608041348b3305ae016a1c7cf2f0952462c179808b068e047c1c74569a35a09b42b1c22300b5154e179811f024e05cc6e1884304da13fe6df8598869b2a5c4158a7309be0d3441544eb838e1b5c18c8bbe89b73c1402d449980d6092a23ecf1702e5117e22f815b02a22b6a22fcae902a62ef2115c22b1c06016a20fcf5f083e3492177c0eb05dd107e6168f5e87ff1b5c29e43919056226447289e7036a491a1c7cdc30b310d3e05f8230863f02fc0bb887c86332a5c415813512fd0c56565876905022b52189c8190736200a187c4c50c4e229217ac08b068e197a177cadd05c90b8e0939088856b1c3401541e583ca0942144c9a504ae2352131ced50881083e426844883cb2a1417280eb0895038e7648ded120d02de0b08732811702dc07182f323be37bc5c78cdf1e8a081c08d80011ea2155c0458b4103ca48742e590d7083e1c34107865d0c91083e1c3902b1136164c2818a5308be1e1c71c823704661e0c1b88ad7127e1f420f2c0b701c6337c1798f450002022c5a08def041207e45c791df03ca098c8db820f11863b2c4548b2d0511083e0b485231682155c7a8820f030e2b5c4a687b700da2cb42e5426383ca378c32f41e581c602dc1798f450002337c0458b410aae3d446f78207041207e48ef85030a0207948db82631186026c765824f02d20fcc8f48b4102ee3b5c461849b1d960a2420182b51a9e27845c68d110c0636ba15aca89244a244448f8c29056a0b8c0df89da85c716240df89ba856b28a44b48a57026a2d32144c5570b95098e0718def03f20bcc05b8cdf1e8a00042ab808b1682477c28181e5236e14045c78f51041205a40c3820f04c60fcc7f38ec884c705a429182f323be14047a2800119be2d04131806d07ea398c20f847684c73d14358420f8a46247c18f87c50f861f0485287c683cb0e448154177817e4122045c1e50cba02dc07182f31e8a00045c78f511bde08240fc81eb23be022c8db8ba502ee05a4731818b08d23ef4291817712fa083c18f896d12d225d4852895e841f489481087c88117022c0f285d5016e038c66f82f31e8a00042ab8b8f1ea204246f7820703f2477c2f58643076a378c85c86310e1a165426c84a1046e0fec23c826308920634107426388f2126c074820f8976148c1078ad31512271c30488c6841f20043d286090fa5079604580e3016e0bcc7a280010cbe2c242f281e502c231e20f2c06d05c6075a045c0b701c60bcc7a291df0116197446f8ba514be16920bbce91058a4122045c0e305e602dc7a280011bde07e466f865f161246dc0bb84190c1a183c223808b115105de07180b705e63d1400091df1ea2142432f85e3161205dc4618ec114be125c1f48ad70fd905de07180b723be40dc2848b8f1cc6061c171893f12c9038e05b8cdf07fe038c0f28177041e080416f89a705760922107c0e30a4e19741074221873a2f72107c0b707fe038c0f2817718fa1cf4559836b044200a413a820f078a0dfc131848d1ca21854220824104760e1c1878cbb157d098e1b58ab3135e29cc131839d136e33a2131c9b912ba22e48008a46841f31f439e8027076a47f422f8593062608dc52981430a06083a110c0e318fa19747af4177803a009c01485570b96487421181771e8a080416f826323fa08c412441e581c60ffc11082891e8a269c0f28a7e851302dc07183ff04420a22107c2b5041e208a144c02904ea31f41b5873d0a4e19748cd8f5f156640dc27f8d5905de33aa110c5570442172c7a2828914fd0bbe1cd831884430074013802916da4874211817784de02ec0bc40fb8b52167c55e40e387fe038c5a080b7213203ec0bb834f08fa08841778ab084430ffc0718b41016e00a4110909906d641bc0bb80fb069e11f463e9179004e0e3c2e18389076612640f584db09d63c64314844908820c540c683f102862b5c17a44db99de3d1c55c438f885e0e3c29184db1aca36046ad8ced154e15dc36886dd153a2a3c5068db689b72a2491285d7153d11f684c836b1b0a11f420b84af071e145c0b183b30a5511f648885231b050e3e20b84af058e0e3c28b434f86d642645a0834f15620bbc690434f8e7a00a45a0822120de0dac1a7898915520e6c6ae8ce90b3e16a44d48ab4869f0dac6904177816e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9c703848b0ee610741d98f1707f6379c7cb420184023a0c0b685e30a550c462818e6907fa2db42e1921a85eb31e42e642db896228ea16ac22914b109d66e188e3005508066e191ff005502de109820703f202dc1008dbf11ad08861aa87b88427440c0024201804602da0f9c2f11bde07e41578ea31619037e3189109044a36fa05bc005015b007c329407b8682001200bc1272166165a002c0050ec2005a002c017041215b4316821301160d1c00b825f000a0824785827518fa3d7c1b5807b1c1e071c45889df130a08ac595407b98fa20aa00bc08b068e001400b8c7d05ea01ec0568253134e332a03dc08b068e31f44f3401781160d1c002841f01160d1c002807b05ea005c4d3825313ce02b64d78dbb12fd01ee0ce8f2b1b82383c3e5401781160d1c002841f01160d1c863801701160d1c03d84d9015a294a03dcabb000a0bd481e91011b963c0c8bb401781160d1c00282f5002e01ec7af89e70dae0de203dc0b701be427403d87150c9d01ee84e836b15761364512807b0c9e167470c89dc80f7071c38e8b5509ee01ea06fd1010bc240f46e585931baa45dc319865109b23d0452940b7a3362adc06f8f5f016e2acc8de8abe81bf42748cd87170442194200bc01705ea1d8c0458347098e001404583472336037c559801706d63d7c28381c7189235f4115859f0f69037e04583472336037c88385ab000a005c045834706d60dec2838d7c81bf08847fa401785ea001481e91010bc22adc6e5841b091a454c7708f6f066e0c5a002c0050ec2001417a820105be0a6c8ab818b000a0bd400b856f000a1664100915701be165c00b82f305ea022c1a381f3063239e20f9c00505ea005c53f40df800a08048ab82f505be0a6c02185990b12005c0458347243604ac2ad8908800b0bcc0028213000a0004002874101160d1c529800505aa037c00e802901160d1c0b4801705e607cc16d8ab314e60c4c084915704860c42189cf89097e0e7451a40df81be001216dc1f301160d1c00282d514e62acc26a84bf0212455c0f58bdc85ab0b6c16a4311804e192428180e307f90b6e17982f50bca016c2e38bfc85ab2d0406fc5690b19001600b800505aa18dc06f42d585e60b5405f80bd063e11bc23a84db004a11f452e4221a0fa13e483f41e7821248da06fc2f5000a1794179805b0b8a037c179805b04da005c045834703ce455c10384fe83e7005c55d40df802e022c1a380df22ae07ac16d81f3044229cc5468a4f156615041ce85668443427427641f381be455c16d808b068e07ac0f98a73149e088455941f3802e42740f98b051b9e20820f9c0df22ae0b6c442808b04863d441a3850303e50b6e17a80df22ae081c00282f30bca016c2e38f7681bf022c084834705b648dc045831105ea037c00282f30bca016c2e380171b721234307831285b7005c16d4313849619ac22340df802e022c7a88347038e40dc28480df22ae090c56883131055037e0458347000a0bcc17a85e500b6171c00b8db902120c4406f9237062740dc55d40df81be092c10c8a850889037e33591510889001629382f5000a005c045834701be1d8c1da810922ae07e4103843c81bf022c1a380df18fa001417a831322ae07ac11f8615091a293c5598a73201220ba189c005002e0bcc17a808b0622376c8db831f0629037e002801701160bd41a380df03d60c440fc8207047e1854246843d05b629cc5598a4f073a2f747588a8c85b74274276865083e7071c38e81f316ae2b4403d40df81160d1c17a915703ce037c80c847914a60ffa0f3c01701160d1c1c7855281bf455c084808b05ea00141a3801705e629748db824b150a037c26c8499157648da06fc005002e455c90d8e68816f219c70689b8800b022c1a38c7d05ea001411f861508f2288463e882b176e279a002c08b068e001417a80df002e0bcc1898a5d09d6092c16d805b03ce00a4012801b016e192444340b798fa02da275cdb90ac50c4e8db831f055e2722002c08b05ea001406fc243203245448ab400585ea005c045834706260c440fc8207047e08d430a80df09d610f40e38f51206e1424568800489d7081c0b784091b8647fa002c509206e18540e387a109d61e1c0b9802712ae0012275cb41227e00163c18ead00090c4e0458347002e0bcc8ab83131f76049c90e8dc304da172c2cb83198c921c32189d15701160d1c00b921b206e14241df87831576218205bc173017a10b405b4287855e465a002caf1186631ac6128c5b18a22b241e6800484571f740db885a820f2bbc59f83df0e9d005e04582f31ea20d1c63e8107002e05a4387850314a6148c5a583191829005e08380170001041e17a801718fa022c1a382f30626041c10082df0b32455c14d804304560a1c7ab85970b0a160c1258a231dd2105c47a83b796961364422428798fa1692115d0b10c2a12348c8410786260bd400b82f301160d1c11581070bd2179c02d8f0522ae0c540848287076b31f491b428791ea48c4143410786260bd417980170456164c1da8c7d01160d1c1db8311047e102430a816f020e11e42648a530c150ede0458347002e31f418982f505e608ac2c983b72162455c0848315024e025c24c88e518fa48d224cc48d08950c568ab82f314ba0abc9028e6d09310c4e63e808b1ea20d1c263850709d50abe05d82711085) (ReplayFast.packedGroup 6 0x11221b3c0e51c390d465a085cd04da00aa1a6cfc102f10d0e1a18c4a868f359c2be8cc2866f09a4103833705c60c0442e420784d22ccc81882e30126427c0bb8206830715040c1434384da427a043c41b231a1d943158086866f09a438485ed00b5008e78d802285ff19bc03240238ae6008c54342f185fe0bc218fcf0912622cca011c005063e008c1a1801f066d0d0e011801f20d90d062a88e1a863f0c7c01143379f162dd4329431f803e1932011d025066e2a9431c8651063e008a19bc0050ed90c7e174855e863307c414143138a8207c42b2430b8c021afa178c559235908862aa822085c7155c92042b58956130a157c11d0e0d078e00281e2850f00742154275800a3a22098c0430261098e1e5866884430bfc7ac4087810e3fac76d42098a32318a018c3e50061081e06e90c883f309a489783190032007479781f30c5a012a0f9d18d23ea10920d6c39d07322802093c4a31ce9049605f8e20824300640918cc4823f02bc1a8411b9e760ef42e740df9fb645b42e74055824a015205bc0451e9d022e075849680f70fdc1fe84630f4d005e07b8952800b005c03d800505e2191c0d64017802e0d1c04582f31bde2e3c8cc80050c8a02dc8ef8cdf0236088205bc0b7002e022c1a39070816f001400b83470116037c5c7408b802e0d1c799808b016e00145b78b990cba19148a48343021204840f581f91292337c32d85ef09b2084c08f8aa90ece12ec25288471536408453a411f8a46354c4888d50816f001405b80df002e0d1c1da84fe81bf005c32282f116de0d1c045811f024e254c11280de81c713f484340b7802e42ac0024017816e00141a08e1516de022c32f801719be00045a084190c1a110a00bc005068202dc5b7808b2206081c0fc8e1505e6005c14382af096203e4403841704c5005e002834101162dbc88181f91c2a005c4a540b78412022c07180b7000a0d048a49103021204840fc8a5319be07cc109c4b1082e145c0b1818b1daa111a104c74101c7038c05b834c84030eac3f540e38116084c0fc820709da047c2d3800516de038c0458763000a0d0405b84c70a0e48e2071c0b701c6084c0f5820915660bdc25e40e3816e13b41a6808b000a2dbc08f812704ea07e488140df856a3dda045c07b01be038c1798def171e477c66f8f4502360804045864504433b2438686450cba254c00082370aae196c2808bc5212e172a100c07b01be038c8ef80b702d2490a071c0df00f6022c17891490236038c3228953045229647f640e381be01ec04591851e1e038c05b830b2205041e1628a5881c7037c03d80b7020e022c5b782f11e1e452488181090242046c0fc8dc319be038c32e8b6d14a6108c0f9ca7b14e5038e0f5810903e611f4322870d01c62d142e541f3892a1edc28085d31066421c4f841078e82037e06f807b1bde081c5c7920500f6037c6f7810705e63d14100816f0812022c0b68b8f1c4e07cc110865d062647ca110c0df00f6041c6f782f31e8a05bc204808b110a07e45c785ef0cbe1914171833b1d921c3427e823704661254388898916e2340445d89b1059e27ba100c07b0442197406f8201016e0bcc7a28390844301ec04580df1bde081c08382f3044219140b78d6884430cdc100c07b01be37bc10381f9020e2e3c08f8201020e01ec06f8def040e07e47d58b8f023e3a0c72f82f3035602dc7a284bf01160424110901f242a08dc11981c706f647c476a831f06ce06fc917800b18610d9e44b8a4b06ce238219bc0b700f6037c6f7820907fe0bcc7a28b8f0212294c1bd838f037e0cda083c07b01be37bc2458b8f03f2081c1798f45050e12fc04585230c8a1974442820903d625dc08381c7046e3fe4914891115a6256c8108820897f047c6df8dc31f8e0012245c0b700f6037c1798f45171e04240e3837b0a462d2c18f81bf1881079e11b833481bf01ec06f81e7076b022c1788645210e13f44bb833b05aa0ce206fc07b0116122c3228f3301be0bc425f84d5076a084c103883e897f01ec045848b01be13b427f808b095244d4814448b816e122c81b85050a4e0c44276810924360efc6c484bf09ef295453383ab13fd122e8f980de820f022c17889770675037e03d808b01be13b40f38f330c8a041c41f8019178d041e06f807b0116079c32e864509da0bc408f812712a608941098237210e071c27e80e3092a1b5c29185ef020e290c4c48c6e83cf02dc03d808b16de079c276431190963b7206fc07b01160bc406f84f906221974322834312ee0cec19c8229046e3a5c1b780bd120e409a188c4f9016e01ec0458b6f0c6e037c2768109042607ac23e81f905e2486c4bb8311046e13da23ecab308fa2854810848a89f3037c03d808b09f213fe280908689f3037c03d80b701162dbc1c844f786760cd43128e0521ba326a06fc0b700f6022c5b782f109da049c08f8dc301be19140f344ed80f61352275c22504522ce226ace15011503b603680ec897b2abc532448ba466292a23ec5670c3a150425e8a6685130a2455542db85b600aa1ffc9d91372273485289c4876b44ec38688c88767405c821437b86f61f721c7c897036a29ba1bdc7ab0fea22543cf4367a0723f3218fc31f11610cde29e873b16d10c7e42d89b904563f3218cd12f008640c218bc7f30fd10c56323822d1e51098e13185168627)) (q (ReplayFast.packedGroup 6 0x56209ecfd709d5027e06e85070c8a000c04f8dfb007e24648ed40dd8006141c2c981e50c8a122c32e85010636037410682010246047401589530c5a0be416382131fbe0b6c15f841d066a12542f78a591dae3a5c49a80bb05ae26240e586f3031632e458b8d3b17f23bd409e8b7e8427093c12682dd0522170c107827a841b164c26440dd8006141c32280dd12320804126885d1bfe4842100c6450916197427f824715be165c713877d1cad027e04f850683cb470c1e08fc7017e02f40acc36f0b2d03762838003013f164c26485008007000c031c64b0a0e3c8c33440038006027c16f81e50cba141c26382df19f609e491c85fb045a08a458880cf01ba012430e816914b2346c15182d30d7619c46948a030066018a024c4c70a0e012448c83bf1a69037691c8f31175a05643dd409f800619742638507045a027c11d82371fae352c76c857d11a9027e001865d098e141c91c822d044a027a03ecf31175a01f427b409f898e141c30e8d350092160c27b807d175a13fc6438a03140e283a03ec901103e0eac49c4049898e141c0e38c3f0456377c0df82010f69000e0018213045a037484385010c8a027c24a827904520894024817b041a1304091811d226e01f47ef861d057e05a42f782771312296458b8ce71a762fe46a38d211a5e00cc0688073055211440cc8e6680fb125429187070c66290c6fc8b131a56350c198803301a2018c569866f232619ec03e8b7a841b08b406e90870a023f7c79780fa809312540248919226e1fb47ef820d038e48bc12882dd2322171438e8bc9029e0cce57b8561161501260e3849500923f7c30e8b91126a1fb2024c495226e012213dc9350c6503ee24a85230e0e342c6da92271485027e11680dd0452089484380fb013e084e11d81e5846e44e207dc50101ba19148268123023a00ac59788530425027e11680dd210e14043228599013e130407d81e5041b03e442e41e590a608b41148251189e086471f820f00860a3409485cf0ded03ee225804320f5027e11680dd210e14040e38f2f0a461352024c1c70a4608345218b13175e05543f64003845a03741128049092a421c2808003047608dc7eb809f09d6388c091811d098201bc7ef80af016647c45d283c10c9a17140f282bf1c0609ec07d8a3884f71ac463b875b04f63d6a0f2c6450e521ecc0bc409f8a02027c260803f20f5027e0e38fd7046e037432284951e5e1324291820d0c5e1c747f8809f1486353c6448b7b1a5627ac6a1409fa35e18dc2cf85a90f6a1f6a001c22d01ba421c28084b30c8a12541148225013e079427f8123023a1304128802b226e2b7c6ec855f05ca0dfc7ef80b323e20f04001833313120afc3948df886672c5c6468ef5006234ba04fc22d092a08a411281c7066613fc48c809f04a20efc56f82e51c4e47c400186d70b8b306c5a98c3913d630f2199c1c7045a037484385010c8a12541128f2f226e132438386330c562e442f6833309b913ae0c78069833e439a024c0491fae01a48a8844a80d301247eb822d01ba421c2808225087a112c034820e89ab1b5c106cc4312223102024c22d01ba421c2808229044a01240f284ff04a20b940758e1c83cb1914116822909aa1714264800109ba18ac1aa922082b32eb47ef85f117e605640c88193033230fc68d816919c503762838cfc809308a4112804909fe0792024c645045a1664114822500921324106901d0c562a64275922106aa1372024c229044a094417280dd00911c1e2918495062e247c6a146fd88d217da37bc2fd1c111ac670b88ae84e72e741394049809210f2334c01f1a9517c62918d49123e41640888a4d14b51636313858c82b32fcc588831b02b22eb42f880f11f0d193667f8c8b16fa0a045724639995a117465a463797562e9c1e38ba88c67148c2f7898914863542109d07904261ca4386429590ba0a52076c1fd01d918767508fdb077e0e2428b460b9fb6366422045ed967213ac56e824e8b432b1466585a1157d17a60b390588bcf20543f345d3a00e08522e2c645041a122c10a901d0241170e56e921e802f191c00b45ab83e23f12107c20f0929169e08e818e8b4b24648c140ed8c8a08b419a88ff1ec616443858140811b02340764599923241022a9c507098e36c217dc2fb0aa5165e47f909a8b2719142c6c62b0c5e442227ccfdf045a1d643a58335020e454a16dcf2f09523c7c08e821300550afe7978123023a370c16d41fd8c8a19741168de30aa21cbc8848dc505f207f400683f32296093442e8adf09f107f611685510b2217b488482f90c5e1cbc23989bd1bd6007415f8eab238240d47b68a59015e07f227cc551045a191c3c783351d2e13e22c4cf1f1895160e15a89d30246132a2bec8b50b3e236a2b7c2f91e1115b645b81f1120515a66f584488acb0a441264563949e0e74539455f974a2c7a2adc7770055154e0fb87188a4f217442c4505845a1d2a27fc047042913e6323822d183a164200bc0170e9513b690e85d108de3b0226ac24d04a208a41728dd9222d12fe3098446897b44943b8402184ca008225dc08f024112c6047820300d6048c024448b804a0bec112895288fb130c63284ca88870b7c8b2442b88321102204cf7308810ffe10a81d91d190abe15783b5883200aa1ccc48f1c390e461b3806e871f048c854437b9fae) (ReplayFast.packedGroup 6 0x12f207ec16b196603f41d3ccb101ce14cc2968c23071b474465a416b81fa32c4259812f01ce1304655838d09fa1bd421783a715f631fc6568cb70b0e16747388d2d07be05ac307824882d7039c25980fd19621304655838d0dea10bc1d38afb18fe32dc656859d1ce234b409784fd0b0e0f7c73c846f0aea45ec3788f2d02d516761c086d11c8a1aa43718b4318e6090465180d70c0603b21efc3df223620622c3d08d0ec221d21efc59d104d0e9e1ef812f01a200cc003866f0cee1aa4372877107420e9c656837f070632bc65b8fdb0652158465c8c731da2161c708438d8e0e10bc1c6470781fa32c465583df096604bc0738f7515f600cc003866f0d521dc41d08cad070637ac65743df81ce0f1c1ef8cad18fe2bea37ac6f5025e204237ac4d901fa32c4097838d09fa1bd478a87f48deb32ac073843716c2062c8c8438d81fa32c409785070cba0c5a07ec0fd0de2053478b416b808e130409780e71fbe2f442698cb51dae32a419a86491c2209d40b5892c81fb0e34659812f01fa039c2318497196e13f43d8882a8de304bc291891f19690e3607e846309b23d041c684c287af14bc611414d83563b520a1c7b1157d03f6217814d18461bc4659812f1956130c7a086270c5618bc07e858d02862f441eb86f515f600fc1f88a2b196e196c656859509a2202c4c9880e8deb0f14659842f096600cc8be866d0cde1a5c35483a100221bd4267852319690f5e659812f22a2203465683d721d51bc625991cf15f632ac2be80cd0de200cc09780610cde1aa43b883a1195a0dfc74c46f1806604bc1e283ef00c232b40c8c66f0d521dc20a6c42f096604bc0a683c5195637d45e8819107ea0fbc57d8cb7195a00cc3b886c50d9a1b3c06e8677154e32d48e98cb910fe328a0c8cf41232905368a8814d178241920a6c463247a37da097c12f1846071c0978c23030e04bc61181911962053457d86f1174505360c88cb1025e308c0a683f5239e142638391f70a111c1e32e80168def3b1c037414d829a2e8c01f800518b204bc379c18718450536659814d0b251bc60a590ff17a106460c8812f038e308a0c8c191025e062461146bba3ae45c2358cf79049d1aae32e8a1e832306446554633857211bc73941c58196395403f41918322070e1ee8cb683232d840e1863305922bec0268437019604bc61186691cee19bc33b86710cf61b9474d86f1090a05ec13c85fb038a467c0c88ca922be1cc414145f18d9a17c233fd02317a1070e3198b610482070c639466988aa114c65c887f1969070e0978c23033e32dc2b08437006e070c74d867d038a1aac364818716860e9c5d18013022207d20e1c12f1846067c07381c28c6732dc5b08437019604bc61180e71946180c0cf8633090a1b8433d81c31d3518ce23c8451089e114c6568caf196a0e1c22581e0825f039c3198afb1fbe2f440a8814919662e8c63f803f239e32b46558cb107020f1c00280d501f204a4097817b031612cc5b0864f886e19fa108ccad197234b47a985fd042119362f08cb08c6f0014096463380ba06cc7ef91aa8c3b001409745f18cee00b22f6c5311961040608090228bc314c465a45d38a6632c22e2c5331845157e73e8c228653115419440e7a3e2157c6588cb50a62308c07080e7049d170e34185978326164e7ef8bd08b1f0f6465b457d87ca32da2afc0e501d6093a27fc197032a32d48ae8ca889f302547e044f784a63c1a26ac5910b2a11cc6c944c78aa21862123c24723a909be13787ee830b260c0c2445f8112447c896426184c20a5a20ec93d165d0ef66a8921317f10ee61dc8837212223f21dcc71f120a217a03ec07d1321088e3fb847f1051078628990e080b7088c0f0805a865f0cbc483434d803643ea1a4c0731d5d0cc61d48331047609046968c8b196e2bfc6a94331962e15dc58a43298bfa1212188c02b14f222f2181c1231b7d0b762a48643242d0b0e26684d3182d03ee26586271fa612ac25684a90c5e18ac27e8889233a163c16191431fa646742c79023038e1784832844b0cb213ac07d42db86520d2216bc64f0c6a285a09bc0f1026d0b4e66484cf17a50afe029807508ae391a148c59b074509ee0c7827781f243a2137c1b710ad091e0db8798845743542644213800a0d22100c0b10176072c0c7415382a2054c57a404183b20804002804104de02c405d80bf1dc2125c75a81e5203a00641a640418cba13cc02041fd87d23b143c1404183b2080400284ff02d20794020801d0cba435c0fe81eb0206067c109822b0bc20ef438891f7206e1f94510422b83ca01041298615059208fc0f59137050622da109c1b3000a11e47c78dbd0b9618ac2e990370a7907f60fe820d82c21242100c001173907f60ec88cf135a3ad40f2406380c60f2c1f28aec83cb0764002821482b3175c181413d8c4e196a076c3c72349037634b86cf09a61174435874481433f4c5d28ecd0bed027e22f8bb880fb2fec0504063989a0f645754049942206b44f940179fa64192001c06309f2005c001807d0212027c26380492472163430e8169098634a4188898b140600fc1c8409f802e421a03ed087098e48e403e861d1a69005e00185070a02191432e809f03fa03b410680170c5a38bc8a9888907722be204fc0030a0e191428080dd013e04f401f811d00de254c05880af05f2))) (q (q (ReplayFast.packedGroup 6 0x1c33686970e8a1bca0bac0fd174603bc078867e82d7026c5b08cab0026039c01e806f078a0fcc6568cb7070211440b5859d0e2a0ebc696846f1d8205d465486970336328c30182a30d7e09e47e7419b825e039c319887f17a21d1465a4175870203f45d180390d8a1b7c5a183a318e6166c12080ed01ae328a0b5c09b16c200f42178afc819f0fd4284409b995603f45d1812f00462f440789181196a026c0678cad0c721d1426986a10db23aa4082c3cb196d033e8b780128137004c0118bd1230232d40cd80fd174603c40278071195600e409780e71962032c04d8453195a11ac6f589c3078a0fcc14e836d0e0d026e1e3845101331d1426986a10db23aa2011c0ff2045004e0b58b611966039c0118cb1013632d423685130356030414e8cab07b6004c0bd874902ea006401381050132025c8e38f09085e09e46f382b71972328c22a830a8027008c6588cb302d62d8404d8cb508da144c65583db01fa2e8c25b80390356039c060812f019e2f440788e930d1a1a5435986cf0d9a433c6568dd522aa10bc1d0801303c230dc0c485c483c316dc14e834b04d6097465040cf813632d40d5851308da039c07f8e251d721dcc84d409b8c96008e0b58b610806039c21f809b196a008c0bd8ee915f6177c066864e804707bc07e8f3101ce05ac5b0809b196a10fc2318cb308062e8c0f08ee9212a2bec2ef8cab0046033c25b8871194619747c041e181ce05ac5b0809b196a078465941ef81ce05ac5b0809b196a32cc5e681e183120f5a04dc43f0a2606ac0f08429004e00742ab81790136392c786416b82d6308c37586f282d7100c0b5861d230232d20b5c16b070e374c0b58cab08d632cc65881c5086e05ec6f08bd103de087c65a41ef8196114c26786f082d732ac6568cb303de13ec5e884d101fa2e8c25b83c902d61c2a27dc0e703421bda0f7ccad196603f45d1812f078a07bc23c8cab196e12dc3858bd11eba32d42668fdd0daa1b1c27d801f1ea11c2e65680fd174606cc29c90d11be23f720f7ccb3196246040f746eb8a5e32ca30ecafb018a177e6598caf0c3a32cc07e8ba315f600bc09780e708c61c2c24b83c500c219b436786970dd643445e8846301ce126c6598cab1fba32b444083d70b6e17ec0738e73053a179465c84610bbd1c2e07e8ba3005e04bc073842f087e2d8465583e30abe05ec0be864f9d2a308a0f7c52d196907166588cab038632c46558e9b0cfa1a440978ebf15f603f45d180350e1632cc32784b30e2a04540e28cad07e614020e2ce9b0cfa1b247228679086e01c402981c5070239c41d1866103de408238ac0fd174603c42c9464f9d3619f434880cb006a193c00881168e173a6c33e8691019612dc74980110c9d07162288437078e0712378c07101fa2e8c09780e701e2066c3428139053a1a644e1867b0e02308a213c0fd17460c9c34c867b0e0210d4655412b887e1bc45b0867d0cf601c4063869b22b604ac0d58513176904ae656805301fa2e8c09780e7196a18e40cb85870d0604e414e8bd1034e38fa04ec46301ce02743858afa813b32b423180fd174604bc073805d0e1e19b433986cf0d4e04ac0bd817d16c202645e6809d003a144c7da8427196a03745e881a71dce3d4471f82690e4d04ae231812f01ce32ac24d8cb7154e32e430884ff058a328c71f81c102551c3e07e805f17451c2e1fa84968de303f45d1842f087e1c045b042c5825e0ae41628ca31952070606981c08b0f134c2c94503845e093a1efc3f31d490a46659821187c232da0d4c03322f904ae0d48ca881fb04bc07e83df078a0844655812b0b0e05ec281842f087e2d8401b855f15f60fc41488cad17a21bc403f867901ba1bce2948cb48de308442c38503025610fc5b080c70de5157e87680c51d75140e108812b08c6039c24d80fd0abe140c659455fa39e2f02095ccab07be0f1407e8caf0abe03dc1488afb196e1bc40958043008e1c2c5b046f1995603f42af829115f600cc65783df078a04bc0bd86f116c243b406284351d751bc62af80f701fa00143fc455f97a232bc65583df078a32dc2af8cb30de2010c01f804716c22bec385cc730ac2368a2afccab04220f7c09791cf07de2bec656845723ba08441ef83ef195a115c8e78afb196e01d465584d3196a119c2af8467009e04bc07380cd03261abc33687098d721bfe14e81ab01811bc65e8821107be03f437f84cf09a232d4656846707e21bc426c921b14a6378c1e146f195f61bc465746ff995e32ac10883df078a1c241f88cad219a1b4433d870b02f6061c0c58c2316c200dc06386fe8e1703f49024709995e03f457d86f124091c1e57d812f00c91bc6655812f02f63af437845038cba294a108c211196632c42998c230a0632d40d286f581ce072a325ccb30c3b14b46584503996208442968cb2852303dc01f861c842332c41ef83c501fa04bc0738291184632ac37a8afb18fe32b465b8005070204b48748531196a140c32582110a46379c0b48ca911fe24b237ac587025e32ac0bd8ebf0de3062c5b0458781fa18da148ccb119560f7c1e280fd01ce161c57d8c7f195a32dc002838108a204b40bd818d16c200dc21b8e9b038a167433e8e710d920a422c3c1c7025e05ec0c68ebf16c112f633886af196d0f7e1ef80fd0f6e32ca1efc0fd0a0105ae8bd8037086e) (ReplayFast.packedGroup 6 0x4c657800908b2065c03a812f0046025c0dc80a315f6013425e8e468147028c5b08ff30029025e011812f012e1e5a051c00b1956004c657800908b2065c03a80fd1746031c0be8435017605aa04bc0fd0e6e1322011c015036603f40118ff3031d008e00580fd174632ac01c8013195e002422c819700ea04bc57d80cd1c610056659852f0011002e0058afb0012005401180e700821fc465640418b0e0022011c3f107ea32b42668cb28017028c14e80fd174632ac01c8013195e002422c812f0016008c1e280610cda025c6568c0901ba2f4402081a7196e328c7268d2c812f03f45d180e707de119465990d117a2069c0604023995615f402e809701fa32ac00480e7014a32b42328022814b04bc07e8ba30072028c030866d053a004c65784590752302406e857517a20104651809d0c221bf204ecd2d196d025e57d8cab01fa2e8c0978cb3096e0f8c26587e2802b00542c9404181ce0a8c1528ca91d0e32e200ac0a5053a004c6578cab070603f45d18039001211640cb8075025e03c419380150d321b740058afb084e2d8404e80a719460a7c04b8ca104920a3c020866a814f00f40e78013195e090463981d319420a347bd8271085e16dc206409d81fa2e8c0788013195e116409783c507e2026465640978012039c1528cb908d214bc24e83f51965002e34e86730e1d00266558cb5013a004c6578009089e32c422d8cb9012e32cc07e8ba3016e2bec017917d0ce61a9c33786a90cda1acc053844d01ce12dc1c183a1085e10d42028b610356002c0608e4d19420b14651817b1eaa425463940b7996a02740098caf0012115c656844f1962025c65980fd17460fc465584b7016e06bc7508e991bc6009c7ea8cb713fe007c0a340b781fa2e8c65984b7002632bc0978bd101e23f5c0ba8b60812f32cc1088caa801332ac04e8cb30422041465c80ff1952065404e8cb3196a004c657807501fa2e8c073800915f600bc06680ed025500260828cb901fe32a465a80e7016e002404b80eda3ae06ac0054009813a32cc0098caf01fa2e8c027800917a203b46588cab096e10c40cd40ed80a632b465980fd17460fc474c8cab1faa12dc3a940b7813a32cc07e8ba3025e034c6518cb7048231cc2b98cab0ac2132c25b87fc812f32d40828cb908ea03fc6548195013a32cc0098caf00ea039c34186890d7219ec35e86a301da2d8401e80b702f6025c13c81ab01820ae41688ca2816f06540098caf00ea1a0c33d86b90d4603b45b08e470d9204bc0e08ca3196e02dc65540ed832a03f45d1812f02fa03b477881c104f2284c6514105820a32aa095c04d06da45f2082c0ff19520ac40ca809d1966004c657807501fa2e8c25b810515f604ac027800900a62f446568199033610c465884cb07e21d4a0cdc013195e0e0c07e8ba3007204bc1d086c50d961b6c349840b022e142c0bd9066833302741484175886a0cf2095c09d19660844095416ba2521a0a095c013195e01d404e8cb301fe32a40ca82b1020a2bec07e8ba3096e04ac06a80c701a632c45b08ca3196e02dc36286cf154e32b41f8824118e615cc26589f8816f004c657838301fa2e8c25b803923f60e842b0842f016e31ca095c013195e01d40ca82b1020a2bec1c180fd174612dc01c812f1c8e1a0c77d86910d921ab435183a1085e10d45b0803d1dd203640bd827903823a4c651800f1ef6096c6504105809a0f8c066836d035103fe04e8cb3196a004c65780e7036204142338f61194232ac1c1812b15f601341f180cd035219b433886db1bce32e41a486fb0326142c5e88e2501fe1dcc75c412b996a039c0958de7197104ae65a81b101ce04142338f61013a39bc6518ca10556004c65785b90baa03f45d18cb3195612dc65b83e10bfe04ac65683f10996173c4fd412b954e15dc2ee4105813a174c659409d813a32d404d8cad020a32aa04ec09d196903b607e8ba302fa071204ec09d002632bc04d8cad070a115c655812b075e05ac07680cd01a6328c10c833081db05ac2338013195e026c6568457070a027465580ed00a601d407385970dfe1a0a0b5c013195e026c6568457070a027465580ed0dc204ac1d7805300ea32c406a90df0b8617ec2ba829d0bb63cfc65c412b813a004c657809b195a0e1422b86d101db1b740098caf01ce03b46588467092e10bc769840a81db1b747698e5c813b004c657809b195a115c0298075025e039c655809d08ce0fd457d8cb7019a30243578d2d0cda13fc384409d813632ac0098caf196210c406a8cad196e06ac04e80ed0dc61b8472286dd1ce23974696850b1c95027607386030bfa328c38d8cb8813711c42784023893a0eec8c18ffa802703f45d180130046308c04d8b6102fa07148b7809b16c2008c61180fd174605f40e28cab0072004c097809d085e04ac57d8fb50abd02ee0978702813714a404d843f1962008c2f08c22813714a40118c230c9a008c611801322de0272011c0fd174632ac01c801301ce026c5b0802308c610fc8e58e39093632b41e283f5196e183465c8aa715f604bc153402381ce32c40118cad08d6270c073812f196205ac0118cad08d63f6c0ba8bd119562bec0038671017632c457d80d1009a039c3588ca90332093c3348e3d22be32820bac1a1028a140c739402382ea008c5e8417582ea04bc655816b15f6)) (q (ReplayFast.packedGroup 6 0x435c7318a371f6e402c15c90b7050d06c60e181d303822cbc20e865d00ea118c71f8367209a06c479c8fb722ca011c1ab9119143229dc3868fc70c86195c0eb40758ec2111c600807483a707043b084f900eb01d403987811dfa1e220e0c65d0381073e3bf807500e61444792873e838b370c8c641c38cba02540e0c07500e21e2c780875e837309a43b28e430b9d056e31584ad095212ac0ad81f3097600aa0dbc441089602441da40cb9c0609ca053c867037626e2040c0cb0866029c04041b181d6083a0adc0290ab2099c0ad41a99872310c2b08c1a834f090c0f3415b8b9a30d42e8415398d2054c0ad41a599ea345c1ba8c3a8337278c83088968333008400041958996130c7f083028097076c0ec804a8313132c01f847c82eb02c4730417389c213943f6415b95c6056c5e1416d9ca61f3a028c05121e100260048b4682d70efc1e08029069d052e2d283ba828f166c2cf8a1e8277301c594814f18ad04e65488534825f04bc3c981bb0f4504be0df81b7105904ae088884e820f05941718dc3213e390c2e64105832e118466e409d813a06246fb40ff868a00140718002813307ac6f4406380c6026204ec19f0139020e041879a81db052c33140e78aaa07fa06ec1f70441036680d894281a317ac8c340cf8aae228a064c0c9140902ee5088959017615aa064cf1b144102ee06480bb060a13cc2b981eb061a042415083b8817715cc2a48eb50bde262431280c901760be410280cf01a2354c680801f04662afc8e18a9281a308fc11a8d13003e2afc7f88d06819f287c06789b3059e22d2067c01f05ad032605d8eb50ae619741a28a1f0c8a0814340835b136a3bac45b40bb8ae607ac724898c816f1dcc2b740a585b20982051c7ab113e0444462409d831235aa04ccc5f18aa0f3457a4097812e13f441540979d86223a041c03d132901867e080231e5d0166083833e807b127c041865d000a00f40b48061012e11040b6844908f2123430984910cd601141258e03058201641ac409780c2001412c801d238d018600280608107001424f8f2f23da020c02185130891020e24f8061807a05a40418f7680b318bc02c851900c1021e69690d88107096420d8417238d0186793911c80b340dc29a403d807a13c416f803d08ea122430a404185360a4c0498265005500f601e816f0a2e12bc02080930ab501060b68447097e0984248403d810e001412c40319d021e14264402f81b209ea011c04301f2062c094401989ee28da00ac029003a0852009c08f052d002e104920321410026239846907ed001e6558019078a03f45d1801515f600bc09782ff01fa2e8c0038cb3096e04bc00a8afb002632bc1c18019005e0f1465b803118e6002461180e70d520e84217843516c2062484a400780320f1407e8ba3002a2bec017800b0012308c0098caf00ea04bc07383ef196232dc65580d1000e10c41c18ee50cda19dc2b086db0dca31cc8b48e5d1dee0ca42db850b194632e41458e0108e63b0465a8ca90a3e1aea00cc019195600542be8afa803304bc3f64015803232cc00a83a680330054658800b002604bc1f98fd719562dc422281c30fc100560048c2301fa033c07e8ba3196632ac25b800b07e211940738cb716020f8426587b113fd002e0048c230016068437a400b995a002461180e717a2002c269838c8017005400580fd17462f440788013195e32b41c2845700a6002461180750046433401e86990dba19ec3ab840d0a1616dc00c817b03122d8401a807f0192020c3328ca304f2073c12a8893194100660048c23033e0f140b980191be500f60098caf195a2f440058023070a115c1d880fd174603c409780e70e8a448465a8ca91bce0272011c0fd174603c40098caf070a115c09780e70da21b5436e869d081a04ec3a29121063632d46548de706e63eca00acbd1195a004c65780fd174604bc57d802f002a3ed401190cc802b2bec0058bd1195a134c65a858f0012308c0d280fd174600bc0098caf195a0e1422b812f002a32c406880610cda19dc36786db0dca43bc3ab840d090a175c2858e4b197100560048f5d1845002e07e8ba317a203c40098caf195a115c0048c23025e10bc0058cb1195610d45b080151f6a02647ae8cb480471b5436c869d0cee016409c40158012308c01e8afc8017004c65784311955002600485ed0012065c0098caf01fa2e8c0978cab0072002c00a8023078a0fd41f78afb195a03340308671057d008e00a800b195600240098caf01fa2e8c05b802316c2031c21a87010cfa19e433d851b0d363df40518327009a32b45e88afb08ca069c1ef4023802a008c65680411fe63ed2011c0230966029400a4041801600240cb8013195e025c15f8e45008102de01184b3002a002c0098caf19560e0c0048459032e02946568097057e028c72286dd08160e5c020c0412199029607380a4814f42fc20540a588ca3ff2051c00b002632bc0048459032e01d402980970d05008e00a800b002632bc655838301fa2e8c01c800908b2065c03a80e70046125424e842f08ca32b402980971c8e1a0c364867b07421c047da8ff316c1025e00a80c7019a2d847f98afa8047008c0d3878717a2025c06986131945025e07e8ba301e2013c217800b002632bc6558383001211640cb8075025e1a1434186dd0a36102a011c00b1956) (ReplayFast.packedGroup 6 0xb8489340738f9a0d1a00fc01f00e505f6002891c8043008434341558042098a08cc02110a9045e0108cdc815700840554115804238ca082c021217903d60108f7e81e7008433240ed80421ad206ec9b510c604341848e5305ce0c7c4c640c791f6239a056c9db1516271a054c1771dad022e0ad84c880e31d8439a405f94fa1d34551808b1412017c83180a913aa01c44b88005125e148c05680c711a2204c09a815d1c16139444189a309623d448448c15182e037448840c78e9a2a8c0458a0900be418c54d8005125e01c444e8970815b1d3432e8aa280bf204c52d800500be24ba054c005125e01c44b8874d1546022c50484fd0dd101c63a68aa30116282403880e314b5022e0548aa30116370405689708153204c4ea865d1542022c0df903e8117204c2738a7c80e301c4002892e80e3204c02fcfe314f9014663b916104fe31ea008c04500e1003e0aa817d006a302c02f866f0cf61a3c380801100a2116481d81db04fe003a028c02100220f140ec8105032e05f4063805f0a6219bc33d8701085e302c01a86a50cda38dc165837703c2014405480ed1a02022c2328d5307b234ea054c1ff17b202a40eb8cd081530f140458465047233341ec8cd8801f017c337867b032e05f43808c0b006a1a9400883c503b20414298842f0d1e19b471a86970d82013422680a90a421164193903b022e0464783800f03de0ddc1b2831b01ea03cc10e85751ea2067207ac04d02fa302c0cb80350d4a017c336866f0d1e19ec38085310022116481d811903de11341e281d9020a10bc076808b1a0103ce1e281ff01163d446094011804204140cb817d018e017c298866f0cf61c0429786750dce199c347866d1c6a302c01a86a50ce2073c08a81190022003c07880f501e612e44e88609086a07d40ea837704fa0b2c2df8e3108ba14840f38323064218f410e41e79c6a086c0f641d5832e1a9429886091c6a1b04359804d1dbe0a0c8af845d0a42079c1ae825703aa07b60f682090ca216d42c042098c2e18d42da857e83db16bc2a386530c82188a0f3c2a904ba0d947d485bb043a185c19241cf832e05f4063805f0a62073c0ec81050cde19ec380868f0d5219b43608c0b006a1a9402681ef06ee078410481e704fe0aa47248e4106c9079e18c828303da079a104c53108723df415681ff17b2075c66341ff97d2075c65341e783ce004408583a483cf00840f3811683df0084063817d006a0a0416581db060e3df408582ed0872079e1c9866083b30084082819702fa031c02f85310cde19ec380868f0cda302c01a86a5009a0764140827d059638c47be852103b640ec2df8439073a0e4c0f38115199e0bb418341e7821600144a08eb5150d076e08b811901e60c1a0ecc17d0a62302c13c81d901da073c5098cff07ca33ca0ecc03502fa065c352837703b205f46058279032e00d43528a1303c2041402f85310cde19ec380852f0cda3f7c11c8609047e076a0f0c19702fa017c3368697006a1a9419386f90a420d8c71b41db9c6a01340638c1117aa2f2c1568fd91efa3704361843883b3065c0be80c700be14c4337867b0e0210bc297866d0d2e00d4352867103b2076c22e852108b20c9c0f08d0517ce34246ea85151ea20cac7ed41e19fbe2f945f18be107de2c8c24a41db80421a5c0268e3700a2457c1b18c9f026e075c5ed41d98042017c337867b0e0210bc0cb80c70cda01340ec82ad00a21a7c7be845d1fbe2f8c5f08387219507660cb817d00be19b434b8c0b04f200d435281e108ba148419381d903b60c6c6e38f51179d07860cb817d00be19bc33d87010cda1a5c60580350d4a38dc1b1813703c209e470185c703ae2f8c21a8bde83b7076c0f0cfdf1e39076e23981df1b963d942c58357065d07666528be103af0cb47a841058042065c0be805f006a1a94338804d08c204140ec8e36839f03b40cb817d181600d435281cf0596075c0ecc2b106ed075e13c805f0a5e0b2c0eb80a90cda1b6c063803503b234041bb82ad0552001c66d8e030b6e171c8ba8cf719ea3bcc1c2851b081d076614e827901d6184c17241d799f60ddc50982b11a99073e01080ed032e05f4063805f0cde19ec380842f0a5e19b434b80350d4a302c13c804d00ee38c47be846108ba148419381cf1a6a34fc6a683871426432c5bc41cf83ae07646988609039e10e20ecc3ef1409075e5f783ef0fd9073e13c8077140a0fbc69d8d3914263d4400f86c315c2471464140ed8042065c0be80c700be19bc33d87010cea1b9c3368697181600d4352804d00ee073c0768e311efa118422e85211a7a1824699832717e230147a8801f1fb615d42d940ed85960ddc1b180ed03a73f7c5f841cf80be19bc33d870102fa302c0cb80350d4a09e403b83c503a60b2c0e7837683a7008402f866d009a031c01a81971c623df422e8d3d1bd634ca0e7c2ad05520ac40038ce11a8e380c2e38b708387132c283806b087907061e180868363353c2bd8d36833b116422e8c0f1e763032058c1610395008601080758f6201ce0ce86528043008477f875080431c8c010879080e310fc79a4021804219743c58725050a1d42010c02103a6073a010c1d30386070403a816113ea07040e1807100e600841aa8fb716ce2d8c767865916a214bc5b240218042070c0e981c100ea1d840d880b1017e)))) (q (q (q (ReplayFast.packedGroup 6 0x448a08fc90c4e18ac87c8047095a13f41a6813103120034018865d0956128408491bf00be418c898844b0892100c7348de3005a08e414d8039123e143201cc1c700be1dd401c90590a1900e602f8f9b1b6e22344b5402da2ee092c14c82ee802b251c17589ae80230054008800d0a4600e41b5802c807331f45a5402d8426107c68e4015802200540168399001a1324820862b095a00e421e8043012a00041a18e4306a1010e0c78a99068609b42764039873202c4854402d802a004408e8123003e160c181802b0336025400084190856370c4df401f82460034014818b153209b408340158022148c00680151696084c90681c7188100560068c7c8023197c79780cb0931003600f8005001a0054030812b01c6004422089ad08561f540168abf07860fec2918b4b007218ac3d78dc2807300e4264811d036e089466a85c703d2090c0e740398c4e36fc112848b19aa090c2e381e8805b100c02f80e306822d2c250850c802300b400683ef098e00b41f783f5091a0014006801500c2038c415812b073204e475a8039099218ac021843d044a0bec177824b07fe079400882012441010e00280610122048201cc109023a048c6e182af00be001411282fb05de00e2016c005001a005403080e3025620ac26184cb0b061284315810905f600b424682ef0086017c5a5877b1789010e112805f000a039c1f880398106092a016c00d0256038c01683150cbd00b615a9144802b003400280610a46038c00a803900862afc90681c716960014016818907e608f462e8c6d0af6309a016c4b3078a2bcc0118c53006610bc2248b591fb600b40c88c5c808700140068039069a1664071831b078a15d42a88647045a205c88585231696011c021920d038e2bcc6138c1f16b203140e8403981c60edc265401580be038c41584b3085e0f1400a84cb099248340e38627095a163461c8b95091608b401c81c301162e4461d8141035e1dc462086c50a3a146c3678ea8802b038c002800d0b3220ac259842f078a042402c84d9098248340e38c39002a010c094834101de03dc0458c3b00ee01740af408b87de448a03bcae700662eec18d87710d8a1a5c09f852315a5005661c84b3085e0f142258b5307ea0fbc01b8ae7002a30ea02cc0050b32130c0c4858d045a39a200ac5f10ee1003600680e3002a2d2c90680590e56132a02cc005001a038c00a920d0b322a64021847d09b22d2c29b4015800a00342cc80e310563f7c90681c7002a1894323856b128e01643b181e080b33cbc25480f9000a414c42e806b008612642f79179184231c409d856115650056002800d038e038c90684a91e5e01dc7d18413069a3f7c7a08599002a1d8402c80cb08960fbc06c808b057a296407c82b70529036611682bb0be645e43d4829504723112045d0c3157e17bc8bc8c2918c2022c61540cb800a008a02cc761000a3f7c2548f2f091a126416f80430c2a3be4479858500b10056002800d01c6483479780150046126200ac0e3000a0362006c1e7093200340c58f2e801b038c0f3848d165e42340028e7900ee148c5a58dfd07f600340658ce51a9e34ac14485611912090400a8ffe801b123412290191f2a1754216800d0b41079e071865e810707ac18681ec80ef038c03b8083012a066e24c865e8107001407185990106197a03bc0e303ce017c00280010b322a6403b819b0107020c73c419ba41a20ac0f781f30e7637740cd41f38766232a0f7cdc9139907b64938dd111ed079e0718005007a000490680d983c2227c06c88f710ca21020f0c0e31e5e042425481e703c2278c4c1819a83cf22c40bf883083c3038c39c873b13b2265c2b941db80da123c20041d99c4e050425684c883af15bc13480b71bce48fa0eac465029506f62b4846512dd06b649a8048828f168c024414389ea012209cc2f90ee60d641358161018104ae243912a81ff0e6c02440dd83761d1c1f3853881af15bc0f983691091032606b81bd0a7902ee1ed8048811715ec0a1404983aa022c024831b019202ec2ae80fe811700144818a0120a21fb2024c9b5000a0324355890312b20ba418389030116218c06e8049142225647d7856c81bb240c0458863009228444ac82e913e611fc1838f9b03d615b40849111131a037409587ec81bb04e40b48a4280932564174804920e63fba045c1ad12b1012650b87ed028e022c4ac800512060ba44da80491436032432e8a1f21060c1c12981eb201e42d2045c31b000a240c05d80491436051c064865d02b2287a024c147136a076402482f9063e075c50880c903d640843554049800a240c0eb8a11028e03244c682eb0cba287c810905f061207ac08480dd0032022c02440dd800a240c06e87ec83b32564002890305d226d431e81d71422051c0ec8a1f20be3d247cd84b5094204242648a0083b300144818e4103d6272c888898c83af152c0a3c1d7028e157400289031e161cb405d41d78192051c32e8a1f136a22dc16781d7000a256448181ad10c60004886898c83af157418d80050176240a0a3ca11019207540a388b683ab00144814147862619740a341ad9f3a1fb2095ca01035a04aa05cc089011e15bc3b991f502ca370a028cc7700a22d6c5b5407d899a2cc2039c07d151e01cc05c41cf8362001a093c63b024d06ae01e808304b210440d58524833b) (ReplayFast.packedGroup 6 0x18630f80608043043400280d100ea07441ce80210315018607b81f100c1009606880130002001401c802501a60262012c0250052156405240d380ea028c07b8dbf0e71034604c8039039e3b4c06880090aa50346004865f002600040eb80d1207a440413684190b12189c317919d0b910296015826d243a174423787128147004c09e402180260c142598039094a00840c780a31725008644e802106b6029408d4021807207c472084a506f20ddc742830d060e034c165839f072a042c08884b70c360bb47b58e2b032e11645b98021022a135c0da40a585f200e4009817b06b2094c052807503e23a1418c8f6b073a0e7c1ca82cd1c564034000845900fe16dc86040a580261cd204cc013011a043409e801300023ad403a85ab03cd022672d803880ab129c5668e6b0321004e3b0807500260294098865f007a343c06c85430072015407b901f04a63e4202ac0d9060a04240fc40138072015406c8013011200f478490b705ce178c2f2816101320182009c761014a04c409c81f505ee09a40b28605234e1754164801314390296052865e80ab07843b0807500aa04c40528159027101562db8761080e070c0fc8055021107e608684a5039e37320e1c5b700ea07842a081c30b7507d623f8138814b0254052820d165d07be07f807483db03fc68141df81ee044c073414997e2052461e41db918605dc24e41d783c2031403a41ab835635120e7c51b023901961e2806480cf0f1403341b7878a06da0e6c3c5075d072e1e283ac80930f1c02441c987a201220dcc483009106c61e7804883570f4c02441a387d601220cec3d9009106361f1804882f30f54024416f87ba01220b4c3cb0091058e1f28048821f120402440fd87da012206ec3ab0091036e2d4804881af142c0bc405f8836017a065c16300bd02e628a805e8153108c02f40a782de017a040c44f0101016e0ef805a812f1024024405b844a016a049c10f03cd011e02381e6811b001407b4089807a42ea03ec07d011a022470f408d8aee0b0a03ec07d1c3e133c6d0408985a6133c2bc8d9e80c7018c024407987ee20cc024407787d20122025c005008100f601e804b000a003409d404b86aa40f40f0807706d2012c8b2903105c21b4c11981d705ea31e42ab85cf01be10840e78cd480970d5401e804b00ee02e40fc8079008a47c40448f1702de108c2ad4089807a0d54025807701720da475982a101ad01de1aa803d009605dc461844300f205a40dc8077084901e684a81f880ef40f47ed80a90c92078401484ab08461c348d484c9039e0bcc16d81b101f9012e81e81e10012012403b81eb0ec2248c03a403d86aa415c01e835500963ad481e81e100ea15040f581db0acd012e0f5803d06b603643b0804b02d2017c08690af0261018618380f6809701d404490090e0900f60028355007a3edc309804a807b00f4049848d00c20b7c30a8e8f04b21102030c09300f2123416f808d0c2a0184721409386aa024c0e680748127012401e809300bd01de0ce8077040d024e1ad8a490e0902260538379031501e616f80790346338a03cc76100ea068c0449165052e03641298543039603a403c40898126068c04481ca8127068c0e480e901b60a5c8b2825301b21d8403a854300f301e42de404b933a06ac4bd400d8ec2036403a81090082025c2a1809300920034270804a812f14648f681ce8127010404b8f410125025e26c8869012d00360c6800d019603745834093839e047402f81ed01b1012e29b8b4f014d0106084803d0a46096422480930882184c0f780250052012c02041ef801236fc3904109821207bc01e852304b241e20f7c1090242004407b410981ee03643b080750a8607bc00a8131060e0c240f5810905be0a4c1298f91011507ce0df81e683df036408e816900be073c0f6c4a71b9a04c20f4c57300e906160dd818480eb01d4559401580ea00520f3c0751055029e03a80a6814701d405141e580ea48320f0c075157d076e03a856283a301d448541cf80ea2d2a0e1c07522f106de03a85b0836b01d43b741af80ea1e320cdc075133d064603a895c831f01d445c418d80ea28c20c5c0751371059e03a88f682bf01d448d413f80ea231209ec07511c904ee03a89e6827301d4563413180ea293a090c075135d047603a8a96823701d44bf410d80ea29ca083c075133103de03a894681df01d442840e780ea226206cc0751589032e03a8878818b167c02440b782ce017a05ac0951e722cbc62782df041d02c6254805e813f0be4318409183fa0122045cf2f00bd020e115863080ef343c13480b703ae0b8c08d84150bc6122423b406185f209a405b88430e4e178c541405d85c6217202cc51700bd011e0da810d0309010e05a8e48807305a402f4031928a20a454a802d9fc629c200fc53b07f2012200cc7110091004672481eb0031003603a89cc8013001400884fd1f92189c006802d0072076c00f8031237e18ac25091410212160c00482270d164734021847907e2011c2249079031a3adc12581eb06d60c343de9059013e41dc4d040478806144402f4043802220d48a04009802213f47e4801f001a00c48df85230956017c32e8e69048608f40ca800900860fc4891404386d601cc4d088b30a36335201cc01109fa04f47e4401f802245040918fc9095646fc00f8c4a805b)) (q (ReplayFast.packedGroup 6 0x1ada069d0931fa6034c07489c281a73f4c03480d3078201e2069cfd32126034c20040e3846e08ec5cf40e190da047c7c18e3f00b103666f58ea100b1035e4298ed5093a118c02c40d381c2270a068c03b0c4a15aa03ec57912f101ce2bb91b480530dac0394023856623e200dc0290036008a039c0731166268403e8cd4819f02cc06780e500520eec03c40cf819e00a404840cf816600a41dd80ca818f031c72489868197013434540c3803e130c238862f233902e61b580b91b1a355c6ce914e81730dac05c8d73031a2c6205cd14f01fe22b2006c0fb001902be16e800c814f418c0064093a10e0032041cb01001901fe815800c80d3378c00640658cae0032029c64500190136321800c808b13f4006403b8cb6003201bc659001900ce04c886e804b02643cb402386860662007c037001e01b4065800d001e00dc0348005004a1ef46a280331a8601143e7803b210e0fcc0118d271a6602dc753804d1fbe134c5f8404d90121584724404580d200e4011403b804a24b48f24033987a13c40e9800d001e00dc022908707e634cc0298d270702197418d80331756113405f819301e21be401d86a10d3633e436c8117039607346a384d30aea3cfc6a1404580d200940bb8d19125a00e436b4033806e003c0358069004a001401981771a3224b40538039025100ce00680e321d202dc31b400f806e003c1fd4023838e1b5c61e400f8136003401b8069080219540128b0f1a4e00cc03286750dce13f400287bd1a8a350c0118fdb070e15d40db8561190a39243e7804d03ba029c01c802b1ece071c0228bab187a003c5bb404d80d202e2011c00d1a86197401b8025161e01a42008d270066019433686db0d2e19bc27e804d000a34f42208059070611647ef862b0816103c5f8856b16e216dc8018023013a2eac61e80f1026e03347be80f30bb2085c6a39167000d01a60128917012500de01280371a8a37ac6938163161e3f5c2208b710fed00de6998d4502d2349a012c07f187a009401b80211a15009603f8c3d034200dc58780690282009c7e983bb004901fe01b807e80d300dc0348083038e02bc0c38d0a815f00348498fd31cfe45ac322914b0202241a041c037187a01fe7ef84e280d30fec01bc00d000a01a40678fdf02922eac01b84fd04ed00ee1c08d45048208ec64280070ac200ec2bd80f50dda06da01bc00d000a3f5c5bb80cf00d23f7c0a48bab0a02349c01b84c1007e46ec67c8f75018602cc0578bf1009e30f46a2852b02d2350c69983bb0782052c6f580270c86020c0bd808516e234f406b807f08b20d4c33c81191a31033e0068069187a35040a8815717e22eac8438e8081973f4c84989c28193043c48740c1837e043c0a1853c8147043c29e4055801a015432e8a70813302644b48a57100a05740be4099938e06ec0068345000a04b40e3843b172902361a2800c80c31e74030408b8cba0032040c0e5041d01d606d85e6807b00f40d1816f164900f659b81631b1d009601e80251a71018600281c7048e04b45ca4025834634ca010c187038d00562f780cf22d900460b98d34801b004400a8021004a02c4006856b1d6a15cc2a7854d0542401c040806080430094846800c802b004401280b10132130a008c11d039e129c287400d801a039c012811d0276396c82e808a801b04ec0108121004a01d40068131023a06bc008836106be00541be81e709ca3c84064908f208611ec058808d0e7203b200ac1f3027500460f38e0f0275003608e8e5b000a0094008800d01ee02c400a807480230234008813b01ce3834012811d001205cc00881e50242039c0d7813b014609e432f85fb06c20d7c29b90851fee14840dc80ec814701d401280b1002b1ce409e4011811a0084182807502420054008892b0279026601280090a0d0156087805481273b4c6a1408581620162040c0a700550186058809880bb017c065893d13d20302023c0ff0101009632f8025021a275c08e4025800a00940b389c700ba273a012c10d011a011c0128061010a04c41ce80750ae63e3409040858ec21bbc0f74061800a011c09e802500c207ac0f881e880c30054183404780c2011c09e800501ee0214073404780c2001409f8873008e057a030c10d001a001407b809300c23d2c0cd4093800a03dc72980050145021608981848103036c5c5405d9fc6079a02ac1730a79012e6f58441008306f424a403d807a06740e48b0e807b06ac58a4035988631142ff8c2e802718b4314859108e638ba006c65f00821d8403a805d01b2150c01e801304f2039c09d81e5009602c400682f3203e434c1298265014e00ac2e0817f03020dfc201803501023eb402c404b821a04ec009804b01cd0106009804101ce04ec086804b812605fa020c65f0082017402540418cbe00f402082f906b2094c02e80d9215a04c2020c005002603dc04280f70ec201d402e80d90a86197c0208055001a273a042c0a301a1017632f803d002609a485b8f090602034c04280af00ba0b7c3ca4085a16e178c63c86d3010a4592069c2690c1e0a4a054c23b046e2cca042c26906b20c043b280af010a43d4054901281a33e6c08d40a580be1102051c1df0219026607c813302e101860778113020d009600987350043009401c8021024644f40e7850e804300140518075004201842b381f10119) (ReplayFast.packedGroup 6 0x354c29e86032169014600384d9000a20444948051208a295a028c9cf1022022c54a8007008a0302024c00709b2001401d804500922024528904512410126003803b008a001440d8a631fc624da01dc00b000a000a005cf51001500d62b2824e806306b400b80628017002c01a82051f7e07ec0f5808b000a3ad42f780490c5a153401887bd1c921f3c8db84db017e07044104031800a002c0188035000e00ec022820b1f7e3ad402880571fc6015449d4057811617bc003804509b22aa443481bf188a146c51580b7038d0156018863b000a002c0458007007601147df8eb500a2012429f85ef09463f8c4a28941037e175c311837911da0c745fc4051938e128c0288fe311f101463de87bf0fae3bb43ec40498ad6002a023c9170c4100ee0058fbf001600d4102808b0076011c0d681750c0d011e0058035040a022c0b583c11642093a01dc03501163db47eb80e5089600ca01ac573001500c60058fbf151e022c0038005125225b454a8031008a20444898a568063002c0458147021e003c12f817503b608c4889401584de2e52005c03b006a00c400a800b037e014406e804912ea031462180471a71014601d808b0062002c0df800709b2028c54a400b9022014401d8035002a037402a881b0f9622743d6808b1052002c0879021001e07ac3058017016a1b5c61d40558076001c26c805512ea07b44b44055807600d4018805100ae298c44e88c700aa06ec439808b14e2043c810800f03d602d424a4057807600d406e8015000e022c02c8057021e003c8b98d3880af015c5584059828e411a02bc00709b207b2028c03b006a00c400a800511da1ef400281bf1252012606e813517de2eec023cfd3078100ee01a800500761ef4494893711da04d45fb859b0116251201dc007008a00d401d880510361f2c40884a3030500ee0038045008e001c022803b1fc625a201dc007008a00d409a8fe317ee022c0414035806a00544104035806200544bc8a8f037e001449d81351c1605745dd89ab112239ec5fa851b007100c64e787df129e00540028135000e277447c883d1fc6271c02280b101ba03645f74015800e001400a8045007600c401a88f88063001401d8031000e00540228047009225a47f188ec809306fc0038045026a2eec84981c71cf63f4c0738bf517d6146c02e80491fc6453c7d780008093001401c8022808f001452b8929122625b201dc031002a00ec23c8005000e1ef402287cb1022201440d863f09462c0c4128e5b014900ee00280070f7a011400783ef07ea032c3e58811100a206c31f84a320962c0c3d088251cb6154402f807f20f21124509901d04a100c600a8007000a022c0228031001e1d741fa803b1b4a001c26c8f21015900ee00384d90fee20444028b9b103500c6018822308fe24345148fe3146500d64e78fe3138d0056045801500671254064800e802b00cc01d8035165e013401d8033006a02542b48007011605d400b80151e9a169c7a184691d3a130419b81e2806b022c002803502ea010400b8a6101960e3c10a839104a100d64d68e1d00de025a019c08b000e13640028047009200d4558803301fe340c492903310ed00d60458049000e136401a89db0a7a06ec4454049801e476400281d500a2015c38e804880af036c36b8c4280a347641238049988630ec0b48c38808f043c0e38247188607240d18c3b15ce3f5c2b4403b8a02001a01ac00709b2011c04c8872802b022c00280171e9a005486a804b00fd005604a9075016900463008cfe8017001c0228495062e003a003c08b00d2002c00780110076189c00a8d4b006a352400380b3090e11a423280e11a9a01cc69a4007802a352c0498069011601447488e8b009235345f980070af22a3c4bc81351041014600a8d4b01a630fc01d862901260344034808b1a3601447a883591b722d1c02b800700fa3532028c8b3115a24b42cd81bf13c900d6005814d001d0056005800f029a0014034805b09de12cc01d86270016003c00a84651fb60f0c02c906b122e34ac25b8bae802b0044049803b0c4e022c034805b09de3d44259800b01a60ff4036800f000a026c410891700b2038479e801500be09ec2f78061010e08dc11d80e300a204bc01a409b97ea34dc268881080b70344034808b0176352c02d809a8177002c00780d301a201a4045805b017629a4041814d1a9d02ee2978c43013729a4041ca710b36298a02dc03b0c4e130a008c09300b601a44ee805b139e0374005800f00b6273c0348d990021016e02d88c30016003c0bb808280eb345467983751871016e005800f00d23664069805b034a24fc0bc88dc80b7002c007808b092a002c00780eb00b6020c231837a80b7002c00780eb00b6034c0688069011600ec31388531692035c0a28ad700ea245c6a7405b80b6022c0688069208e2ac45388abd01fe2f5a02dc0692366022c0348abd152a05cc06e8d3480930dac02d91a8802b36e482a8086801700ec313847900d201e47ed800b01360162005c08b009211e403480790076005431384c301a63b4c05d80f301e2002a079c005006103c62fe8533188902ee0028d4b1a9a17f4018404981a601a405d8d29187e012469a8ea10a62352205dc069017606c469183c10362348c238852d1a5503be25684ab0a4e0002076c33b066a0be447540e79186))) (q (q (ReplayFast.packedGroup 5 0x251485388a0801f23b47f1896c801700143ef88f91fc6273a003c1c71fae388c2754003811a000600180010116002c116914b049a08bc7ef83350a0a1d6417e91531c5e004c74b8f71163e3aac1c3885c80070004001800b000e0fcc11686191fbe4312001c00b000a3efc0014001803a3f7c0168011179206a40c9804f005a007401880110352002c7ef8bc9006a014c18d8005000201240a787bd00ce19b434b86f9001e0d6c26e816c801f00b400e8031002206a40058fdf17920c6c01a814f00ce19b434b90e5000a1ef436b8e4f01121f3a000c00b1fbe014c000823b0b1a431419a809f1cb10006018800707ea003c036802d003a00440d4800b01160114002824900a200cc00a87730dae00bc2f7800104f2041402a402f815204ac0174033801600440188249045200b4028800707ea003c03583f3003a06a401a805309163f7c045833912ce0bf40198055231217dc6f685f9058d00ce15280ab034a01d41ba81551a3d0056005801105aa0922008c0311fbe002c029808b000e00cc00a83f507e6069c11b800f0b1a431404f8e13024a3a440438a8f157a0ef42fe8010806b00c400e802d000e015c019801507ea47e40074015806607ac018800b00a6122c00e8fdf0116001c022802d0aba00141278229002a040c83a8215012a0a3c01a906b0ff229e43d481650672037c1b7811f07f500d60028b910f7a39243e7804700710056002812d00c2408400a40338062002c00e8007008a00b42ae823304821634019800b00a600140819075006a09d202bc00703520354066800f07ea01261998b14803b00740cf8ece803b00c40058fd31fbe014c00e83c300920bf419c86b700da03a41fd401d8062002c02990931fbe03b404580a1005a157400e40559aa634bc2b08c8c80a333fc679856118f5007600e800b1fa6014c0cf809d1c76439c1fd82511fb6241c1c5838904ea0be484540498016014c18883c300d60fec01dc19f1c7500ce018808b000e01140168005025a018400a859b1762001c0188045000a10ea00ac1c7000a20ec00a4031805a157401d402d800e01240458051005a1404018810f001e45cc00b885303b23b54019908d0dad00ce61d8c4109a62eea018c007005a14040288049011601544f28abd006606fc06e860b187600c40e38de50ae101560458828805b014404580551052022c0038045000a00b44a240558092014402a8eb5000a1ef40038045100a208426c88250a8a40bc21d812700e21f3a02ac04900a2022c002805511f224ec0df8eb50bde25042eb8c45038e39ec6a885e91d4d0156003804501163f8c75a89c7037e001c26c85ef1552) (ReplayFast.packedGroup 4 0x2c26a815b188e22b401188cd1155006600690a30985005e00684c309560014256802b08fa000400480030116047c43683710036428a003c00d098602c476984ab095a18ac0018fd1000a0004004801301160ff403c807b002a01ac0c4811f10da165401586fd06e200a42e581988003022c0008fd7002e020400340178002005400691b3061e00fc7ba80cf2111001e00680788003005c000801d003e0064001800d1fa2004c0458deb000e0c5c061800d010a245c6d68da901fa2cda003c0070026022c00681530986030c058803d0a362a1c06d8a94803f0074045800d0096007a00ec017001a004c045885300821a2c2c187370985005e00682b50121001e045800d002e001c03b4001814e3fbc84c80af0001005611e800080270194000401184860002006c0370001002e0008037009a071c7e990930016022c00884e90042131400684ab011e02544e9815b044e43ca008c0210016000c01d8011038e3f4c849801308be270a009c0011fd20014026808b03d6090c11a820303ee100403c80131896009c1c385ad038a17d2009c0c70171004659781c68017002c01084ca801f1394494400b811606cc00589c714e21cec463400b800639fc002808b212637640d9800b001e1eb439d8828801f003c0088913125100462778fe3026a)) (q (ReplayFast.packedGroup 3 0x1ef4089812d001a3e6c3e3400d800e044c3a181c711de3e6c2b087bf03762e82005c7a10013001400180010012002c088896914ae10ec4e38e0b133613940df90430071002e000800b0012003c21d88f9125206fc7059043007223c2005c00311d900260028009000224747c98928801300047cd8009000625a2004c00909be40ba004cf9b000625b2003c0250003003400080090116130c26580070926048c08f8736800f003426184ab095a0014000847d0056005c2008011002a001c17880ee800f0034002847d0002005c2008015098600440ca800701623b4c317862b00060024053801301160dac00c80bd120e) (ReplayFast.packedGroup 2 0x240028003000e1d843de800d00021eb4402804317661f3c8c787a0800f00243ef400380121f7c0078003000e002c00280090f7a3ebc3e5400f801200143de87ad10362274006c0030f95002e004881b000220143fb839d13ae2042003c009000a002c0018001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27198 : (runProg 6 (evenMask 217) (s27198,get4 s27198 0) p27198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h77 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27198 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4865 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),(R (R Z5671 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1870 u98 98) u116 116),Z7262,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z2888⟩,⟨⟨Z270,Z5034,Z270,Z270⟩,⟨Z1088,(R Z5803 u107 107),Z1088,Z1088⟩,⟨(R u48 Z2047 48),(R Z7522 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3382⟩,⟨⟨(R u65 Z427 65),Z5361,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z6815,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7696 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3955⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5509 u96 96),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),(R Z7001 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u179 179),(R Z7794 u116 116),(R Z2638 u179 179),(R Z2638 u179 179)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R (R Z5707 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1911,Z7410,Z1911,Z1911⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z304 7),(R (R Z5207 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z5836 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z7568 u28 28),Z2083,Z2083⟩,Z3430⟩,⟨⟨Z483,(R Z5384 u107 107),Z483,Z483⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z6858 u98 98),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u48 Z2406 48),(R Z7740 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1734,(R Z7080 u116 116),Z1734,Z1734⟩,⟨Z2671,Z7829,Z2671,Z2671⟩,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4950,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z5744,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7450 u28 28),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R Z3043 u63 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5272,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1172 71),Z5869,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z7602,Z2166,Z2166⟩,Z3606⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5414 u63 63) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1422 84),(R Z6881 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),(R Z7759 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4422 u96 96)⟩,⟨⟨Z779,(R Z5612 u96 96),Z779,Z779⟩,⟨(R Z1816 u107 107),Z7199,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4802 u76 76)⟩⟩,⟨⟨⟨Z163,Z5000,Z163,Z163⟩,⟨Z1051,Z5777,Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z7473,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R u71 Z365 71),Z5310,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1224,Z6761,Z1224,Z1224⟩,⟨(R u48 Z2247 48),(R Z7647 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3690⟩,⟨⟨(R u77 Z628 77),Z5467,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1556,(R Z6961 u28 28),Z1556,Z1556⟩,⟨Z2576,Z7777,Z2576,Z2576⟩,Z4566⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5649 u63 63) u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,Z7241,Z1832,Z1832⟩,Z2852,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4870 u76 76) u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z905 84),(R (R Z5686 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,Z7275,Z1885,Z1885⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z287,Z5045,Z287,Z287⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5807 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2059,(R Z7528 u28 28),Z2059,Z2059⟩,Z3388⟩,⟨⟨Z440,Z5370,Z440,Z440⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6839 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7719,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u77 Z680 77),Z5529,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u65 Z1700 65),(R Z7012 u98 98),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R Z7799 u98 98),Z2657,Z2657⟩,(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),(R (R Z5716 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u69 69),(R Z7421 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z316 7),Z5220,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R Z5856 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R Z7588 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3489⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5389 u63 63) u107 107) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1368,(R Z6862 u98 98),Z1368,Z1368⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z7744 u28 28) u98 98),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z4266⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z5578,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1765,(R Z7130 u28 28),Z1765,Z1765⟩,⟨Z2678,Z7843,Z2678,Z2678⟩,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4964,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5749 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z7457,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z337 7),(R Z5279 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6716,Z1182,Z1182⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),Z7614,(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,Z3635⟩,⟨⟨Z547,(R Z5431 u96 96),Z547,Z547⟩,⟨(R (R Z1443 u76 76) u96 96),Z6906,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2535 121),(R Z7763 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4450 u96 96)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5619 u96 96) u107 107),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1820,(R Z7205 u28 28),Z1820,Z1820⟩,Z2764,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5015,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1058,(R (R Z5782 u63 63) u127 127),Z1058,Z1058⟩,⟨(R u71 Z2013 71),(R Z7484 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3326⟩,⟨⟨(R u71 Z369 71),Z5323,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z6784,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,(R Z7652 u98 98),Z2252,Z2252⟩,Z3756⟩,⟨⟨(R u77 Z635 77),(R (R Z5472 u63 63) u127 127),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1591,(R Z6980 u116 116),Z1591,Z1591⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7781,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4602 u107 107)⟩,⟨⟨Z859,Z5655,Z859,Z859⟩,⟨Z1836,Z7247,Z1836,Z1836⟩,Z2858,(R Z4846 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5697 u63 63) u127 127),Z909,Z909⟩,⟨Z1898,(R Z7285 u116 116),Z1898,Z1898⟩,Z2914⟩,⟨⟨Z291,(R (R Z5050 u63 63) u127 127),Z291,Z291⟩,⟨Z1114,(R Z5812 u107 107),Z1114,Z1114⟩,⟨Z2072,Z7532,Z2072,Z2072⟩,Z3415⟩,⟨⟨Z456,Z5374,Z456,Z456⟩,⟨Z1328,(R Z6844 u28 28),Z1328,Z1328⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z7731,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,(R Z4030 u76 76)⟩,⟨⟨Z705,Z5539,Z705,Z705⟩,⟨(R Z1706 u98 98),Z7050,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2661 u116 116),(R (R Z7810 u98 98) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4935,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5723 u107 107),Z969,Z969⟩,⟨Z1925,Z7439,Z1925,Z1925⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z321 71),(R Z5245 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5861 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z7592 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3506⟩,⟨⟨Z491,Z5404,Z491,Z491⟩,⟨Z1381,(R Z6867 u116 116),Z1381,Z1381⟩,⟨(R u48 Z2463 48),(R Z7748 u28 28),(R u48 Z2463 48),(R u48 Z2463 48)⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5587 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1791,(R (R Z7135 u28 28) u116 116),Z1791,Z1791⟩,⟨(R Z2690 u20 20),(R Z7849 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4977,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5755 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z7464 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z341 7),(R (R Z5291 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),Z6744,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2198,Z7626,Z2198,Z2198⟩,Z3644⟩,⟨⟨Z553,Z5443,Z553,Z553⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z6934,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2544 121),(R Z7767 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R (R Z4467 u63 63) u96 96) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5626 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R Z7217 u28 28),Z1824,Z1824⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4826 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5019,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u69 69),(R (R Z5787 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2021 71),(R Z7488 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353⟩,⟨⟨(R u1 Z389 1),(R (R Z5339 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z6789,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2258,Z7659,Z2258,Z2258⟩,Z3800⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z5487 u63 63) u127 127),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z6993 u28 28) u98 98),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7785 u116 116),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,(R Z4614 u107 107)⟩,⟨⟨Z882,Z5661,Z882,Z882⟩,⟨Z1851,(R Z7252 u28 28),Z1851,Z1851⟩,(R Z2873 u127 127),(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4892 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z5703,Z935,Z935⟩,⟨Z1903,Z7289,Z1903,Z1903⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z295 u69 69),(R (R Z5056 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5826,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2079,Z7538,Z2079,Z2079⟩,Z3424⟩,⟨⟨Z466,Z5379,Z466,Z466⟩,⟨(R (R Z1340 u94 94) u122 122),Z6851,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2401,(R Z7736 u28 28),Z2401,Z2401⟩,Z4082⟩,⟨⟨(R u7 Z722 7),Z5549,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z7075,Z1724,Z1724⟩,⟨Z2665,Z7824,Z2665,Z2665⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4946,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z5739,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7445 u28 28) u98 98),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z329 71),Z5266,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5865 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7596 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3545⟩,⟨⟨Z515,Z5410,Z515,Z515⟩,⟨Z1390,(R Z6876 u116 116),Z1390,Z1390⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R Z7752 u28 28) u116 116),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z4338⟩,⟨⟨(R u48 Z773 48),(R Z5606 u96 96),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1803,Z7188,Z1803,Z1803⟩,Z2735,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4988 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5764,Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z7469,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u128 Z3116 128)⟩,⟨⟨(R u71 Z361 71),Z5304,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1212,(R Z6754 u28 28),Z1212,Z1212⟩,⟨Z2242,(R Z7632 u116 116),Z2242,Z2242⟩,Z3651⟩,⟨⟨Z561,(R (R Z5453 u63 63) u127 127),Z561,Z561⟩,⟨(R (R Z1495 u94 94) u125 125),Z6943,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),(R Z7772 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4506⟩,⟨⟨(R u65 Z843 65),(R Z5641 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z7226,Z1828,Z1828⟩,Z2829,(R (R Z4834 u76 76) u96 96)⟩⟩,⟨⟨⟨Z265,(R Z5027 u107 107),Z265,Z265⟩,⟨Z1076,(R Z5793 u107 107),Z1076,Z1076⟩,⟨Z2030,(R Z7510 u116 116),Z2030,Z2030⟩,Z3372⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z5351 u63 63) u96 96) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1274 121),Z6802,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2262,(R Z7692 u28 28),Z2262,Z2262⟩,Z3850⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z5502 u63 63) u127 127),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6997 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,Z7790,Z2620,Z2620⟩,Z4634⟩,⟨⟨(R u84 Z892 84),Z5666,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1866 u98 98),(R Z7256 u28 28),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R Z2877 u127 127),(R (R Z4859 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4866 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R Z5678 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R Z7263 u116 116),Z1871,Z1871⟩,Z2897⟩,⟨⟨Z272,(R (R Z5035 u63 63) u127 127),Z272,Z272⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5804 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u48 Z2048 48),(R Z7524 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3384⟩,⟨⟨(R u65 Z428 65),(R (R Z5362 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R Z6816 u116 116),Z1282,Z1282⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7708 u98 98),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,(R Z3973 u76 76)⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R Z5517 u96 96),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z7004,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z7795,Z2651,Z2651⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4899 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z944 84),(R Z5708 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1914,(R Z7413 u28 28),Z1914,Z1914⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z305 7),(R Z5209 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z7578 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3469⟩,⟨⟨Z484,(R Z5386 u107 107),Z484,Z484⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6859 u98 98),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7741 u28 28) u98 98),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R Z5565 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1735,(R Z7097 u28 28),Z1735,Z1735⟩,⟨Z2672,(R Z7830 u116 116),Z2672,Z2672⟩,(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4951 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z5745,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R Z7451 u28 28) u116 116),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u121 Z3046 121)⟩,⟨⟨Z334,Z5273,Z334,Z334⟩,⟨(R u71 Z1174 71),(R (R Z5870 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7603 u116 116),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3613⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5415,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1424,(R Z6883 u116 116),Z1424,Z1424⟩,⟨(R u57 Z2512 57),(R Z7760 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4430 u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5613 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1817 u107 107),(R Z7200 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2757,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5001 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1053,(R (R Z5778 u63 63) u127 127),Z1053,Z1053⟩,⟨(R u71 Z2007 71),(R Z7481 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨(R u71 Z366 71),(R (R Z5311 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),(R Z6762 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u48 Z2248 48),(R Z7648 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3691⟩,⟨⟨(R u77 Z629 77),Z5468,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1558,(R Z6972 u28 28),Z1558,Z1558⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7778,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4570⟩,⟨⟨(R u65 Z853 65),(R Z5650 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z7242,Z1833,Z1833⟩,Z2854,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4871 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),Z5693,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,(R Z7276 u116 116),Z1893,Z1893⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z288,(R (R Z5046 u63 63) u127 127),Z288,Z288⟩,⟨Z1103,(R Z5808 u107 107),Z1103,Z1103⟩,⟨Z2062,(R (R Z7529 u28 28) u116 116),Z2062,Z2062⟩,Z3390⟩,⟨⟨Z450,Z5371,Z450,Z450⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z6840 u28 28) u98 98),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2295,Z7724,Z2295,Z2295⟩,(R Z4002 u76 76)⟩,⟨⟨(R u77 Z683 77),Z5530,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u65 Z1701 65),Z7038,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R (R Z7801 u98 98) u116 116),Z2658,Z2658⟩,(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4903 u63 63) u76 76) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z950 84),(R Z5719 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u69 69),Z7422,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5221 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5858,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3491⟩,⟨⟨(R Z488 u76 76),Z5393,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1370,Z6864,Z1370,Z1370⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z7745 u28 28) u98 98),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z4274⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z5580 u63 63) u127 127),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1773,(R Z7132 u28 28),Z1773,Z1773⟩,⟨Z2680,(R Z7844 u116 116),Z2680,Z2680⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4965 u63 63) u127 127),Z88,Z88⟩,⟨(R (R u84 Z1019 84) u116 116),Z5750,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z7458,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,Z3071⟩,⟨⟨(R u7 Z338 7),(R Z5283 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1184,Z6727,Z1184,Z1184⟩,⟨(R (R (R Z2188 u98 98) u110 110) u122 122),Z7615,(R (R (R Z2188 u98 98) u110 110) u122 122),(R (R (R Z2188 u98 98) u110 110) u122 122)⟩,Z3637⟩,⟨⟨Z548,(R Z5433 u96 96),Z548,Z548⟩,⟨Z1447,Z6913,Z1447,Z1447⟩,⟨(R u121 Z2538 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4454 u96 96)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5622 u96 96) u107 107),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1821,Z7210,Z1821,Z1821⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5016,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1064,Z5784,Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z7485,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3328⟩,⟨⟨(R u71 Z370 71),Z5325,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z6785 u98 98),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2253 48),Z7656,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3765⟩,⟨⟨(R u77 Z637 77),(R Z5475 u107 107),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6982 u28 28),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),Z7782,(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u98 98) u116 116) u118 118) u122 122)⟩,(R Z4609 u107 107)⟩,⟨⟨Z864,Z5657,Z864,Z864⟩,⟨Z1837,(R Z7248 u28 28),Z1837,Z1837⟩,Z2863,(R Z4847 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,Z5699,Z910,Z910⟩,⟨Z1899,Z7286,Z1899,Z1899⟩,(R u128 Z2924 128)⟩,⟨⟨Z292,Z5052,Z292,Z292⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5813 u63 63) u107 107) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2075,Z7535,Z2075,Z2075⟩,Z3417⟩,⟨⟨Z459,Z5376,Z459,Z459⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6845 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u77 Z2336 77),(R Z7732 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u7 Z710 7),Z5545,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,Z7069,Z1717,Z1717⟩,⟨(R Z2662 u116 116),(R Z7812 u98 98),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4936 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,Z7440,Z1928,Z1928⟩,Z3018⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R (R Z5862 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z7593 u28 28),Z2136,Z2136⟩,Z3517⟩,⟨⟨(R Z492 u76 76),Z5405,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1384,Z6868,Z1384,Z1384⟩,⟨(R u48 Z2472 48),(R Z7749 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,(R Z4318 u96 96)⟩,⟨⟨Z758,(R Z5596 u96 96),Z758,Z758⟩,⟨Z1792,Z7163,Z1792,Z1792⟩,⟨(R Z2691 u20 20),Z7850,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5756 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z7465 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z342 7),Z5299,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u20 20),Z6745,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,Z7627,Z2207,Z2207⟩,Z3645⟩,⟨⟨Z555,Z5444,Z555,Z555⟩,⟨(R u77 Z1485 77),(R Z6936 u28 28),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u121 Z2547 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4473⟩,⟨⟨(R u1 Z817 1),(R Z5630 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z7220,Z1825,Z1825⟩,(R Z2771 u125 125),(R (R Z4828 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5020 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u69 69),(R (R Z5788 u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2022 71),(R Z7491 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355⟩,⟨⟨(R u1 Z395 1),(R Z5346 u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1268 121),Z6790,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2259 48),(R (R Z7689 u28 28) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3818⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5497,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R Z1605 u127 127),(R Z6994 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),Z7787,(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u98 98) u116 116) u118 118) u122 122)⟩,(R (R (R Z4617 u63 63) u107 107) u127 127)⟩,⟨⟨(R Z885 u20 20),(R (R Z5662 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1853,(R Z7253 u28 28),Z1853,Z1853⟩,Z2874,(R Z4856 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5704 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,(R Z7401 u28 28),Z1905,Z1905⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z296 u69 69),Z5202,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5827 u63 63) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2080 u112 112),(R Z7542 u98 98),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3425⟩,⟨⟨Z472,Z5380,Z472,Z472⟩,⟨Z1341,Z6852,Z1341,Z1341⟩,⟨(R u48 Z2402 48),(R Z7737 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4098⟩,⟨⟨(R u7 Z723 7),(R (R Z5550 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z7077,Z1726,Z1726⟩,⟨Z2667,(R Z7825 u116 116),Z2667,Z2667⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4947,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),Z5741,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7446 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z5267 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5866,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7597 u98 98),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3547⟩,⟨⟨Z517,(R (R Z5411 u63 63) u127 127),Z517,Z517⟩,⟨Z1391,Z6878,Z1391,Z1391⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z7753 u28 28),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,Z4350⟩,⟨⟨(R u48 Z774 48),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1813 u107 107),(R Z7192 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4989 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R (R Z5767 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z7470,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z362 71),Z5305,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),Z6755,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u48 Z2243 48),(R Z7633 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3661⟩,⟨⟨Z564,Z5454,Z564,Z564⟩,⟨Z1553,(R Z6949 u28 28),Z1553,Z1553⟩,⟨Z2556,(R Z7773 u98 98),Z2556,Z2556⟩,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5642 u63 63) u96 96) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z7227,Z1829,Z1829⟩,Z2832,(R (R Z4835 u76 76) u96 96)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5028 u63 63) u107 107) u127 127),Z267,Z267⟩,⟨Z1077,(R Z5794 u107 107),Z1077,Z1077⟩,⟨(R u48 Z2032 48),(R Z7512 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3373⟩,⟨⟨(R u65 Z421 65),Z5352,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z6808 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2266,(R Z7693 u28 28),Z2266,Z2266⟩,Z3854⟩,⟨⟨Z652,(R (R Z5505 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6998 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2623,Z7791,Z2623,Z2623⟩,Z4642⟩,⟨⟨(R u84 Z894 84),Z5668,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1867 u98 98) u116 116),Z7258,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,Z2878,(R Z4860 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1874,(R (R Z7270 u98 98) u116 116),Z1874,Z1874⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z285,Z5043,Z285,Z285⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5805 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2053,(R Z7526 u28 28),Z2053,Z2053⟩,Z3385⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5367,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1288,(R Z6831 u98 98),Z1288,Z1288⟩,⟨(R (R Z2292 u76 76) u107 107),Z7714,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5519 u96 96),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),Z7006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z7796 u116 116),Z2652,Z2652⟩,Z4714⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),Z5714,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u69 69),Z7419,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z312 7),(R Z5213 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),Z5854,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z7581,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3471⟩,⟨⟨Z485,(R Z5387 u107 107),Z485,Z485⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6860 u98 98),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7742 u28 28) u98 98),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),Z5575,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1736,(R Z7128 u28 28),Z1736,Z1736⟩,⟨Z2674,Z7831,Z2674,Z2674⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4953 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z7452 u28 28),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),Z5275,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5871 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7604,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3632⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5416 u63 63) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u84 Z1429 84),Z6903,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2518 57),(R (R Z7761 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4434 u96 96) u107 107)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5615 u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1818,Z7203,Z1818,Z1818⟩,Z2758,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5008,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1054,Z5779,Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z7482,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨(R u71 Z367 71),(R (R Z5312 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u96 96),Z6779,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u48 Z2249 48),(R Z7649 u28 28),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3696⟩,⟨⟨(R u77 Z631 77),Z5469,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R Z1579 u63 63),Z6978,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7779,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4574⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5651 u63 63) u96 96) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,Z7243,Z1834,Z1834⟩,Z2855,(R (R Z4840 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4873 u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,Z5695,Z907,Z907⟩,⟨Z1894,Z7277,Z1894,Z1894⟩,(R u128 Z2912 128)⟩,⟨⟨Z289,Z5047,Z289,Z289⟩,⟨Z1105,(R Z5809 u107 107),Z1105,Z1105⟩,⟨Z2068,(R Z7530 u28 28),Z2068,Z2068⟩,Z3412⟩,⟨⟨Z452,(R (R Z5372 u63 63) u127 127),Z452,Z452⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6841 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7727,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4010 u76 76)⟩,⟨⟨Z689,(R (R Z5531 u63 63) u127 127),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z7043 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z7808 u98 98),Z2659,Z2659⟩,(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4924 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),(R Z5720 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u69 69),Z7425,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z5234 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5859 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z7590 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498⟩,⟨⟨(R Z489 u76 76),Z5395,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1375,Z6865,Z1375,Z1375⟩,⟨(R u48 Z2459 48),(R (R (R Z7746 u28 28) u98 98) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z4290⟩,⟨⟨(R u71 Z748 71),(R (R Z5583 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1787,(R Z7133 u28 28),Z1787,Z1787⟩,⟨Z2683,(R Z7846 u116 116),Z2683,Z2683⟩,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4973,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5751 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1977,(R Z7461 u98 98),Z1977,Z1977⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,Z6733,Z1196,Z1196⟩,⟨Z2194,Z7617,Z2194,Z2194⟩,Z3641⟩,⟨⟨Z550,(R (R Z5434 u96 96) u107 107),Z550,Z550⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6915 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z7765 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4462 u96 96)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z5623 u96 96) u107 107),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1822,Z7211,Z1822,Z1822⟩,(R (R Z2767 u118 118) u125 125),(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5017,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1067,(R (R Z5785 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u71 Z2018 71),(R Z7486 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351⟩,⟨⟨Z386,(R (R Z5326 u63 63) u127 127),Z386,Z386⟩,⟨(R u57 Z1244 57),Z6786,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 Z2254 48),Z7657,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3793⟩,⟨⟨(R u77 Z641 77),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6983,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7783,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4611 u107 107)⟩,⟨⟨Z869,Z5659,Z869,Z869⟩,⟨Z1838,(R (R Z7249 u28 28) u98 98),Z1838,Z1838⟩,Z2864,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4889 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,Z5700,Z915,Z915⟩,⟨Z1900,Z7287,Z1900,Z1900⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z293,(R (R Z5053 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1125 u118 118),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2077 u112 112),Z7536,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3420⟩,⟨⟨Z461,Z5377,Z461,Z461⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z6846 u28 28) u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u77 Z2339 77),(R (R Z7733 u28 28) u98 98),(R u77 Z2339 77),(R u77 Z2339 77)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R u7 Z713 7),Z5546,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R Z7072 u28 28),Z1720,Z1720⟩,⟨(R Z2663 u116 116),(R (R Z7813 u98 98) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4937,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),Z5730,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,Z7443,Z1931,Z1931⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z327 71),Z5256,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),Z5863,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,(R Z7594 u28 28),Z2145,Z2145⟩,Z3519⟩,⟨⟨Z503,Z5406,Z503,Z503⟩,⟨Z1388,Z6874,Z1388,Z1388⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R Z7750 u28 28),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z4322⟩,⟨⟨Z770,(R (R (R Z5597 u63 63) u96 96) u127 127),Z770,Z770⟩,⟨Z1794,Z7164,Z1794,Z1794⟩,⟨(R Z2692 u20 20),(R Z7852 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4985 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,(R Z5759 u107 107),Z1030,Z1030⟩,⟨(R u7 Z1987 7),(R (R Z7466 u98 98) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u128 Z3103 128)⟩,⟨⟨(R u7 Z343 7),Z5301,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),Z6750,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2212 u171 171),(R Z7630 u116 116),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3647⟩,⟨⟨Z557,Z5451,Z557,Z557⟩,⟨(R u77 Z1487 77),Z6937,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2548 121),(R Z7769 u98 98),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4474⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5631 u63 63) u96 96) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z7222,Z1826,Z1826⟩,Z2825,(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5025 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5791 u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2023 71),Z7492,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357⟩,⟨⟨(R u1 Z396 1),(R Z5349 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),(R Z6791 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2260 48),(R Z7690 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3823⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z5498 u63 63) u127 127),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1614,(R Z6995 u28 28),Z1614,Z1614⟩,⟨Z2613,Z7788,Z2613,Z2613⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R Z888 u20 20),(R Z5663 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1862,(R Z7254 u28 28),Z1862,Z1862⟩,(R Z2875 u127 127),(R Z4857 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4894 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z5705,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z7407,Z1908,Z1908⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z297 u69 69),Z5204,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1129,(R (R Z5831 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z2081 u112 112),Z7561,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3427⟩,⟨⟨Z473,(R (R Z5381 u63 63) u127 127),Z473,Z473⟩,⟨Z1353,Z6853,Z1353,Z1353⟩,⟨(R u48 Z2403 48),(R Z7738 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4106⟩,⟨⟨(R u7 Z725 7),(R Z5553 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z7078,Z1729,Z1729⟩,⟨Z2668,Z7827,Z2668,Z2668⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4948,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7448 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z331 71),(R Z5268 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z5867 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7598,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3550⟩,⟨⟨Z518,Z5412,Z518,Z518⟩,⟨Z1392,(R Z6879 u116 116),Z1392,Z1392⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z7754 u28 28),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u48 Z776 48),(R Z5609 u96 96),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1814,Z7193,Z1814,Z1814⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z4798 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4990 u63 63) u96 96) u127 127),Z141,Z141⟩,⟨Z1049,Z5774,Z1049,Z1049⟩,⟨(R u7 Z1995 7),Z7471,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u71 Z363 71),Z5308,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R Z6756 u98 98),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2245,(R Z7641 u116 116),Z2245,Z2245⟩,Z3663⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5462,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1554,Z6950,Z1554,Z1554⟩,⟨Z2560,(R (R Z7774 u98 98) u116 116),Z2560,Z2560⟩,(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5646 u63 63) u96 96) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,Z7239,Z1830,Z1830⟩,Z2848,(R (R Z4836 u76 76) u96 96)⟩⟩,⟨⟨⟨Z268,Z5030,Z268,Z268⟩,⟨Z1079,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1079,Z1079⟩,⟨(R u48 Z2041 48),Z7513,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3375⟩,⟨⟨(R u65 Z422 65),Z5353,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z6810 u98 98),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2282,(R Z7694 u28 28),Z2282,Z2282⟩,Z3866⟩,⟨⟨Z663,(R (R Z5507 u63 63) u127 127),Z663,Z663⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z6999 u28 28) u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,(R Z7792 u116 116),Z2632,Z2632⟩,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨Z895,Z5669,Z895,Z895⟩,⟨(R (R Z1868 u98 98) u116 116),Z7260,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,Z2884,(R Z4862 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4868 u76 76) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),Z5681,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,(R Z7271 u98 98),Z1879,Z1879⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z286,Z5044,Z286,Z286⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2057,(R Z7527 u28 28),Z2057,Z2057⟩,Z3386⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5369,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6835,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7717,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,(R Z3986 u76 76)⟩,⟨⟨(R u77 Z679 77),Z5521,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R u65 Z1698 65),(R Z7007 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z7798 u98 98),Z2656,Z2656⟩,(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4901 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),Z5715,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u69 69),Z7420,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z315 7),Z5218,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5855,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z7587,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3472⟩,⟨⟨Z486,(R Z5388 u107 107),Z486,Z486⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z6861 u98 98) u116 116),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z7743 u28 28) u98 98),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,(R Z4262 u96 96)⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5576 u63 63) u127 127),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1738,(R (R Z7129 u28 28) u98 98),Z1738,Z1738⟩,⟨Z2677,Z7837,Z2677,Z2677⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4958,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),Z5748,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7456,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5276 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,(R (R Z5872 u63 63) u127 127),Z1177,Z1177⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7611 u98 98),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3633⟩,⟨⟨(R Z545 u107 107),(R (R Z5417 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1435 84),Z6905,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2530,(R Z7762 u28 28),Z2530,Z2530⟩,(R Z4446 u96 96)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z5616 u63 63) u96 96) u127 127),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1819,Z7204,Z1819,Z1819⟩,Z2761,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5010,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1056,Z5781,Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z7483,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3323⟩,⟨⟨(R u71 Z368 71),Z5317,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z6783 u28 28),Z1235,Z1235⟩,⟨Z2251,(R Z7651 u28 28),Z2251,Z2251⟩,Z3729⟩,⟨⟨(R u77 Z632 77),Z5471,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1590,Z6979,Z1590,Z1590⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7780 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5652 u63 63) u96 96) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,Z7244,Z1835,Z1835⟩,Z2857,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4874 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,Z5696,Z908,Z908⟩,⟨Z1897,Z7282,Z1897,Z1897⟩,(R u128 Z2913 128)⟩,⟨⟨Z290,Z5049,Z290,Z290⟩,⟨Z1108,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1108,Z1108⟩,⟨Z2069,(R Z7531 u98 98),Z2069,Z2069⟩,Z3413⟩,⟨⟨Z453,(R Z5373 u107 107),Z453,Z453⟩,⟨Z1322,(R Z6843 u28 28),Z1322,Z1322⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R Z7730 u116 116),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5532,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z7049,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),(R Z7809 u98 98),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4933,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5722 u107 107),Z958,Z958⟩,⟨Z1924,(R Z7434 u28 28),Z1924,Z1924⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z320 71),(R Z5241 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5860,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z7591 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505⟩,⟨⟨(R Z490 u76 76),(R (R Z5396 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1376,Z6866,Z1376,Z1376⟩,⟨(R u48 Z2461 48),(R (R Z7747 u28 28) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4298⟩,⟨⟨(R u71 Z749 71),(R (R Z5586 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,(R Z7134 u28 28),Z1788,Z1788⟩,⟨(R Z2689 u20 20),Z7847,(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4975,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5752 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z7463 u98 98),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z340 7),Z5290,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z6738 u28 28),Z1197,Z1197⟩,⟨Z2196,Z7624,Z2196,Z2196⟩,Z3642⟩,⟨⟨Z551,(R (R (R Z5442 u63 63) u96 96) u127 127),Z551,Z551⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z6932,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R (R Z4466 u63 63) u96 96) u127 127)⟩,⟨⟨Z811,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z811,Z811⟩,⟨Z1823,Z7216,Z1823,Z1823⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4825 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5018,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1070 u69 69),Z5786,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2019 71),Z7487,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352⟩,⟨⟨Z387,Z5334,Z387,Z387⟩,⟨(R u57 Z1248 57),Z6788,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2255 48),(R Z7658 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3799⟩,⟨⟨(R u77 Z644 77),Z5486,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6990 u116 116),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z7784,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩,(R Z4613 u107 107)⟩,⟨⟨Z873,Z5660,Z873,Z873⟩,⟨Z1849,(R Z7250 u28 28),Z1849,Z1849⟩,(R Z2872 u127 127),(R Z4849 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4891 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,(R (R Z5701 u63 63) u127 127),Z928,Z928⟩,⟨Z1902,(R Z7288 u116 116),Z1902,Z1902⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z294 u69 69),Z5054,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2078 u112 112),(R Z7537 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3422⟩,⟨⟨Z462,Z5378,Z462,Z462⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6847 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7734 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4058⟩,⟨⟨(R u7 Z714 7),Z5547,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z7073,Z1723,Z1723⟩,⟨(R Z2664 u116 116),Z7823,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4940,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z999 84),(R (R Z5731 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1937,(R Z7444 u28 28),Z1937,Z1937⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z5257 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z5864,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,(R (R Z7595 u28 28) u116 116),Z2151,Z2151⟩,Z3521⟩,⟨⟨Z514,(R (R Z5407 u63 63) u127 127),Z514,Z514⟩,⟨Z1389,Z6875,Z1389,Z1389⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7751 u28 28),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,(R Z4334 u107 107)⟩,⟨⟨(R u48 Z771 48),(R Z5598 u96 96),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1797,Z7167,Z1797,Z1797⟩,Z2719,(R Z4795 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4986 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1990 7),(R Z7467 u98 98),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u128 Z3104 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z5302 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),Z6753,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2213 u171 171),Z7631,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3649⟩,⟨⟨Z559,Z5452,Z559,Z559⟩,⟨(R u77 Z1490 77),Z6942,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 Z2550 121),(R Z7771 u98 98),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4478 u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5639 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z7224,Z1827,Z1827⟩,Z2826,(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5026 u107 107),Z247,Z247⟩,⟨(R Z1075 u69 69),(R Z5792 u107 107),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2024,(R Z7502 u28 28),Z2024,Z2024⟩,Z3359⟩,⟨⟨(R u65 Z415 65),(R Z5350 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z6796 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2261 48),(R Z7691 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3824⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5499,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6996 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,(R Z7789 u116 116),Z2619,Z2619⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u84 Z891 84),Z5664,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7255 u28 28) u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R Z2876 u127 127),(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4896 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R Z5706 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1909,Z7408,Z1909,Z1909⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z298 u69 69),Z5206,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),(R (R Z5834 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u112 112),Z7567,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3428⟩,⟨⟨Z476,(R Z5382 u107 107),Z476,Z476⟩,⟨Z1358,(R Z6856 u98 98),Z1358,Z1358⟩,⟨(R u48 Z2405 48),(R (R Z7739 u28 28) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4114⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5557 u107 107),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1732,Z7079,Z1732,Z1732⟩,⟨Z2669,(R Z7828 u116 116),Z2669,Z2669⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4949,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),Z5743,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1954,(R Z7449 u28 28),Z1954,Z1954⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z332 71),Z5271,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7601,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3551⟩,⟨⟨Z519,Z5413,Z519,Z519⟩,⟨Z1393,Z6880,Z1393,Z1393⟩,⟨Z2507,(R Z7755 u28 28),Z2507,Z2507⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u48 Z777 48),(R Z5611 u96 96),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1815 u107 107),Z7198,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4800 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4992,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1050,Z5775,Z1050,Z1050⟩,⟨(R u7 Z1996 7),(R Z7472 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩,⟨⟨(R u71 Z364 71),(R (R Z5309 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),Z6760,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2246,(R Z7645 u28 28),Z2246,Z2246⟩,Z3689⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5463 u63 63) u127 127),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1555,(R Z6957 u116 116),Z1555,Z1555⟩,⟨Z2564,(R Z7775 u98 98),Z2564,Z2564⟩,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5648 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z7240 u98 98),Z1831,Z1831⟩,(R Z2849 u63 63),(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127)⟩⟩,⟨⟨⟨Z269,Z5032,Z269,Z269⟩,⟨Z1082,(R Z5802 u107 107),Z1082,Z1082⟩,⟨(R u48 Z2044 48),(R Z7520 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3380⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5360,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1279 121),Z6811,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z7695 u28 28) u116 116),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3868⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R Z5508 u63 63) u127 127),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1659,(R Z7000 u28 28),Z1659,Z1659⟩,⟨(R Z2636 u179 179),Z7793,(R Z2636 u179 179),(R Z2636 u179 179)⟩,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨Z899,Z5670,Z899,Z899⟩,⟨(R Z1869 u116 116),Z7261,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2885,(R Z4863 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27198 ok27198)
