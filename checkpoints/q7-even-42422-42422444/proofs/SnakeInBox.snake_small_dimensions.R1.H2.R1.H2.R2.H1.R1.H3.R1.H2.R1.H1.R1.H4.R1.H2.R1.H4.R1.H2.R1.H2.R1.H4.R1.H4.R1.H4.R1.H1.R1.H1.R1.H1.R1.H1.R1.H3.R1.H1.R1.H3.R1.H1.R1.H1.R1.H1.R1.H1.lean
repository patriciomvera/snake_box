import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13586 : Store4 := (node (node (node (node (node (lf 548883) (lf 175926222913568) (lf 2056411) (lf 1130514568150859812)) (node (lf 5704425491) (lf 118760746287240) (lf 3391829) (lf 882806691161735176)) (node (lf 12013838499) (lf 1777753) (lf 139650460008506) (lf 7453367392674450538516)) (node (lf 11745452199) (lf 61029808136231) (lf 139652204838996) (lf 972885284000301124))) (node (node (lf 11074084997) (lf 15235326147) (lf 140203773386943) (lf 138000521101360)) (node (lf 10404224882845128286226) (lf 5436465223) (lf 3441003) (lf 909801898499457032)) (node (lf 125355399856260) (lf 52233044189259) (lf 2031736) (lf 12752191550)) (node (lf 12550824099) (lf 199018181902378) (lf 1130500272620437512) (lf 972885277557784644))) (node (node (lf 9887652997286160605188) (lf 125908377182341) (lf 3162383) (lf 1130534361642156102)) (node (lf 18143888187405) (lf 1728595) (lf 3375485) (lf 828747003226963980)) (node (lf 1417261) (lf 14832853149) (lf 7379562422871689527354) (lf 101165405175834)) (node (lf 172627486793770) (lf 15973843120) (lf 1130525561656688652) (lf 172627486793770))) (node (node (lf 5436088337) (lf 57729259987013) (lf 3391797) (lf 87970057289736)) (node (lf 4228112411) (lf 12544182333624451366932) (lf 119857237147676) (lf 891789699013197836)) (node (lf 8707709976289488486540) (lf 15504023779) (lf 9371900858127027437632) (lf 972878685722574886)) (node (lf 4362592315) (lf 1728691) (lf 1130493676758532122) (lf 4362592315)))) (node (node (node (lf 1597573) (lf 106115691323553) (lf 2056413) (lf 1130514568285077542)) (node (lf 5704425477) (lf 13826089154) (lf 3359063) (lf 972878683709308936)) (node (lf 15235080355) (lf 8120901705) (lf 1638472) (lf 12349341728)) (node (lf 16040452263) (lf 1108016365720846502) (lf 139652607492186) (lf 972886383511928902))) (node (node (lf 13221601413) (lf 14161633475) (lf 1148555359906676926) (lf 1130511271360757822)) (node (lf 120407060603027) (lf 6375989323) (lf 3359091) (lf 972852293282758664)) (node (lf 11678310562) (lf 122610245066907) (lf 139653278580836) (lf 1507432)) (node (lf 2523156) (lf 1957999) (lf 1130512367248523272) (lf 999906876395864132))) (node (node (lf 94568470151309) (lf 1026937276495052932) (lf 3293455) (lf 1130534361910591562)) (node (lf 121506572230797) (lf 6107586627) (lf 3473789) (lf 828750301761896460)) (node (lf 26941055082509) (lf 12913288357382577569822) (lf 116560715481146) (lf 855785095008075808)) (node (lf 102816351084699) (lf 24831082578) (lf 16845586458) (lf 102816351084699))) (node (node (lf 10805715081) (lf 57729259986953) (lf 3359031) (lf 118756383326216)) (node (lf 4362346525) (lf 119311307530389) (lf 139648446742556) (lf 9932767252)) (node (lf 3288719403) (lf 15504007331) (lf 136352327729216) (lf 891809488611885104)) (node (lf 69823216705583) (lf 2007253) (lf 1130511268944838682) (lf 69823216705583)))) (node (node (node (lf 106663500726404) (lf 869299194305118368) (lf 1941693) (lf 1130507971483648042)) (node (lf 116558702747794) (lf 5436432453) (lf 3277151) (lf 7453367386077380771848)) (node (lf 3020202019) (lf 8120901717) (lf 1736788) (lf 10738270240)) (node (lf 11215908654132681342992) (lf 9076870067985174806694) (lf 139654620758136) (lf 111063023288394))) (node (node (lf 1188989885118226436) (lf 6778593349) (lf 3350935) (lf 1130525565012131902)) (node (lf 119857237680274) (lf 7449862223) (lf 3252619) (lf 7231790286609372577804)) (node (lf 1400875) (lf 9224362949183415074970) (lf 109962706092076) (lf 118760544075846)) (node (lf 1573049) (lf 16040911023) (lf 1130525561388253192) (lf 122052770775120))) (node (node (lf 1695889) (lf 12027736546106405347394) (lf 3309861) (lf 138003608305758)) (node (lf 8117288054694580748428) (lf 14295916691) (lf 3383707) (lf 828752500785184780)) (node (lf 130304007577771) (lf 139652943790286) (lf 9371927876426256826426) (lf 101166076264484)) (node (lf 9224218816401005428890) (lf 2056439) (lf 16845946950) (lf 9224218816401005428890))) (node (node (lf 1812111379) (lf 57729259970569) (lf 3440961) (lf 7231817306008113594376)) (node (lf 12886220956) (lf 119311307415701) (lf 1409068) (lf 7231817312605183361044)) (node (lf 7449468971) (lf 1603338648727339044) (lf 119860189937736) (lf 891817192172601406)) (node (lf 105565935583406) (lf 2039929) (lf 137999044902938) (lf 105565935583406)))) (node (node (node (lf 2483134469) (lf 5033746499) (lf 210015244632158) (lf 138000118448170)) (node (lf 5972959253) (lf 1495245659191197764) (lf 3391845) (lf 882780300735184904)) (node (lf 125905692565667) (lf 16644776148) (lf 1785946) (lf 118758262374436)) (node (lf 12953460909) (lf 7449698347) (lf 1130491476527284232) (lf 891820483728162884))) (node (node (lf 13422895236) (lf 125907571876035) (lf 3227913) (lf 1130514570432561222)) (node (lf 1286173) (lf 14966972615) (lf 3449251) (lf 90169349013516)) (node (lf 95669055742114) (lf 761941) (lf 8486484153190006341676) (lf 7231844337501482516506)) (node (lf 16644571321) (lf 1144045712428351662) (lf 1130496974353940492) (lf 16644571321))) (node (node (lf 3288473613) (lf 126457663258823) (lf 3457325) (lf 5903588682303826657288)) (node (lf 8117414157133615890572) (lf 51133264076821) (lf 125354795368476) (lf 7305793435686459179020)) (node (lf 130303739076749) (lf 827491) (lf 139650460008506) (lf 891802891542118436)) (node (lf 12953559213) (lf 2056419) (lf 16846143582) (lf 12953559213))) (node (node (lf 14161191059) (lf 119310502125705) (lf 3227975) (lf 7453223270889304653832)) (node (lf 2885984291) (lf 9003002017000365523092) (lf 105565599039546) (lf 7231844334202947633172)) (node (lf 11879702699) (lf 9003074083391570215076) (lf 119860995244116) (lf 104465953521726)) (node (lf 139650796044462) (lf 136905708437720) (lf 1130507970812559392) (lf 139650796044462))))) (node (node (node (node (lf 1161964990027153412) (lf 106115691421881) (lf 2056379) (lf 1130496976098770982)) (node (lf 237589) (lf 1663051) (lf 3424597) (lf 891813890416492552)) (node (lf 15235063971) (lf 5973385289) (lf 1572928) (lf 882786896194338836)) (node (lf 12819226795) (lf 131407143526599) (lf 125358956118106) (lf 999906881764573252))) (node (node (lf 13221568645) (lf 13624729795) (lf 1148555360443678942) (lf 138001461477438)) (node (lf 10404369013426501156891) (lf 6376005711) (lf 3457387) (lf 972852292208951304)) (node (lf 1026915284114751620) (lf 52232909840411) (lf 2080894) (lf 13154844740)) (node (lf 12550824083) (lf 1941733) (lf 138001058430984) (lf 999906875724660804))) (node (node (lf 86321394720901) (lf 1026937276696404162) (lf 3211535) (lf 138002265931850)) (node (lf 88521223397525) (lf 696403) (lf 3391869) (lf 7231817308207136849932)) (node (lf 26941055131685) (lf 14832803997) (lf 8043645209526441345082) (lf 882790194729222170)) (node (lf 103916399583387) (lf 1949872) (lf 137998105378828) (lf 103916399583387))) (node (node (lf 9731940489) (lf 40136939708425) (lf 3424565) (lf 12349145096)) (node (lf 6375596059) (lf 12544200348022960848916) (lf 9371927859933582409756) (lf 76972793921548)) (node (lf 8707709974640019669132) (lf 15369789635) (lf 119859653066816) (lf 7305793455477668479024)) (node (lf 69823350956091) (lf 9224480056518695862450) (lf 1130494776270176282) (lf 69823350956091)))) (node (node (node (lf 1335443) (lf 106115557171377) (lf 2056381) (lf 137999850012710)) (node (lf 117108525670547) (lf 14631420107) (lf 3408215) (lf 999900281473581064)) (node (lf 15235113123) (lf 729161) (lf 125357748158536) (lf 108862389141536)) (node (lf 16040583343) (lf 1071983720075411622) (lf 9371981937213971415130) (lf 108864000032838))) (node (node (lf 11074183301) (lf 15235375299) (lf 3162371) (lf 1130512370872401982)) (node (lf 120409073885339) (lf 7449731147) (lf 3391859) (lf 999873891047030792)) (node (lf 126455515504802) (lf 9224371956933029675210) (lf 8043618180232095678508) (lf 118760007204926)) (node (lf 20669825044) (lf 8523735143) (lf 1130514566271811592) (lf 108858631127110))) (node (node (lf 94568470126724) (lf 1026937276696404100) (lf 3326223) (lf 138003608223824)) (node (lf 103914654638221) (lf 6107586579) (lf 3506557) (lf 7231844329804901122060)) (node (lf 1351106279510458404) (lf 140202699612367) (lf 9371900854828492554298) (lf 972878685319921696)) (node (lf 9224227824150620029098) (lf 2056437) (lf 16845684774) (lf 9224227824150620029098))) (node (node (lf 11879456905) (lf 57729796874309) (lf 3359035) (lf 9127657480)) (node (lf 106113677893777) (lf 117112149942421) (lf 102266124582956) (lf 118757188632596)) (node (lf 4228259887) (lf 1035953273856082082) (lf 139650862661696) (lf 891809490222497840)) (node (lf 106115691405487) (lf 17114800375) (lf 1130512368456482842) (lf 106115691405487)))) (node (node (node (lf 872488965) (lf 869299194305052832) (lf 1810621) (lf 1130511270018580522)) (node (lf 116558232961156) (lf 5436432397) (lf 3318163) (lf 882780299124572168)) (node (lf 3020201989) (lf 8120901705) (lf 125358553464916) (lf 93469494558756)) (node (lf 11879702701) (lf 66527500755045) (lf 1130480481410842632) (lf 122058139484240))) (node (node (lf 9664798852) (lf 6778691653) (lf 3449251) (lf 138001460822078)) (node (lf 119859250954395) (lf 13893198023) (lf 3375481) (lf 7305577262904345001996)) (node (lf 3959791659) (lf 1810525) (lf 8486403088396713525292) (lf 122059079008326)) (node (lf 16644571321) (lf 17114718415) (lf 137997836943368) (lf 16644571321))) (node (node (lf 1695919) (lf 127007486189767) (lf 3309863) (lf 1130534363252768862)) (node (lf 8117414157133615939732) (lf 14698569923) (lf 94568469331996) (lf 855785093665898508)) (node (lf 130303739125901) (lf 17047478478) (lf 125356808634426) (lf 7305793448880598712356)) (node (lf 12953559227) (lf 2023651) (lf 16845979722) (lf 12953559227))) (node (node (lf 5570256915) (lf 57730333810761) (lf 3522881) (lf 693629114774667272)) (node (lf 12886220944) (lf 9003002018649834406084) (lf 125355869110316) (lf 7305604288900155785236)) (node (lf 4228243495) (lf 1603336999258325028) (lf 126457259802696) (lf 909831590682116158)) (node (lf 139650863194298) (lf 25233924200) (lf 1130534358689366042) (lf 139650863194298)))) (node (node (node (lf 2483200005) (lf 13356277955) (lf 210015244632126) (lf 1130525563669954602)) (node (lf 5972860937) (lf 1495245658788495372) (lf 3424613) (lf 891787498379329544)) (node (lf 125905692565637) (lf 16644776136) (lf 139652607492186) (lf 96768432144426)) (node (lf 11879686289) (lf 6644391979) (lf 1130493675550572552) (lf 891820485338775620))) (node (node (lf 13422952585) (lf 125908377182403) (lf 3293449) (lf 138001997496390)) (node (lf 18143888236565) (lf 16040714439) (lf 3539321) (lf 93467883945996)) (node (lf 102266259734699) (lf 6241820701) (lf 125355869110316) (lf 7305631313796454940698)) (node (lf 16644571321) (lf 16040960177) (lf 1130507969470382092) (lf 16644571321))) (node (node (lf 2214731785) (lf 126457663250626) (lf 3211569) (lf 81372987424776)) (node (lf 2214846491) (lf 51132995510293) (lf 139648446742556) (lf 882782498147827724)) (node (lf 6936768500368374268044) (lf 843875) (lf 109964048269376) (lf 891802893152731172)) (node (lf 12953559197) (lf 2056371) (lf 2056296) (lf 12953559197))) (node (node (lf 12013756563) (lf 119310502109321) (lf 3342663) (lf 8191093033839028895752)) (node (lf 2886000675) (lf 9003002018649834291348) (lf 109963645616186) (lf 7305631310497920057364)) (node (lf 11879702695) (lf 1099008066820014244) (lf 125358553464916) (lf 891820490707484740)) (node (lf 1581121) (lf 136905708437688) (lf 137999447359520) (lf 1581121))))) (node (node (node (node (lf 1204357) (lf 106115691389105) (lf 3113052) (lf 1130507971215212582)) (node (lf 696341) (lf 745547) (lf 3490133) (lf 909828288926007304)) (node (lf 11476983971) (lf 8120901717) (lf 139650862661696) (lf 909808493958610964)) (node (lf 16040452267) (lf 131407143297191) (lf 126458467762266) (lf 107764488405060))) (node (node (lf 10000375941) (lf 14161600707) (lf 1148555360443678910) (lf 138002266783818)) (node (lf 10404369013426501148690) (lf 7449747535) (lf 3285391) (lf 999873890375827464)) (node (lf 125355869642884) (lf 12765570287955625001034) (lf 126459138850916) (lf 1507408)) (node (lf 102266595197074) (lf 1941677) (lf 1130507969201946632) (lf 107759119499332))) (node (node (lf 95118293082253) (lf 954873085387358340) (lf 3244303) (lf 1130525565817438282)) (node (lf 88521223397517) (lf 6107603027) (lf 3416479) (lf 7305604284502109274124)) (node (lf 26941055131661) (lf 1826911) (lf 109963645616186) (lf 882790196339834906)) (node (lf 105015911276715) (lf 1933488) (lf 1130534357749841932) (lf 105015911276715))) (node (node (lf 10805715085) (lf 57729796874311) (lf 3473717) (lf 108860778528776)) (node (lf 6375858207) (lf 12544200349672429617172) (lf 125354795368476) (lf 87970862596116)) (node (lf 8707709976289488437388) (lf 15369789603) (lf 8486484164185122619456) (lf 882802289357127728)) (node (lf 8523358271) (lf 2040053) (lf 1130496975293464602) (lf 8523358271)))) (node (node (node (lf 1597587) (lf 106115288670369) (lf 2007277) (lf 137999850209318)) (node (lf 117108525670533) (lf 14631395522) (lf 3359067) (lf 101164197412872)) (node (lf 8338730055520019054755) (lf 991321) (lf 126457259802696) (lf 10738073632)) (node (lf 1450033) (lf 1108012517094375590) (lf 136354743648356) (lf 111063023091786))) (node (node (lf 13221666949) (lf 1613893) (lf 3260675) (lf 1130514569895690302)) (node (lf 120409073868947) (lf 6375989319) (lf 3424627) (lf 81373255860236)) (node (lf 15436406946) (lf 9224371956933029675162) (lf 102266124582956) (lf 13153992772)) (node (lf 20669825044) (lf 17114718439) (lf 137997836746760) (lf 111057654382666))) (node (node (lf 1216014783430770704) (lf 1630279) (lf 3195163) (lf 16845176912)) (node (lf 121506840682637) (lf 14698586323) (lf 3539325) (lf 7305631306099873546252)) (node (lf 97318390292645) (lf 14967062734) (lf 119859250413626) (lf 855785095276511268)) (node (lf 9224227824150620029082) (lf 2007267) (lf 16845717546) (lf 9224227824150620029082))) (node (node (lf 11879587985) (lf 44535120437257) (lf 3391803) (lf 5903651732698609958920)) (node (lf 105563922071696) (lf 121510599237829) (lf 116559775957036) (lf 9932963860)) (node (lf 3154468903) (lf 1876069) (lf 116561655005256) (lf 96764003221552)) (node (lf 140200686117051) (lf 16712130791) (lf 1130514567479771162) (lf 140200686117051)))) (node (node (node (lf 2483101701) (lf 869298094524989600) (lf 1126034063100707004) (lf 1130512369530224682)) (node (lf 116558702747780) (lf 5033730061) (lf 3514795) (lf 7969876220142187741192)) (node (lf 6778363941) (lf 136903762026697) (lf 126458065109076) (lf 96768029491236)) (node (lf 12953460911) (lf 66527500755017) (lf 16845438984) (lf 12348883024))) (node (node (lf 109960827576452) (lf 97926681115941660810297348) (lf 3383707) (lf 1130534361105285182)) (node (lf 981886983818403986) (lf 14966972619) (lf 3408249) (lf 7453151215494289850380)) (node (lf 3959808043) (lf 6241869909) (lf 116559775957036) (lf 118760812511306)) (node (lf 16644571321) (lf 17114718383) (lf 1130534357481406472) (lf 16644571321))) (node (node (lf 13825851536) (lf 113263121064130) (lf 3195179) (lf 5460866824533992112136)) (node (lf 8117414157133615939724) (lf 14698569875) (lf 116558702215196) (lf 972878683977744396)) (node (lf 97318390243469) (lf 139652943790286) (lf 126456320278586) (lf 882795692287361060)) (node (lf 12685107373) (lf 2023635) (lf 2056272) (lf 12685107373))) (node (node (lf 10403094675) (lf 57729796874249) (lf 3547567) (lf 693629116385280008)) (node (lf 1335331) (lf 9003002018649834406036) (lf 126455380754476) (lf 693635711844433940)) (node (lf 7449468967) (lf 1099008066820260036) (lf 136352864600136) (lf 104465953325118)) (node (lf 1144019871287689390) (lf 25233924184) (lf 1130496975696117792) (lf 1144019871287689390)))) (node (node (node (lf 9463472261) (lf 13624713411) (lf 210015244501054) (lf 138000118644778)) (node (lf 5972959241) (lf 1695823) (lf 3457381) (lf 891787499989942280)) (node (lf 94569074278532) (lf 136354006204616) (lf 1867876) (lf 118758665027626)) (node (lf 12953460881) (lf 199018987405386) (lf 1130494775062216712) (lf 909834882237677636))) (node (node (lf 109960827576452) (lf 125908377215173) (lf 3178765) (lf 1130525565549002822)) (node (lf 18143888236557) (lf 16040845519) (lf 3187075) (lf 96766418878476)) (node (lf 102266125508770) (lf 761885) (lf 136350985551916) (lf 720660608143589402)) (node (lf 1531963) (lf 1949932) (lf 1130512367516958732) (lf 1531963))) (node (node (lf 3288473609) (lf 1646665) (lf 3309873) (lf 5682263782215928414216)) (node (lf 4228128799) (lf 12544200349672429731908) (lf 8043618171436002656284) (lf 882782499758440460)) (node (lf 8707709976289488486564) (lf 811075) (lf 9371846814931498893376) (lf 90166933454884)) (node (lf 12684992669) (lf 1859795) (lf 16846274670) (lf 12684992669))) (node (node (lf 14161240211) (lf 118760746303684) (lf 3490125) (lf 8781388844198808289288)) (node (lf 11208532131) (lf 5973368903) (lf 119859250413626) (lf 720657309608706068)) (node (lf 12819243183) (lf 1892455) (lf 126458065109076) (lf 909834889216999492)) (node (lf 175926223028272) (lf 136905573990584) (lf 1130525562998865952) (lf 175926223028272))))) (node (node (node (node (lf 1335429) (lf 106115691389089) (lf 2056429) (lf 1130512369261789222)) (node (lf 5704491029) (lf 6107521091) (lf 3539285) (lf 101164197216264)) (node (lf 12013854883) (lf 729173) (lf 116561655005256) (lf 118757591285786)) (node (lf 12819226791) (lf 1108016365720846534) (lf 136354072559706) (lf 108863999836230))) (node (node (lf 11074117765) (lf 15235342531) (lf 1148555360443547838) (lf 134704671424600)) (node (lf 102814874558611) (lf 5302214727) (lf 3482023) (lf 74773770665992)) (node (lf 1324114368627269666) (lf 12765561280206010400794) (lf 136354743648356) (lf 14497022040)) (node (lf 2523172) (lf 15906676909) (lf 1130511267736879112) (lf 972885278631592004))) (node (node (lf 94567664820356) (lf 1026930679425286276) (lf 3260687) (lf 138002266128458)) (node (lf 121506840682651) (lf 745555) (lf 3441021) (lf 693631313797922828)) (node (lf 24741897609229) (lf 8523604059) (lf 9371846811632964010042) (lf 84669375315994)) (node (lf 105015911211163) (lf 811091) (lf 137998642053140) (lf 105015911211163))) (node (node (lf 11879456909) (lf 44535120453641) (lf 3522869) (lf 9127460872)) (node (lf 1318945) (lf 119311307530437) (lf 136349911810076) (lf 12349243412)) (node (lf 1433647) (lf 15504007363) (lf 9371927879724791709760) (lf 882802290967740464)) (node (lf 8523341883) (lf 2007269) (lf 1130507970409906202) (lf 8523341883)))) (node (node (node (lf 1597603) (lf 869299194305118384) (lf 1941725) (lf 1130534359494672422)) (node (lf 85771907383428) (lf 119860593516738) (lf 3490139) (lf 7305793433487435923464)) (node (lf 1351717) (lf 66526426865737) (lf 139651399532616) (lf 118757993938976)) (node (lf 11215908654132681342992) (lf 1108016365720617126) (lf 136354877866086) (lf 972888582535184458))) (node (node (lf 13221798021) (lf 5704851525) (lf 3318163) (lf 138001460625470)) (node (lf 102265051635858) (lf 7449731143) (lf 3506547) (lf 828743704692031500)) (node (lf 15436464295) (lf 9224371956933029609626) (lf 7822320301741961707564) (lf 118760409858116)) (node (lf 2539582) (lf 16040911055) (lf 1130522262853320712) (lf 118754235842640))) (node (node (lf 1433745) (lf 6912811079) (lf 3277083) (lf 138004682096720)) (node (lf 6936696433977169445004) (lf 14295916739) (lf 3359103) (lf 720652911562194956)) (node (lf 97318390292621) (lf 17047478490) (lf 8486484160886587736122) (lf 882806693040783396)) (node (lf 9224227824150619963546) (lf 2007219) (lf 16845881406) (lf 9224227824150619963546))) (node (node (lf 792721505079361672) (lf 57730333745221) (lf 3408193) (lf 828747002958528520)) (node (lf 10805805200) (lf 121510599237781) (lf 119858310889516) (lf 828747003763834900)) (node (lf 4228243499) (lf 57731139018789) (lf 9150539933640156676168) (lf 882809992917844030)) (node (lf 140200686117039) (lf 17114783975) (lf 137999044706330) (lf 140200686117039)))) (node (node (node (lf 1409392645) (lf 1597507) (lf 69826438225983) (lf 1130514568553513002)) (node (lf 2214764553) (lf 5436383245) (lf 3375461) (lf 8191237149027105013768)) (node (lf 10773348923200854310916) (lf 14564360392) (lf 136353669906516) (lf 12349374500)) (node (lf 106114751766673) (lf 66527500738633) (lf 1130488177992351752) (lf 118759604682840))) (node (node (lf 109960827576452) (lf 117111478853827) (lf 3178761) (lf 1130512371275055172)) (node (lf 119859250946194) (lf 16040714443) (lf 3424633) (lf 666609716033650700)) (node (lf 10994520702001000833058) (lf 761947) (lf 119858310889516) (lf 828750302701420570)) (node (lf 2031801) (lf 140203773452495) (lf 1130488178260787212) (lf 2031801))) (node (node (lf 1140957193) (lf 126457260597442) (lf 3244331) (lf 5682227753418909384712)) (node (lf 8117414155484147122316) (lf 51133264076869) (lf 1277980) (lf 101164465848332)) (node (lf 130304007577741) (lf 6913040483) (lf 136351925076026) (lf 882795693897973796)) (node (lf 12685107357) (lf 2023603) (lf 16846094424) (lf 12685107357))) (node (node (lf 12013707411) (lf 119310502125765) (lf 3178821) (lf 6272631650169745866760)) (node (lf 2617548835) (lf 9002984002601856041108) (lf 136350985551916) (lf 828750302298767380)) (node (lf 7449600047) (lf 1099008066820260004) (lf 139651399532616) (lf 972881985465417790)) (node (lf 139650863194286) (lf 136905775325369) (lf 138001058627616) (lf 139650863194286)))) (node (node (node (lf 10000343173) (lf 14161584323) (lf 140204310257855) (lf 1130534359763107882)) (node (lf 1269787) (lf 5436465227) (lf 3539301) (lf 909801896888844296)) (node (lf 125355869642914) (lf 1794139) (lf 1884262) (lf 118759067680816)) (node (lf 864788446912544912) (lf 199018987405354) (lf 1130496974085505032) (lf 909834883848290372))) (node (node (lf 1155085) (lf 125907571875973) (lf 3195149) (lf 138001997692998)) (node (lf 15944730714125) (lf 1513254010252492816) (lf 3219847) (lf 118756651761676)) (node (lf 102266259726498) (lf 14832853205) (lf 139649520484396) (lf 882806692369694746)) (node (lf 34638576050203) (lf 15973843120) (lf 137998105182220) (lf 34638576050203))) (node (node (lf 5435957257) (lf 44535120453701) (lf 3375413) (lf 5903624711100845686792)) (node (lf 6375612447) (lf 12544200349672429731860) (lf 116558702215196) (lf 891789697402585100)) (node (lf 8707655931444491223180) (lf 811043) (lf 116561118134336) (lf 855785095410728998)) (node (lf 1564735) (lf 1859763) (lf 1130491477735243802) (lf 1564735))) (node (node (lf 1220629) (lf 110514207752328) (lf 3178833) (lf 855785093397463048)) (node (lf 11476967587) (lf 188022797303890) (lf 125356808634426) (lf 882806691967041556)) (node (lf 16040468655) (lf 57731273252903) (lf 136353669906516) (lf 107764488208452)) (node (lf 175926223028256) (lf 2089211) (lf 1130534359092019232) (lf 175926223028256))))))
set_option maxRecDepth 524288 in
private def p13586 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x66c02a45cb80da03ba07ac001080203d431587df057618b42ddc63507321844149814f0b75170620b86448b7b0d24322861b029e0a4c2e040f5800203d44314127841a03b207ac0e1053a0adc15d86390c0e05cc0268443097e11540b9805105220a4c31b85bd029e00a430a8877008d000612682a104ce0004304845301ea18c407187ca81eb0934000860908a60a8407088928003099c15080010c62181407180f508a61f2a07ac2a1056e18b407a888f06fe18ca07ac47909621114026829302da16ec0a7861080030a84000845301c2014c2fc8403109e177409f80f5024e172a000c0e10542000402681730b95000615b82a10886111425f84b1089a11e4000888d0873176c1bf85ca800303842fc8001043202940df84388bf3180420083ff113e0d5210bc2170432228432140db87fe100c06d81f90bf1228e104862e91431004147489f8c020af4431489d857218ea44dc17b00a922662df814f0c3118261ec83d107fe1822439c18910e5225e1ec83d107fe05fc1dc883f071918fe0bd863e910b0ffc442460982fe1822408c2bd0c9d049e1c0812682ef05dc070804d088a12c423c840107fe185c30188971022185244bc381111e186244ac29f0c75053e0bc814e9127013415fc441097a11fc15f4635904e18d2448c3ff08061562300c60110c5223e14f8219111b099c128488b86b61f12300c4010c022202444c2a300be0afe13382be910f100c0c2813f001e100415b828e910b0ee41be81268873100c30b8643020a061402f84388c130e341dc4601856e0a2a21cc13f04ce182407f81730c02013400a8445087200c2441c8730c750d2620b83489103176419185d28563194c191882882e30ac40b781710c5621cc31a42b1820a184430a887305612166158885890f321cc31e82a30c7520a620088288c7f21cc31f88790c75216630881710c69213e20083ff0806213c42c8550909f06fc2e645f3909e17ca43fc85b0c35138e20083ff082e0c8c27142b182de0ac243ec16f0f9521ce1ff8872850f06fc0008287014921ee42286388c931f7c322444b88961904153864890f309d415f460f864613160df854c88a7114c0ba81770c09114e30781730c6911262248644824f114c09344ab898a12ac1e4487781f606fc0a081368acf10041ff840303c207942a8454388020ffc201856703ce150a43ac401069d21ce1c283b8856305dc30f42ad85620ab2438c3ff1073100c41c414f8806053c09d480d901a069a3e5c04d057e1f2c220486f82fe0ef20c0c181040121b6033819e90d706241df4869837e04da433c055025621961d78863880e0ef240ac81500ea0362430c179027d0416201810488db1314236485f803e1f8242ec06d01e5178600980150b6e1784238c06702aa067a0c0c4b708e104160828181027d216e20083ff069d21662ec84170bb9215e0bd812890ab0fcc261c405096a131426140b5800a007406c80b490a705ec40e485187520efa25bc4b9096d12062628480899f1344267841c909f17941cc85ec8f931f242cb4825904a209a426c407078920960c588249097100430b87df0c29212602e80590b2510e62588438908f10042d587df0b512116200828a9087069c40683f29083101c1df4035803e00d23e2c3c9080a1f142544435886a107241fc2b908b911ee2058409003a007c06b444b85560abc31c443188f60134218844a907b01341288445096211e222ec40107fe0d5222dc00b027d11263ef863c887f01040c7843f085f12fc22d4191809a11240c8842f08b9113e252844e9077100c1ff820503e520e60be81f8906f031441948358816101c201816102ca060c07f813e8413100c1ff817d041207d2419c403080202ca418c1f902fa0852417c063006520b600e803288a7114c026842f089104960c1813a823f047c0038124905709ec01c42ad88020ab415488298c821f7c3244827880e20940be83be904b100c411c3ff03f1208620183ff103f013c0fc481d81fa04a240dc21b04ad20660048817801e047221ac4cf086a13062608404902b100c409c401016d204615c83548faf0eb4212446b8fae11aa083c10702120f8a407c3e5062a0fe2400c80108d5203625a8461898a1182405c4b507e910ce25b843308e207f2404c05306a5201e081801088d3134423447d789a2117a231c1a9080a1f5c23144ad895a0f22241c4b9090520161ff83eb0849200e10283c2891b1344246480189a212ca3ffc06d033d1ff61f283f88913134424447fb880607340e781a102711fe63f983e28fef12e423147f5833a065402a47f3801600341b547f182161fbe0c281388fdb076c20a47eb87ce0dd420782f28fd3001400682448fcf00b412547e5839a074407f87e3830604e23f0c06b00651f7e1598223051d074620181d08fbb01441a647db80a203ba01ac06900691f66202849b0faf12e426341038202040c1f147d5856609523e9c3bd078a05fc3e8c2bd00a91f3e034803287fb0f941fe47cd80d600da3e5c4bd08fd1f262d583230b611f1e0ee8414864b0cdc1428325080a12343e2c4d1098112660c2813a86e30fcc1b884b508b3131424c414b8296101422c84a709911f0e19b8285064d1f061f987bf88361ef625987bb89a2133a3dcc07d01611ede1ee83d5071a0e1c3dac18902511ece16782d10021) (q (ReplayFast.packedGroup 6 0xca026c84d07fe21d402640ed854e2252026c04d0c5a00042d2806b01c318bc148862900b7008c019404d808204140268617037e1914200840311220d1c2a6404d808201340a7806b02f60414205840907b20f4402d80d501c209341c380ed0255016e035882c809b010408280f5042e016c02640f582de186c19180f4842f05ec14e82a710f1016e08282170c96016c30c4217820a01842fa805b0bf905de15d8872809b05dc082840108060134325860f0c3101360268445096211e422184bf089a100410b83230a31085e0bd81050c361944143812f06fa0e1431e826504a107d60c283b883d301940794041808221320b9c2850a5505c600e882e82db00843e740fb80421f82070c401080603ec0df816d055605c426e80e10bfd05b61cc82b081f7187c2dc85f501f6186a0a7c001081610242da87c90b6216640b8859f029e035407d85928083218c0208607057601040bc8403027e053c304805101da000406d85aa81db001c01940db800216b4149859280af036c07640418ba601042e485cd00ae0aec0bf80e5026b01ac02a40578b9e015c0df888103d10396000859481c302f42e240db88f600ca02dc1bf064607a201ec0230079015e15e86088003000402b818b104d015e20188230001010602085dc80032134000886280830e642e640018b9e000402d87f50145000602080010ba9010615d85d080030adc2e980db020a0af4052829d00ae05fc2008403000202dc005812b06fa01040b785cc8003036c082826700020af4052829d00a2015c0bf85e502de01341488293088217a42db84bd0052011c21b81990bc200c206dc2b70ba60af4052829d02fe100420180db016e002c09f80e102de05cc30140e180ae10e402040db80020af4052829d00ae178c0b9804106fe17c202dc5cf02fe000420584090802100c072805b0bde20cc05b807501c2015202dc0e50002102c20484010806016c06d88730bd620cc05b889b00ea038206dc40100ae039430487df00b6036c0b78897014a1124142864704ea1f2a02dc05701ca036c0b7840105421174052804d050a110425e847f11120a2c32240578002016c02b805f0bf616fc41b85ee81cb0adc14285d281b7036c08285cc81c3019c03680d881b703840bf80db0c120934300884b0c32180c30e829f02e609d441f80a50f95036e0bf82b7050a036a070c05700be226206dc0010802100c2f6861708b602da052c0e50bb10106218888e8003000402e805f0c420294000805b00810296000805f00ae01742fc84010806188431784c51131028e2b3854280e7014c0fc4001909a0004082817b00e60a7405180a511060ab4155883f02d90296051829d054e211432140a3853a0a84152829f105221cc43d4073800205ec051807301c2228c06d4073800205ec1ff840303f201cc051800102f604142fc80a5110618bc1c0861902e2193a052c89d014a186409a862f055605c620083ff080606fc20b8550826b193c052c2bb0c7501ce000817b07fe100c0fc80a300e618bc15f8001020a05ec0518073014a216409a40a587fe0ee430c837d0c5e085c326816f04d220f2039c0730146000405285d9056a20441cc864280e7028c00081050bf201cc42c862f026b0aa40264073856e190c31780730c31028e000817b08020ffc051813501c2036c104835502ed04d609a800107fe05ec20181f501461fd209ac0a3000204d40b883490703041420083ff06aa0aae200863d0c36194c3ef82aa869321cc22e863c82e3028c000817b026a05c40268441097a11fc082840106920aa430886350c561f7c1cc862c8693028c31f8000857f10041ff83550bb10aae1cc86448553111c25284910bf20d242ee40a3800205ec1ff840303f2028a0f4c40108061532051c0a310c50296082887e8147000408285f9057a0adc15d8177026a18ac30a863900e706fc0b7804d0736110c25f844d014601cc052417781c2038c3184135800204142fc82bf009a03d620083ff080615342c4813503d21842020c3ff02fa100c0fa8205041217da000c3ff1072000431780010bf210041ff8041053a0d5407a416d88020a74145844a81eb0a7420080f5055a194c15782ab0c92183207ac29d080218243ef864b0552190a020c041000211742fc840107b20f441ff840300a60ae415e82b510222274305864307220e042a7858b0732078c0bb8565033204ea020c0e10002010407a8453009a111c25284910c9e192c07085f9069103ee05e84e281eb05fc300860b0c3205cc07d88848083038400085f908020ffc201805301ea114c0268441097a10f4325864f082e15440df8619113204fc09d8013000e002c0a08041010602e404785c680e70cf403987c481eb038400082b70576190c305863b043205cc0268445096211e407a825104d2193207ac37f0c99000642d8401000203d422485bd0c62181431580e30fbe18b42dd817f0c0218cc308827502da1f2a224c40105460a7c22445bd81ea00042fc85c308a6183420087df01c201342fc83ff080616f40df85510bba0e642e045bd888e129424880e10bf216f42ee412780da049a306c40107fe100c31e8641082e15440df86150c0f05e430045c381c21004304817f0fbe180430380e102e61f2c13a86470526170c03380548c0f183413a887d0c051806201813b0bb7) (ReplayFast.packedGroup 6 0xcfc2f345ed85160a24166821d054117ae15e818500a917a615c8474896f12dc1f945e78156177a2f2c3d50ff905ee0bd812e8bc708cc25c45e184ce1722212c1d1029a1092194c07d0651177e16682f88bbb0da400845db874a067a2ecc307061a15fa2eac03b00720144004825485bb0cd416282dc8ba710643de83f48ba3047415545cf816a10522e4c5c904da09c43d545cd8ffa0f5417a45c584ca17122e4c79904ea1e6a2e3c3a3047d171613086928b870d84198438f88c206b21c5c38f07a60e2a2e0c2630efd16fe2df873b017e1b322dfc0c101761b122dec3e7049516ee2dd865f0caa02f432e45bb8b76196405f866c8b77030405d86568b7316d434145b787460ac210ac1d9033208522dac26704da1dea2d9c15f034d16c638480970dcd16be23081a88b5b025c37445ab882a0d0c12245a983a6084a2d3c3610719169640283eb040a0a7a2d1c3dd07c204322d0c07b00ee034a2cfc34101b116761a182a48b2f00742cb459b804620aa079c05101e50ca619480b6820f041c094459984560f8a2cbc063006d165615b822b0511164e1f587fc8b17100c0e984148acf0eb42b2c3ef0655154600f8038847f0d841584239847208fc00840db800a036a2a7c0290095150e1d683bc8a57077c1a4c3ef0691144e1f5829e89fb0fb414f437986f20fe416e44e3867211ea26ec115034d0cbe1a6832e89a31bdc37780bd0d5d133e0d4840509760fd2266c39b08c9132e04181a8890f101424344c9818202ec36342df85be0dea263c4a905b903f60bd80fc8257144c118850682170f8c08581d081fb03f4095406d80da08340cf44c580da0152261c2bb04b112fe0bc8138897b133c25944b986b20dca1cfc29305221ac20c7c02b012505a60be81f0826f060c02a40dd82d2063c06e813682630e7c0ef81310395055e0ab84b180ce011a04ac075015d024604a8005012112be16682a4895b0e8c1e2424b87461052121c2430012092a254c3f90701129e19f82cd05e9129616682a08947043c0d343a186fa0f241d0421f87ba0cc4158802f043e091224dc3410935127611682a4893702ac17c4483847a1faa16fc48305bd12561b283630021124e16682be8923064c2ed448f83aa1052193c335064d12161da805488ff0c1423d447d83320f0223dc4c307e90c9e162832688f3001408e4475843609dc12a447386521ee2235c0af016601f415f44678052011a22ec3bb0829116e1b583e288af10441de445586861052229c227044a0f8a228c3b3065511361058414889705fc0cf444980ce009c0aa8046888f0ae412d444585720962221c2b904a9110603480f2887b11ac0e04439834e118423781fc886f003c123443187ca1052217c4110789057e1bb845e82b7057c208815a885b1f641b940cd80ca011a065c0cb019a1052110c221043e0f8a215c01f0065006602c8019029210fa214c337084f0dec3fb81a6884b100c3f244238056047220bc4b90959104e25c849a86eb12f41ba440b88ea11ca202c47508cd0fee24a848e87f3125424243cb892a11f21e4c4a709450e6e253849c86ef13441bb4391892611421c2c4cd08090e06265840486fb1324202437b898e10121bcc4af07910dde25483c8800710b400143758856000a1aac3ed101d0d261ff87d686630f9c1bb432f87fe10a2196c3ff0849073620181cc86570ffc21142fb87fe109a17ac3e905e90be6200832c85ef100419742f388020cc215fc40106550ac61f38374855b0f9c1bd42ab87ce0de2154c3e905f50a9e1f482f6854b0fa417942a187d20be214fc3e507f5073e20181ce8397100c0e540578506015a000c001108d0a761f687fc850f088c3ea427980421f32128c0010b69093600085ae843300042d64217800216a20bbc0010b4d05be00085a082bb00042cf414f80021672082c0010b3503d6000859281db00042d240e1800216ca068c1d902b9033e0688413019d0376217845480af21c4020404d816a20ec020c0410c4a01340208622809b0104026840b041e015a020c0410802100c06e80b7000a1f3c07240dd8816013410981b081b7003412440a388062182026c041009a100420180b7000a028a05ac0010b45028e036803301c9015e14280a2809b010407287e1003e102c2048401080602d2020c84d009a17b402081050be605dc2f582a70bce17940b780010b2e17bc2f8826500ae03b42ef405781ba01843e5404d80ae013400085a500d203843164057809a03d406d806900ad036e02680f500d2010406d840b041e00ec0198007029e0f2c1ec83d1036e04b41fc8279070d053e07a8041009a01a401980070f6903d607a81bf01b601340a7884082e703f43da414f808204140a78065000216842058401080e100c0c487b501fa166c0ae81430a561f443e4414f800216842d5840b0802101c20181610b2605140b940f5809a010408280010b3e01a430b8033003a008c2dc82950c25036e431804d0082000406d80ed0b55036e020804d029e036c076c06d02f603d4003886681b705dc07680010b52036c10c8177000216a42d685b304ca06fc0b7806d02f610041ff8403042e067c23881410b3603e44348457096211e4128837d07720af43e484fc842f000410685a2829f010402681050002167c30c814f003a0a4c2dc414f800204142cf80f580da))) (q (ReplayFast.packedGroup 6 0x15e20ffc15f09b906b604f81ff035a0b161ac8305058612aa139c2db05ae0b6426641ad813e14f408a82c306b206b43e241ff8afe157c29a8359022a0dc41c9857d06920eb40ef8599087107460c2828480370cdc23182c70035027e04f80170a3904c60d4848b05fd027e04f83590262193c0e881ff058e0d1c19241ff86b214dc08a8273058a02240d3846508be0e6c1bb84b9058208b40ff8315054909ce199834304e61f120d6c35905860ddc24b845f03590b161bd87c5058a09ce161857883a316240e8853e826309bc04f835906be0e840988537066e0f1a098c09f04de0e840eb81150852045431c81a7011209cc232845f101e0d541e487bb07ae04c42c243c783ca10d21d0c589073a14fa1afc63306bd0e761ac81d086bf18042b14273822a069c232839b09720cdc0ffc2310ae1074608a82c70b6507163228558813f02ac0eb809f030a074204fc09f059a09bc142409f813e0d641a080ab03ae09cc0d181c503d2034c0e7807f01ce077c0d4845f08c211bc0ff86190abd0b1620b82c1082507460eb80ab06820a141f082cd058a074204fc09f0509042e201810b03a10a161a080ab050a126a04fc2cd013d01a603480d8838b06840e2835e8703201415e855884e7075c13981d086fb0f1407d827e86eb1f642f1435f8fde2012162c00700160b12069c0d301aa0094049435d810a121a1adc35b06f10c9e0c4810686430ac4017811c85c7100c32042cb8f7e0fd2164c32109410b1604980cc813f02ac1a081d7013d035e066802901ad0a6e017881704890a1632482f284e7001c005865684df06c4289409f87c20b540e880070cad005e04f801703ae197420183a3073a0cc41998235821e109a04fc419013e02ac044823504970214231423581120e041fd8579058e1f0a00bc235002d06160f68184846b0d0412540e3856a0a22038c3b30779005e00b85870832022403882c506f61fdc1c083fb017206f429e81a702260444001846280e310642bf4017802e1064044841908fe15e200bc01700e21064044847e81430e8c2e1401b86f61fdc0d3801b07020fec3e2835f000501c620c808904ba02e41b681bd0a6a0a141c0837b07960fec3fb81a9034e044c0888003078e0b2416583a106ea051c23b82350535000e19284170f86038c1ae80710005022619c8692802f06f405c8419002e028419c80890caa161c32f8325068a159a044c339070a10141c083fb09c60c3c2b88531050a0b141938463034e0c943e2807101120444071835d0005028620c826e81030e8c1564017883209bc05c8339037a0e041e583f907f609cc2ba86550b0e1ac411783250f8a0a1414d82e301c60d7c1ae80170102000e050844f000509ce19c8385080a131c271830f0ae20a141be81a70ae60e8c306426f8d2615fc2b68579050a11ec1c08855079609bc13946b18caa1f0c2c340cd81a6033406b46af87660d32349c3370af1131e19c85770b121a4c18784c68a0f14541ca85068d2708bc2bb466d86ca047232fc58f0caa222a32ec3df06ca074232cc3350b0d195e04981e88cab161c162857e85c7161c2bf833505c5194e32181ca8ca3194418283028ca315fc184856c86070c0c2ba464f87d607b431f86458c8a2012326c2b5056e0cea325c31b0549192615a835283d3075c0f446478c860732322c2bd0699190e0d081a3002106160e683d7030907a606981e901ad06160f687fb039e0614196464183961fc41f1463f83da0bea20dc21d051104c61ad83ab0262106a20cc3430497075c1f3840304950e761d1843086430e541f9885509661eec190841885330e341c482bb04a909ce139829886fb0e741e4833706f918f6081811c891711842454625822a189231dc3370b0d18e608a842689ef045427b41d183a21f8c0e646378c6611ea31ac3370b1118ce19b85628c630cdc2c1462f80fe133a312c37b08271fdc20981ab0c4a0dca310c37b0fee06a4310847a89430e54250462d80fe133626684b88c5704542784629822a14fa30ac0530c291896116807f0541139e19e84e68c470cf426b44e5867a1392310c07f06020bd2115c3a3045517d61d183bc827317d409c447d874a11f2219c43307e51286250839c8c3f0e941de461d86b21f122fac3650be910661d58418898f0b1426344ab8956202a30dc3c10515186616183768c2f0da442b461580a2067c1e1461390de0f12308c10f0661137626e853c88b320341fa42db87ea12d422c8461035b12e416d81ac8c1f0f942c5433b87d60caa043c33b010d16660c683c2845308a42cc460d821e170a115c00f001208aa2e8c05300a217421cec35b07560e72305c2b700a917460cf83c0845708ac10e85d08c130ce426fc33d09bd133626681aa8c0f06641e244a9843a0042172c4a905c9181623d858c8c07088c15982888c030b1c3e2448f87ce123a1c7c38f07e917fe3d982a505ea08740458010891f100c2474435868e10d224ec301093917f6005800d027e014c14745fb801a002404945f9831e02dc06b44b790020702250c4b7094117de1b083ed070d0e3e1c784b48243002409043c1856e0f020cbc19702c912f625e83f48beb03fc1554087810e118a243c2e5090e06b22f9c185077d15661f582fa887f15541d5855880b3016421f45f180d200ea2e2c2690b8917be0be84c48bcf) (q (ReplayFast.packedGroup 6 0x4fe0b085f3027d04760ff845881eb0e8c0b181650556064c1b2813e81cf058c0b28193027d000e290830d000502a62d88662800702a40738003074603d42c8816f059a0a8415882ad011a19b207ac0a9014a039c2c8816f023a03d20b7c63508f502a605283a30152170c087816e81eb0dcc16d80f506a505be00b84590ad205e429e40a98a4202a41d183f5096a11840b740a98152148208ec41b056e1852054c0e7048208ec05280030746060408e82cd05e602a4008836507ea12d42308611034d04761fa84bb081612d42368461002e18dc08e818303c607f40d381430381060e2a685550592151208ec52d03c60b2c08e833708f5060605283a30ba2106a0bcc1b50aad05be25182ac81cf039c290416786060f0a073c0e70959052e010803881cf029407a818d0006009c1d1814b02ce04140b7821f08ae05e4073818107e905e600b80d501b201d405b81bd068a148c1fa85d309661eec16c841c82df0294281413b82f204ea0b3c22b051103d602980f482970e8c0a54003800612b20a5c5c70536170a001c003014a0e8c30987fe827b008c01c4003827a000c013834306820fec142413d8686000c0138404820b0c0c22540ff87460cc207ac051033d02960ed81fb004e0e8c1f380f50686162c20a840101fe05040cc83f9106a058408d8119008204fc443803905060f040b3825102de03b40008351055e2124052819081ff0f9c1d181db0686105420080ff01d604144128041078208ac14741058746065410480410c160ef207fc3e703b6105c20a40f583b6009c1d183e7020a052c2c58415080203d40cc883502c201042fe85f881eb060c18e827902da09340b780f5034605140ae80ff027909e613c83c68307076c06a80d90756108a0a5c14b0746181a0a5c3a3078a0f240c181050666083420c81a303420c140a5854882030f7c080832087930e8c3038002830704140ed802707460f2421481990232060c0b0414b821e0634099814a885304141fd818f020a0fec1e48341004e07321fdc00b08f10f261e480038666000a082c1db004e0e8c1f383f907f6162c20a841701d60c7401d824d01ea04140d18149028e05bc0ae81950275105e40a80d487f70fec19983a30b86105c0d08855083f0c142834417882e106618e8726882f0e8c209c20d07890c3e2a2830f0a910fee01383fb080b0d041d18331055a0d8c3f48245005a07321fdc3330746009c0ed83f900050f2e1e586ea87f306640b243cb8cd2025c38743c9836e08520c1c213030604fa1e3c65104990eae0058812873b228402042d78686192a0aac7b30c9504761d58538804f055416b83a3073a009c08e836505610e860c583b882ab0b5c1d1815505590e7616b8080870b0d0416a80a9070a0e6e07182f2870b0d0417c80a9002105560aa83c4836b04cc0da43758a0207842824373859a06f216ec2dd0a350b5e01482d7096212b21b8c26504ea1a0a189c1e308650c0e02780510771068e0d181a085af0b5c0aa84ac85ff0ee41e142f583ca079c27c42db86a60af41e142d780520b5a16cc1e3087d0b5e0ee83a307ce0cc41ec83630b550a1605b818f019d08861a187b30022022c17a41e98b2207a42c041ff8ad2157c187855a83d30c3c2bb41d1834a088203cc02d012501de03b807907c5073605b80ce837b0d0415f41b5834e078c21e40c983ba032402a817f02c1068618181a083470c14184852e83430c2c2b74113822a210a085c347058e0bfa04fc1ed04260eec196401b83620a7a00bc0170036000c199809f0602044c19b8583059a02ac08584a705e6068404685fe813f006c00b8003066e160c0d183e100060ccc00b801b013e1634267807f015607440f441a3802e006c0018113021618c2089c01b002e000c19c857a8007068c180801b002e027c2c6800307c2118c03f83050af604461a182f48007006c00b81b50216160c29d809f0b1a06f41c28405098212341bd83430172188423181a7058204440898002836b0b5c0d141ad860a15ea0d1c01b002e027c302401b85b6068c0d083e1035a0d0c0da801b06020bd4152807f011a08b41b98011062608dc298401b836a0d6400d83750a6e0b1c255401b85b207fc0da81ad06b20b6c1f081bd039a006c29b41cd868607320ffc1b5035a0d0c16d83e10156126c179834b0c5e0dc20dac09f05b60f840d683430a7a0d64312863b05b60f84142809f06b206d40ff8586836b027c29e81ad03ae02ac0c281b486eb045422c42d985b20b6a1b9c115099907460eb80ab03a106d616d83e1022a068404f801703690dc61a185ec836b0d0c0d38465073612e411682a1011a06d4091871685b70b6c278401b8172006a16dc2db06b206b41a18324866b0d9c2ee42db813e06b4085858706b207fe16381fe835b06b416bc35f05ad06b60d682d70a2211ec19a8370835b06b414282c105b60b5a1b8c5790a6e0454139435f86221442192c1150b660b040e6c115034e1194202839b09760dcc24e83f4821702ac0eb81cd07d20b342f38285083e042a16bc09f002e163416b8339013e14f408a837505ad0b661f0828485af027c2bf41ad85ae06b400b857b067211fa16bc1ad013e005c2c642c58726147a0d6c1ad03ae061405582d7058a0b6216dc35909550b6604f86550cb2187216bc1d7035a06140558535073a) (ReplayFast.packedGroup 6 0x11620e0c3090622005c1fa84b508da0e5c279833503ce04cc192852b03810c461cb84d9067a11ea0f3c509072e0cd427981e7026612dc1fa41a380ea068a142c285088e0caa120c00504820e4405283e705620f741ec83d306210e8604581e8873f0ce42884395850a09fa1c9c28507790de61bc850887230ab41988241092904061ef8100871f052c09e82ac870b03c4141874a820304041984379872a147a1b9c7f300ed0b160048284842708dc11041bf858a14720d6c1ad0a3a0e4c0df8514835b084c1c981ac866b0cd427d431d863a01d4179436f833a0f121b3c1db0b3d0d8e24882a686a30e5c28e40f587160e2415c80f4866b0e5c27f43258a1e0e5c294431186220a82170c3af03c3094c1c541bf858602141fa84b509020b841b7838e81bb03740df854081bb078406e416387d2058a0e7c1dd002d055e1ac8324805303640148156815703ac1a685eb0156073a194c32906690cde0cf81a508b50c8619082fa866b075c05b4327847608ba024c06700910c86357832c85ef11ac17b42eb8f521e7c191874485ab012c2a780250541027e0e9809f0b150b4e1618378856b0cfc2524165859a1ee2066c1d3056901ae03586a702ca1eaa02cc3df07ae0f6c1f0838d064e0162035c5e100d61a7203ec07d01990aa61a182a8817f0f4c1ea8315090502f61f4807705d60c4205dc0bb017e02f437e40bb8d5a02ec367423989c20d1c27441cb83aa072a008c2d505a600420f2c1d30395029e19680a705f502be1d380af019208e208dc3d707be0e2206ec1e50a8d02be158849502360ab202ec05d01b901ee03d87f9015d0c7605782f280d70994035431380160c4a022c1db00890ace1e682b281a3066406841d9874a07620ebc33f092505e60eb8178862700141c241d983b20fe20c2c1d30309089610d822505410c460158806811f023c048802d01f90c3e2dc878685670f4c1ef83d905650c16046808b066904be0c3812e83bb0e940ee40d3816e034a171c34b08a105ce1f685f70b4e05cc2e1418b83b2062a0a1c2f10fcd00fe01f81430d750b6e11d8452856b07b415a863e85b31fd401842c9857a0d4a15ac211041e029c196403f807e050c38981490e3508be2298254825704ac15a822f0a150ad6119812a837f07840f3855c81bb06fc06e41f583ea0e840e5411783b2045a159c45304ad0abe1d28606854f0e941e242a3801a00240474213862215f20d0c2b500a9062e0cc820e82ff08f415383dd0b6d051e09981a0828b0ea42cc81fc822f0e940bf40f783ae100c1f4845481bf062c02a403183b6084a00ac0f7002a00c408b83910875017e06f82a30f9500c602f803081830304268409b813602743724143828a051c0a186bc828b1ae40a2871485570e7c381429185221c1414a86b685230a5c14886b48213003c08480ff04910a9631383e507d20c6214dc02f04910a2e15d83bc850b0aec12d42838a0603a426b407b80f602ba13cc54b03c21582035c26704be1a6201ec06b00790946035803a83030f741ea8180848b0fb400d405987ae0f7c1c340138026016211fc2690b91069e2df81a6839f074c0e7423b801e00340d2422b874a10c2111c62b0a3907260e4847305c507761f481dd08a9087e00384368413061c08341ff874a150a053c2bd014d068e207841101a905fe1f48401067e1052023c34302fd007600e80468343079c0e040c1818206840d141e986860a82060c0c10345078e3b8837f0ebd07460e880bf01761b2a0e8c6c301821ce20d3c1a70d6507360048036836b1bc405e86f8834f1bec05e86f283471b2405d86c0834302fc39b4021804218f2058c31f0161048e00281a081f300bc008823b0245037607c814301b906860068246833f003c00681d08337007c04941978566088c12d40d1874a03420c8c42f0425063e04285ae83030eb41c34123805e048a0bfc7b3054905be19f85de82cb098c3d2416386861fb20aac23d0b6d04fe1d1811d847a08fa08cc3ff0b7903261d380c881fb0cfc25740f586ce0952079c3a30a85031e1d98484814f05fc262406383de0152022c045032d011e0318046814b0d8c11d82b0804f0b3416880b68007000c01381dd018e029407a8119014e046c1a1815481cf0a3402040a5814a029c0d9813d016a0d0c1f383a30f8e000a064c36502320cc2063c0a706860602053c0030746029c2e1811902360d842e381dd014a009c1f381bb007202d420a81dd0fd201e4122821b0682032409f80c7092103261e281dd03360534429838d07160f5c1d780c90849029e05281bb0006077401383a307ce029c07980e7023600e42e740f38302029e05281bb0006077401383a306820c7405380f3021e046407e813f031a058c0b281a102de047420f8313061d05963c786d5052a1e020b1c28d051600340c780c681fb03cc08c81dd07461fa403c80c7027e064c0b140f383ba039a063c0f30399029e1d183c5000603f408d8119018e07741d182b106c6029a07ec081018f000c18e80a50376009c1d180c7023600e412283c5043603f432887610d121e5c3c4826906fe1432063c7e900f206ec0ee8165033600ec063885d019d031e06380a883070a2c02040e78746039a0c0c0030746123a073c0e706ca03fa053c6430022029c21241798022029c323416f83d211620b1c3b90779)))) (q (q (ReplayFast.packedGroup 6 0x104402f40c98802000407340a1855e0e9c07680c90b8e02840b9821b031103b6055801b073e0f4c11a80fe81930abc0d880c9025a0e9c03e852107fa144c14f83d707a603fc1588121022e03b413981cb029a0f1208bc1f3037e07540fa811681db03b428f412184ee0482094c29d0746171c0b98277043606242e140b783b6005c05b411789220efa06ac6290a51007600e80d481f712b407d83a30b6e0df4113818e805f00bc1238315053503b60f1877881bf06dc08b40dd81061352008c5a30021028e12e8137103605fa02bc31f069d013616c803781d60152004c4f70a4d0006004840307fe00dc000805700820134410807301be210202bc4010012003400787df09520582000c009006e02d420184fb001200dc00781830252053c20083d907a20ffc201884d1076028c026805701da05743ef800101ba0e341bf8199026614ca094c40710ae21ac09441838012038401bc3ff080600dc028881f030506261b083ed05322074029818904aa17da0e6c3a3077a165415b841b0b6d070e20783c481ab036406a80750335044602780510ffa0fac17f40b78686129c08882a905a202da0dac30503d1069e342868b064619ba0c7c39304fd026e193825481330f2c04d818f013219820c7c09b0cb5062e1838510826f096412b8051039902ee0da81a704be02ec39e80bb09921bd208bc11704210486159881b0561045e2e5820e822b0a8c11240478426011a089c8310421034600781208007047c0014087802a021c001807c815f0cfc05740bf87fe058a055c0bf101d01ee419807a80ef0af40554045838601da001c117002a000c08a83a5008a031c23e400381a2044c00184e510a9045e00a8523026e04541d281990316077408b861b0082077c42887c083170fcc25a818f0a2104de08a80d187e203440ec81b7042a062c3ed8065026d045600a80030a3a044e08984f0815b08ec1144089822a13d2030c33f015a02ba001c1d100fa01840ed83f1000501860f0808900c107860e8834100fa10040a240038686020400141d1802a188c42a417b80d609fc2844119876e0782071c17b0061035e1f7856502320e1a05bc0b701ad025618e80e3012a0be20dac1d1036a1ab20e7c5ad0ccd07260d382690b75071e24c81250659025e04b866a8383130c1de41bf80a607da0dcc7df04f9060e2008182835b0c8c35040978e22025c376419385220aac380417f82fe064c135826d0d51064e35182710f5d05fe3d387a104ea1a520bcc04f01dd05d633c867d073219da035c23f00d5058610c817704be085a084c10902c209d4135868082c31a34136878482af079c0ab4147861e051c2e0868682af1a343ca82670f15055622284c30675051e2da825f0d0104263ca868704e21dfa074c2d1065102be16680af043a0bca057c2cd073605ba034c03b0b2e15440344087821e210a03ec01507e206e43944077838e0722016c02d0491018600a885480bf103c20383e300ee01f200ac061038200540848061002a021c1d281c100be01c40a380a5047a020412d837c80bf018404382af002a0e940e0825d028e02bc052823d01920204002812d01e205540c6819301f611c41408157060207cc1fa805f0976136c20580e90ad5055e0a6800502c1055611e80a507860c0c0198394810308f4040414780c206fa09fc403039d046e1f083d7020e046a00ac13f010e0e940a081c107e20abc0d9806102aa02bc0648005001a04b4189828d02ae014c03881f702f2051c00a847104e61dd43b982930da5005602981f706da02041af822d07ea12d4240801505ea0b7413c401584ba1ddc3ba875f0e9a09ec00a867e82af0d8c0434155835a0186043814700c20ebc2484147854e021a030c61f010d017e1f881b305ea0b2c25e87490ebe1dd4030817500bd04fe09f83f103720d7c18c8384827f0abc0434059879e0162084c147037d021e0e08109010e04fc0a3c3a30686055411e824107ba0e8424a413f86be0e7c23d4087810e06fa084c109010e070409f8301037e055411e817f06ca108c040413f8c4611ea084c35f0c1211ea043c1c1010e042400b8201062104261868087002e0704084813f0686055c29183f5096a11b40a3415789d6055c2a9410982120d240438017075a070410081f082130424050810f06be11620a2c3a307ce1fb2084c35f0a46021c00b810904e60b2c1fa84b5097611b4205814509f2051e0a384f08213021c00b81f90612022419981c107e2047c18d83af04a60b841e18857000e042418c827c8637076c1f887f500aa0c941a983b10c060afc1ea83dd06360e22192c1db07e21fd402a83b107160c6e0c381b7041d0c461d6834903e307c40be83c284030ffc1f78543075a0d2420683c30fea094c1708181041107e6027805101d607e416c40e981d20802184c35f08f509ce17a83748233094c1a640878382021c09f80a1021e18242134087810e046419e84d282331394199811502ae09cc26f408788f60c0408c84d309e60dec26083590fee06a4043837700fe13b425382c709dd04661bd86390fee132c26c40038232000a0e0c379038214220b0c1d5074a194c0b0819303ed07060e0835107e20c240d981ff00060a0c18d80f1061a1d2a184c2af038108fe11f85c50d1e09ac34d41e786e21a1c134878683830c240e080a1021e) (q (ReplayFast.packedGroup 6 0x1ee016805b07d60b8c17d82f700ba070a026c02d07d61ff401683eb05c6013440283c300bb1fd40b4404d801e00b41f58317059a016c0eb8421076a0b8c024833f05e601ec026826e80b70fac1ff80a101cd011e157826e803700b41f581c7055e006a007c00f07de0eb402385a50035011e02e83490ace0eb4023819d00b6018c06b86170231011e1a485670a8605f402387dd0bb5011e0ff80f30692159c043817d008e0d2c09a811f001221b40d987510da202a414b862c80bb06342b3850901e6031402d834b0922017404380090692077c11884b9093e102c0fe80b8818b03cc2848543074a017400480c5010e0d640764087810e1632004c08700110316043863a817b021c27340b9810e15a205bc2cd0a3102be15a8518815b06d403e40ab857e1462049c16f0a31020e1c083b3100501761f583ff00ba0d242b383ad030e020c04c81810572024a04fc09f033502963c1877d06461cfa033c0ab00ce09ac12f86e10eb605243b5406780ce029413286dd02921d5a055c0ab015a09843b2875502921b6a056c76d0eba052437140ab8dbe1da40a48758814f0aec04d40a58ea6052436c40a38ce20c8c34840678ece09943b1406580ca019a050c0650159027e0328372813b019416d409b80ca026a04cc0650235017e032805e812b019404f407b80ca01ea049c065045d0236032845c810b01940cf408380ca0822040c065020d01fe032810280fb01941f1407782121422036c1470a11019603282a507ca0fa42ec406587ca06da001c065000601f2032c07f00ca0fac2c6406587d6145c032839f07d60fbc2c7835704660b4a032c3eb0bb100c603280310c7d019602281ed00ca01dc018832c80cb07b40e980de808b01b41f283eb0c7e03340f6880500ee03bc032820d00920abc08f8185008a0202036c049010601b404284450a1217c403583eb00160f941ff821f0486048c1738336810b002c18a800c8107156410385128103056c01f406d8692081c27e4003855e0084157800280cf0ffc056828e80930284010806700da0e8c04080490156002c156822d06020e7c288808505c901b60248081025203ec11680ab021e0e7c005830106ba1442024c509010212b40368205009101b61d1838f025207040ab4049811a020400581cd03ae02841d184ad071e024c0b1804902520704080819500420f9c036844d05de0bb409c81e5012e02cc0e4823901061cca049c0b510760322046c08101170c5c0054089811e1422040c245095a02842fa8021020901e61cf85110586021416f4071855e00f6137803c80cf0b242fa403d80fa1482010c01501e601e403e803d004208b41cf851105860d6c28f403d8602164c290402187460ac41e980f3055a2064142802102f5008e035850880430e8c01182b107a60082011c0230fc212b2010c3ff07ce0ab415883dd00410056256807f0746029400a811d047a0204142837c802b00541d1807f014a0ffc01e808d0116125407f80bd056100f604a83a3009200f406740498892019c23382ac807b02241d18071014a0a2404a8093002a03dc07480a9007a0b5a00ac3a300e20224052828904aa024c02480150aea0e8c0388613026a055a00ac0150f2a1b5c1498790812b0e8c03f8071014d024e03c80890375023e009809704ea0994332408980f209ba041c26904c21a5a03fc07900fa0fac290403f807e13c203cc3a306de031c1de406180a607bc1da832e80bb0fac2b383ad01e9016e1a587f4808f0d2c262403187d600b604385208057081c0784025810a144200cc1eb02f216a2009c1cf0e19003e1d683c280170034009830b0a120d54055800b001e135c28c851f0a3a020c0d482c706ae057a007c00d00260c2c284800b01fa129c11b800e80270064009807f0352146422f82c708d2122409881af02160d140ef85590a45006600c80830dd5006600584d68027002c151800d001f0cfc04782cd01fa018404a400b8016062c1a185cd00160c2c28483550222002c185850906aa147c03f800b06161424055800f018614741ab81a908be0ddc16082c70b3a02bc28c400f81ca058c046800b061614241aa80ab008e003c00c82c1058e0bf428c8013032e111c0de40198a3a0d5c03f837708be0e9411181aa80271c2c04e86648017076c005800d068602ac08b8144801b144419c824a8017175c006800b03ba023405b400b801a002c00980190256090c3974019853a1ff41e983eb02420064015819b004a00b200cc09902e2016c35f83670e5e0a540dc8734801b002c14e8013003200c403c80990ffa003402d40318bae004c14e80e303ba047c38c87fd07ae0f4c02e8509008e005c018810c80bb028c04485248033002c00980190bca167200cc29d012602643fe8033001b0fac090400b853a002c002800d0442036c397812b0ffa0fac14081210065004e1fe83e503f6081c1068125028202e42eb872b0e3e05ac00c871902da19a402e80130d7d01760ac80ca803305ac2eb80b900321afc0b880c50196054c334870700ba1c72092c11f04461c62018c125027600c2088c42b10be0442071c12f01c500b62fd8281005a01e40d183308243013c028819d05fd045e20480690499028e127830b01461cc208ac11504a9029e2f780a6800300041ce40ed846210b2073c64d0511037604280dc80bf) (ReplayFast.packedGroup 5 0x4fc1438041014e027404d844304ae014c02f80290012009c056404181c205dc01e8218806f01840704029805200d401b8041004201bc33940418f3a0c8c3a14037808a00f40514035806a011401e8696806b1a9401087a280530194175804700e10076023804b0f35005e01681db0a26007408982af002d00760168343002a0a7c1ea82a10a26002c18a8035003a015c016831500da0a1c061805d00c50056016834303b6005405f84310c1e002c18a806901c20184143847500e6010200ac02d011600a4203834303b6002c178822b027e005423380d907860ebc1d88036811700b40248092805300b4045800b05e20d0c0ed820d0051024e016800b062a087c091808b07ee101c173813f010a0042045c02d00160c5427e881b0686076c03480438126010c045878a8127010c341408f89fa00b2046c81b0ede011c3ba408b808a1e1a043c36b097e0e0c0a883bc81070124016401d816e006c06180eb0126007440481a080bf02dc02f406385d2030c031805e80f71f6c08a405d814a011c0d3404380ba010c02a868680bb017434640758ede01343b840718e8e1ec419187ac80df1a7c19186a480d7000c0b3406380c61e32033c0750161019635581ad0ce9018e3c983230e81018610b80550431017e00d80aa80bb012c3ca405b84be142202ac2650a11013613185088097099c284404784da1422022c2750a11010e1348508807b09ac284403184c21422010c2710a110076179851880370cfc28c4015800607e2007c00305fd00261ed80988007003c038801b07d6000c00a80170011006e00b80210036007420780310129006e00b801b00420076137800880370f1431f819d0fa5002600480bd084d00460d2836b00f9003e01683eb053e06c4008802d07d60124007800b0036203c0aa829f003a00f41018043008a0d0c034817a808b012400583eb101e003c0aa829f003a010c1028509016601140b8855102960abc05d806709a50116024800b07d6203c007815502f6010e2848143027a023a01ec02d07d60044005801b053e0074007880f02aa14241ff88050ab21f7401d8191041601ac176808c803b081c190401b805a022c01683eb0a26020c008806500160ffc03080450092003c1a681c50fea01541958203008e0f14207801b02e2166c04f801d01ba064a00dc06f0036153c02582c504fd006e207804301a61fcc2d0805e802300b41f58049001e0b8c00d807100b60134407805d068200f402287f503b6038c08f82d9003a018c1e1806f0842010c00881bc80bb01ec016808700ba0f0c210826f008a064202ec02d07d60b8c1dd805d1009021e3e9836f04dd))) (q (q (ReplayFast.packedGroup 4 0x47c029808905760024143805f012e004c0228865078601f41a38369010e03540ba400f802200b40058315000e005c40d813d05e2005400781270111003e00a8019005a002c18a8007103604f4178801501121f6c007401b87f601fc07c4011805a0124016800700160c5400b813d10360fdc01b808505ce048c10f8010802f00b4003800b062a04f427e881b0085001e016800b062a005c2a88039007609442ea8007009e014400d82a10f6e003a00dc02d00160c5400b82510385005e016800b062a005c1fb8076802f00b414f8017081e104c00b802d00160c54011801b003a000c02b401d805a007400583150082026c177801b0c7e004c2918347006a1aac02387a8803b00b4005840f062a0a2c0114017805a0054005831500460a1c08a82b900be005c01480670541005e016800b002a1f6c18a82cf016e0ba40b280170886008a00bc029050e004c00b8045007a01543474017803a1a6402d869c802b00b400583150686076c00b806907ee005401080310096013402d80470d3901363d5804d0d4d012e016800b062a005400b83f70686076c034805c80631a643d2804b00ba1e6a010c02d00160c541a181db002e01a41fb801500421cb4022805500ba1a3a010c02d00160c5400a834303b6005c03483f7004200c401e869b00bb) (ReplayFast.packedGroup 3 0x166c09f802703d100160058017002a004401085970aa200e400480050162030426b40218016005c00a802105e201da010c0110151005e048801101ba005c37b401d811a19fa00dc0750cfd0066017802c80030004139401780020a0a00ac3150059004e00081f280230004078400f80021102005c3fd0059002609e8551015d001e0d88001805a0004005830100f10006157802d001e001c0058315002e0fdc17682e7002a0024015820d0fb605e403d800100b2006c040807d07161fc416a803e801300b4001800f000e002c18a8017027a0fdc17882e70112025c0098475043617a40228083023e0024111867a8013)) (q (ReplayFast.packedGroup 2 0x20c0078011002e000409582230e9d0006001813f0026000400e801a802f020c0018005048604fc00980010e41004604180b503ba090c008400f800a002404180b50016047c06881dd00320042004c009003e1f84035803280130014007800b0e4a05c42cd80cf0012009435682970dfd004609587228013) (ReplayFast.packedGroup 0 0xe023c000800b002a0032000c009000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13586 : (runProg 6 (evenMask 217) (s13586,get4 s13586 0) p13586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h48 h64 h76 h79 h84 h90 h91 h102 h104 h107 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u27 := (R (R (R (R (R Z5095 u20 20) u48 48) u84 84) u91 91) u112 112)
  have u38 := (R (R (R (R (R Z5141 u20 20) u48 48) u84 84) u102 102) u112 112)
  have u43 := (R (R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107) u112 112)
  have u53 := (R (R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112) u117 117)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s13586 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 (R u121 Z3156 121) 126),Z6380⟩,⟨(R u26 Z450 26),(R (R Z1870 u104 104) u116 116),Z3708,(R Z6840 u28 28)⟩,⟨(R u65 Z845 65),Z2242,(R (R Z5114 u20 20) u84 84),Z7146⟩,⟨(R u71 Z1167 71),Z2632,(R (R Z5773 u48 48) u112 112),(R Z7744 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),(R u65 Z1695 65),Z3257,(R Z6516 u104 104)⟩,⟨(R Z620 u5 5),(R u7 Z1984 7),Z3805,(R Z6872 u116 116)⟩,⟨(R (R Z914 u84 84) u90 90),Z2297,(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112),(R (R (R Z7248 u11 11) u28 28) u75 75)⟩,⟨(R u121 Z1279 121),(R (R (R u53 Z2744 53) u54 54) u61 61),Z5988,(R Z7808 u104 104)⟩⟩,⟨⟨(R Z268 u5 5),Z1758,Z3382,Z6652⟩,⟨Z663,Z2083,Z3873,(R Z6922 u28 28)⟩,⟨Z1076,(R u126 Z2384 126),Z5509,(R (R Z7357 u28 28) u104 104)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6092,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z1821,Z3564,(R (R Z6749 u11 11) u75 75)⟩,⟨(R u7 Z719 7),(R Z2160 u58 58),(R (R Z5029 u48 48) u112 112),(R Z7020 u116 116)⟩,⟨Z1126,(R u121 Z2535 121),Z5616,(R Z7593 u28 28)⟩,⟨(R u27 Z1554 27),(R u121 Z2963 121),Z6240,(R u27 Z1554 27)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1640,(R u126 Z3198 126),Z6428⟩,⟨(R u26 Z460 26),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3716,(R Z6844 u28 28)⟩,⟨(R u65 Z853 65),(R u43 Z2250 43),(R (R (R (R Z5131 u20 20) u48 48) u84 84) u112 112),(R (R (R Z7192 u11 11) u28 28) u75 75)⟩,⟨(R u71 Z1174 71),(R Z2661 u116 116),(R (R Z5822 u48 48) u112 112),(R Z7750 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R u65 Z1703 65),(R Z3261 u128 128),Z6572⟩,⟨Z632,(R u7 Z1992 7),Z3833,(R Z6879 u116 116)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2334,(R (R Z5182 u20 20) u84 84),(R (R (R (R Z7255 u11 11) u28 28) u75 75) u116 116)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2825,Z6004,(R Z7815 u116 116)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z1763 u102 102),Z3388,Z6672⟩,⟨Z687,(R u57 Z2100 57),Z3877,(R Z6936 u28 28)⟩,⟨Z1088,(R Z2425 u48 48),(R (R Z5544 u48 48) u112 112),(R Z7444 u28 28)⟩,⟨Z1490,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R Z6172 u11 11) u75 75),Z1490⟩⟩,⟨⟨(R u71 Z365 71),Z1828,Z3572,(R (R Z6760 u11 11) u75 75)⟩,⟨(R u12 Z770 12),Z2166,(R (R Z5041 u48 48) u112 112),(R (R (R Z7048 u11 11) u75 75) u104 104)⟩,⟨(R u7 Z1132 7),(R u121 Z2548 121),(R (R Z5636 u48 48) u112 112),(R Z7713 u104 104)⟩,⟨Z1568,(R u126 (R u121 Z2997 121) 126),Z6264,Z1568⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1655 u128 128),(R u126 Z3208 126),Z6460⟩,⟨(R (R Z489 u76 76) u90 90),(R u38 Z1925 38),Z3754,Z6857⟩,⟨(R u26 Z869 26),(R u12 Z2258 12),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112),(R (R (R Z7200 u11 11) u75 75) u116 116)⟩,⟨(R Z1206 u56 56),Z2665,(R (R Z5852 u48 48) u112 112),(R (R Z7757 u28 28) u116 116)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u38 Z1724 38),Z3328,Z6592⟩,⟨(R (R Z647 u69 69) u79 79),(R u7 Z1997 7),Z3854,Z6893⟩,⟨Z1023,Z2346,(R (R Z5251 u48 48) u112 112),(R (R Z7274 u11 11) u75 75)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u120 Z2858 120),Z6020,(R (R Z7846 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1788 u3 3),Z3495,(R Z6704 u116 116)⟩,⟨Z700,(R u121 Z2119 121),Z3881,(R Z6949 u28 28)⟩,⟨Z1106,(R (R Z2451 u79 79) u112 112),Z5565,(R (R Z7526 u28 28) u104 104)⟩,⟨Z1498,(R u121 Z2954 121),(R (R Z6208 u11 11) u75 75),Z1498⟩⟩,⟨⟨(R u1 Z392 1),Z1834,Z3616,Z6771⟩,⟨(R (R (R Z807 u76 76) u79 79) u112 112),Z2177,(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112),Z7060⟩,⟨(R u7 Z1145 7),(R (R Z2582 u54 54) u58 58),(R (R Z5680 u48 48) u112 112),(R Z7734 u28 28)⟩,⟨(R (R Z1600 u79 79) u91 91),Z3071,(R Z6288 u116 116),(R (R Z1600 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u1 Z1672 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z6476 u104 104)⟩,⟨(R u12 Z559 12),(R (R u38 Z1945 38) u54 54),Z3776,(R Z6861 u116 116)⟩,⟨Z897,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112),(R (R Z7211 u11 11) u75 75)⟩,⟨(R u120 Z1223 120),(R u53 Z2735 53),Z5972,(R Z7798 u104 104)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z1741,Z3353,Z6632⟩,⟨Z652,(R u71 Z2021 71),Z3861,(R (R Z6903 u11 11) u75 75)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u62 (R u38 Z2365 38) 62),Z5287,Z7299⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z2877 u117 117),Z6056,(R (R (R Z1445 u76 76) u84 84) u91 91)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1816 u67 67) u107 107),Z3531,Z6716⟩,⟨Z704,Z2149,(R (R Z4915 u20 20) u84 84),Z7009⟩,⟨Z1121,(R u57 (R u53 Z2512 53) 57),(R (R Z5571 u48 48) u112 112),(R Z7547 u104 104)⟩,⟨(R u126 Z1541 126),(R u121 Z2958 121),(R (R Z6224 u11 11) u75 75),(R u126 Z1541 126)⟩⟩,⟨⟨(R u65 Z422 65),Z1853,Z3645,Z6800⟩,⟨(R u1 Z817 1),Z2187,(R (R Z5102 u20 20) u84 84),Z7074⟩,⟨(R u71 Z1158 71),Z2611,(R (R Z5761 u48 48) u112 112),(R (R Z7739 u28 28) u116 116)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z3118 u116 116) u128 128),Z6316,(R (R Z1605 u79 79) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z1633,(R u126 (R u121 Z3157 121) 126),Z6404⟩,⟨(R u26 (R u12 Z452 12) 26),Z1871,Z3710,(R Z6841 u28 28)⟩,⟨(R u65 Z847 65),(R u43 Z2244 43),(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112),(R Z7147 u104 104)⟩,⟨(R u71 Z1169 71),Z2651,(R (R Z5817 u48 48) u112 112),(R Z7745 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R u65 Z1698 65),(R Z3258 u128 128),(R Z6536 u28 28)⟩,⟨(R Z623 u5 5),(R u7 Z1986 7),Z3806,(R Z6874 u104 104)⟩,⟨(R Z915 u90 90),Z2310,(R (R (R (R Z5177 u20 20) u48 48) u84 84) u112 112),(R (R (R Z7249 u11 11) u28 28) u75 75)⟩,⟨(R u121 Z1280 121),(R u126 (R u120 Z2809 120) 126),(R Z5992 u28 28),(R Z7809 u104 104)⟩⟩,⟨⟨Z284,(R Z1759 u102 102),Z3384,(R Z6656 u104 104)⟩,⟨Z679,(R u57 (R u43 Z2086 43) 57),Z3874,Z6924⟩,⟨Z1077,(R u126 Z2393 126),Z5513,(R Z7372 u104 104)⟩,⟨Z1481,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6096 u116 116),Z1481⟩⟩,⟨⟨(R u71 Z361 71),Z1822,Z3566,(R (R (R Z6754 u11 11) u28 28) u75 75)⟩,⟨(R u7 Z720 7),(R Z2161 u58 58),Z5035,(R (R Z7029 u104 104) u116 116)⟩,⟨Z1127,(R u121 Z2541 121),(R (R Z5625 u48 48) u112 112),Z7705⟩,⟨Z1557,(R u121 Z2964 121),Z6244,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1643,(R u126 Z3199 126),(R Z6432 u104 104)⟩,⟨Z473,(R (R (R Z1921 u69 69) u102 102) u117 117),Z3718,(R Z6845 u28 28)⟩,⟨(R u65 Z856 65),(R u43 (R u12 Z2251 12) 43),(R (R Z5132 u20 20) u84 84),(R (R Z7195 u11 11) u75 75)⟩,⟨(R u71 Z1175 71),(R Z2662 u116 116),Z5831,(R (R Z7752 u28 28) u116 116)⟩⟩,⟨⟨(R u65 Z69 65),(R u65 Z1704 65),Z3317,Z6576⟩,⟨Z635,(R u7 Z1993 7),Z3835,(R Z6881 u116 116)⟩,⟨(R (R Z966 u67 67) u84 84),Z2342,Z5227,(R (R Z7261 u11 11) u75 75)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u53 Z2836 53),Z6008,(R (R Z7825 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z1764 u102 102),Z3390,(R Z6680 u104 104)⟩,⟨Z692,(R u57 Z2102 57),Z3878,Z6938⟩,⟨(R (R Z1098 u30 30) u54 54),Z2441,Z5550,(R Z7449 u28 28)⟩,⟨Z1495,(R u121 Z2950 121),(R (R Z6184 u11 11) u75 75),Z1495⟩⟩,⟨⟨(R u71 Z366 71),Z1830,Z3589,(R (R (R Z6762 u11 11) u75 75) u116 116)⟩,⟨Z798,Z2171,(R (R Z5059 u20 20) u84 84),(R (R Z7049 u11 11) u75 75)⟩,⟨(R u7 Z1137 7),(R Z2556 u117 117),(R (R Z5637 u48 48) u112 112),(R Z7716 u116 116)⟩,⟨Z1581,(R u121 Z3045 121),Z6268,Z1581⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1656 u128 128),(R u126 Z3209 126),Z6464⟩,⟨(R (R Z490 u76 76) u90 90),(R u38 Z1928 38),Z3756,(R Z6858 u104 104)⟩,⟨(R u26 Z881 26),(R u12 Z2262 12),(R (R Z5151 u20 20) u84 84),(R (R Z7203 u11 11) u75 75)⟩,⟨(R u120 Z1212 120),Z2668,Z5956,(R (R Z7760 u28 28) u104 104)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u38 Z1729 38),Z3333,(R Z6596 u116 116)⟩,⟨(R (R Z649 u69 69) u79 79),(R u71 Z2016 71),Z3858,Z6894⟩,⟨(R u53 Z1032 53),Z2348,Z5253,(R (R Z7275 u11 11) u75 75)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u120 Z2859 120),(R Z6024 u116 116),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u71 Z332 71),Z1797,Z3505,Z6708⟩,⟨Z701,(R u121 Z2126 121),(R (R Z4904 u20 20) u84 84),(R Z6992 u28 28)⟩,⟨Z1112,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R Z5566 u48 48) u112 112),Z7539⟩,⟨(R u126 Z1530 126),(R u121 Z2955 121),(R (R Z6212 u11 11) u75 75),(R u126 Z1530 126)⟩⟩,⟨⟨(R u1 Z405 1),Z1835,Z3619,(R Z6774 u104 104)⟩,⟨(R (R (R Z809 u76 76) u79 79) u112 112),Z2183,(R (R Z5067 u20 20) u84 84),Z7061⟩,⟨(R u7 Z1146 7),(R (R Z2585 u54 54) u58 58),(R (R Z5688 u48 48) u112 112),(R Z7735 u28 28)⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6292,(R (R Z1602 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u65 Z1689 65),(R (R (R Z3233 u59 59) u61 61) u64 64),Z6484⟩,⟨(R u12 Z561 12),(R (R u38 Z1949 38) u54 54),Z3778,(R Z6864 u104 104)⟩,⟨Z909,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z5171 u20 20) u84 84),(R (R Z7227 u11 11) u75 75)⟩,⟨(R u120 Z1224 120),(R u53 Z2738 53),Z5976,(R Z7801 u116 116)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z1746,Z3357,(R Z6636 u104 104)⟩,⟨Z653,(R u71 Z2022 71),Z3864,(R (R Z6905 u11 11) u75 75)⟩,⟨(R (R Z1073 u69 69) u117 117),(R u62 Z2367 62),(R (R Z5292 u48 48) u112 112),Z7300⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u120 Z2908 120),Z6068,(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1817 u67 67) u107 107),Z3546,(R (R Z6731 u11 11) u75 75)⟩,⟨(R u7 Z707 7),Z2154,(R (R Z4920 u20 20) u84 84),(R Z7011 u104 104)⟩,⟨Z1123,(R u57 (R u53 Z2518 53) 57),(R (R Z5591 u48 48) u112 112),(R Z7550 u116 116)⟩,⟨(R u126 Z1542 126),(R u121 Z2960 121),(R (R (R Z6228 u11 11) u75 75) u116 116),(R u126 Z1542 126)⟩⟩,⟨⟨(R u65 Z430 65),Z1859,Z3651,Z6803⟩,⟨(R u1 Z823 1),Z2188,(R (R Z5103 u20 20) u84 84),Z7075⟩,⟨(R u71 Z1161 71),(R Z2612 u116 116),(R (R Z5768 u48 48) u112 112),(R Z7741 u28 28)⟩,⟨Z1606,(R (R Z3119 u116 116) u128 128),(R Z6332 u104 104),Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1637,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),Z6416⟩,⟨(R u26 (R u12 Z456 12) 26),(R u53 (R u38 Z1879 38) 53),Z3713,(R Z6842 u28 28)⟩,⟨(R u65 Z849 65),(R u43 Z2245 43),(R (R Z5126 u20 20) u84 84),(R Z7158 u104 104)⟩,⟨(R u71 Z1171 71),Z2658,(R (R Z5818 u48 48) u112 112),(R (R Z7746 u28 28) u116 116)⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1700 65),(R Z3259 u128 128),(R Z6548 u28 28)⟩,⟨(R Z625 u5 5),(R u7 Z1987 7),Z3823,(R Z6875 u104 104)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2316 u61 61),(R (R Z5178 u20 20) u84 84),(R (R (R (R Z7252 u11 11) u28 28) u75 75) u104 104)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u126 (R u120 Z2813 120) 126),Z5996,(R (R Z7810 u104 104) u116 116)⟩⟩,⟨⟨Z287,(R Z1760 u102 102),Z3385,Z6664⟩,⟨Z680,(R u57 Z2089 57),Z3875,Z6925⟩,⟨Z1079,Z2401,(R (R Z5525 u48 48) u112 112),(R Z7375 u116 116)⟩,⟨Z1484,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6100,Z1484⟩⟩,⟨⟨(R u71 Z362 71),Z1824,Z3568,(R (R Z6757 u11 11) u75 75)⟩,⟨(R u7 Z725 7),(R Z2162 u58 58),(R (R Z5036 u48 48) u112 112),(R (R Z7038 u11 11) u75 75)⟩,⟨Z1128,(R u121 Z2542 121),Z5627,(R Z7707 u104 104)⟩,⟨(R u27 Z1560 27),(R u126 (R u121 Z2992 121) 126),Z6248,(R u27 Z1560 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1649,(R u126 Z3204 126),(R Z6444 u116 116)⟩,⟨Z484,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3733,(R (R Z6846 u28 28) u116 116)⟩,⟨Z859,(R u43 (R u12 Z2252 12) 43),(R (R Z5133 u20 20) u84 84),(R (R (R Z7197 u11 11) u75 75) u104 104)⟩,⟨Z1182,(R Z2663 u116 116),(R (R Z5841 u48 48) u112 112),(R (R Z7754 u28 28) u104 104)⟩⟩,⟨⟨(R u65 Z70 65),Z1712,Z3323,Z6580⟩,⟨Z644,(R u7 Z1995 7),Z3837,(R (R Z6884 u11 11) u75 75)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2344,(R (R Z5228 u48 48) u112 112),(R (R (R Z7267 u11 11) u75 75) u104 104)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u120 Z2856 120),(R Z6012 u104 104),(R (R Z7835 u104 104) u116 116)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1765,Z3443,(R (R Z6684 u104 104) u116 116)⟩,⟨Z693,(R u121 Z2115 121),Z3879,Z6939⟩,⟨Z1103,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R Z5559 u48 48) u112 112),(R Z7522 u28 28)⟩,⟨Z1496,(R u121 Z2951 121),(R (R Z6188 u11 11) u75 75),Z1496⟩⟩,⟨⟨(R u71 Z368 71),Z1831,Z3591,Z6764⟩,⟨(R (R Z805 u76 76) u79 79),Z2173,(R (R Z5063 u20 20) u84 84),(R (R (R Z7051 u11 11) u75 75) u116 116)⟩,⟨(R u7 Z1141 7),Z2560,(R (R Z5665 u48 48) u112 112),(R (R Z7725 u104 104) u116 116)⟩,⟨Z1583,(R u121 Z3046 121),Z6272,Z1583⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1658 u128 128),(R (R u126 Z3210 126) u128 128),Z6468⟩,⟨(R (R Z492 u76 76) u90 90),(R u38 Z1931 38),Z3763,Z6859⟩,⟨(R u26 Z882 26),Z2282,(R (R Z5152 u20 20) u84 84),(R (R Z7204 u11 11) u75 75)⟩,⟨(R u120 Z1217 120),Z2674,(R (R Z5964 u11 11) u75 75),(R (R (R Z7761 u28 28) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1736,Z3341,Z6600⟩,⟨(R Z650 u69 69),(R u71 Z2018 71),Z3859,Z6895⟩,⟨(R u53 Z1038 53),(R u62 Z2354 62),(R (R Z5270 u48 48) u112 112),(R (R Z7279 u11 11) u75 75)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R u120 Z2860 120),Z6028,(R (R (R Z1443 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z1813 u67 67) u107 107),Z3519,Z6713⟩,⟨Z702,(R u121 Z2128 121),(R (R Z4911 u20 20) u84 84),(R Z6997 u28 28)⟩,⟨Z1114,(R (R Z2453 u79 79) u107 107),(R (R Z5567 u48 48) u112 112),(R Z7541 u104 104)⟩,⟨(R u126 Z1535 126),(R u121 Z2956 121),(R (R (R Z6216 u11 11) u75 75) u104 104),(R u126 Z1535 126)⟩⟩,⟨⟨(R u65 Z418 65),Z1837,Z3620,(R Z6777 u116 116)⟩,⟨Z811,Z2185,(R (R Z5068 u20 20) u84 84),(R Z7063 u104 104)⟩,⟨(R u7 Z1148 7),(R Z2607 u116 116),(R (R Z5691 u48 48) u112 112),(R (R Z7736 u28 28) u104 104)⟩,⟨(R Z1603 u79 79),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6304,(R Z1603 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u65 Z1692 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6488 u116 116)⟩,⟨(R u12 Z564 12),Z1977,Z3780,(R Z6867 u116 116)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2294 u76 76) u112 112),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112),(R (R Z7234 u11 11) u75 75)⟩,⟨(R u120 Z1228 120),(R (R (R u53 Z2740 53) u54 54) u61 61),Z5980,(R Z7803 u104 104)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z1752,Z3372,Z6644⟩,⟨Z654,(R u71 Z2023 71),Z3866,(R (R Z6906 u11 11) u75 75)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u62 (R u38 Z2368 38) 62),(R (R Z5296 u48 48) u112 112),(R Z7302 u104 104)⟩,⟨Z1447,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6076,Z1447⟩⟩,⟨⟨(R u7 Z340 7),Z1818,Z3550,Z6732⟩,⟨(R u7 Z713 7),(R Z2157 u58 58),Z4971,(R Z7014 u116 116)⟩,⟨Z1124,(R u57 (R u53 Z2524 53) 57),Z5597,(R (R Z7559 u104 104) u116 116)⟩,⟨(R u126 Z1546 126),(R u121 Z2961 121),(R (R Z6232 u11 11) u75 75),(R u126 Z1546 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z1865 u104 104) u116 116),Z3677,Z6805⟩,⟨(R u65 Z840 65),(R u43 Z2191 43),(R (R Z5107 u20 20) u84 84),(R Z7077 u104 104)⟩,⟨(R u71 Z1163 71),Z2613,(R (R Z5769 u48 48) u112 112),(R Z7742 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3123 u116 116) u128 128),Z6340,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1638,(R u126 Z3197 126),Z6424⟩,⟨(R u26 Z459 26),(R u53 Z1888 53),Z3715,(R (R Z6843 u28 28) u104 104)⟩,⟨(R u65 Z851 65),(R u43 (R u12 Z2246 12) 43),(R (R Z5128 u20 20) u84 84),(R (R Z7184 u11 11) u75 75)⟩,⟨(R u71 Z1172 71),(R Z2660 u116 116),(R (R Z5821 u48 48) u112 112),(R (R Z7749 u28 28) u104 104)⟩⟩,⟨⟨(R u65 Z67 65),(R u65 Z1701 65),(R Z3260 u128 128),(R Z6554 u28 28)⟩,⟨Z631,(R u7 Z1990 7),Z3830,(R (R Z6876 u104 104) u116 116)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2320 u61 61),(R (R Z5181 u20 20) u84 84),(R (R (R Z7253 u11 11) u28 28) u75 75)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u126 Z2816 126),Z6000,(R Z7813 u116 116)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z1761 u102 102),Z3386,(R Z6668 u116 116)⟩,⟨Z682,(R u57 (R u43 Z2095 43) 57),Z3876,(R Z6927 u104 104)⟩,⟨Z1082,(R u43 Z2413 43),Z5531,(R (R Z7390 u104 104) u116 116)⟩,⟨Z1487,(R u57 Z2945 57),(R Z6152 u104 104),Z1487⟩⟩,⟨⟨(R u71 Z363 71),Z1825,Z3570,(R (R (R Z6759 u11 11) u75 75) u104 104)⟩,⟨Z758,Z2164,(R (R Z5040 u48 48) u112 112),(R (R (R Z7043 u11 11) u28 28) u75 75)⟩,⟨Z1129,(R u121 Z2547 121),Z5631,(R Z7710 u116 116)⟩,⟨(R u27 Z1566 27),(R u126 (R u121 Z2996 121) 126),Z6260,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1654 u128 128),(R u126 Z3207 126),Z6448⟩,⟨(R (R Z487 u76 76) u90 90),(R (R Z1923 u69 69) u117 117),Z3739,Z6856⟩,⟨Z864,Z2256,(R (R Z5137 u20 20) u84 84),(R (R Z7198 u11 11) u75 75)⟩,⟨(R Z1203 u20 20),(R Z2664 u116 116),(R (R Z5845 u48 48) u112 112),(R Z7755 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u38 Z1723 38),Z3326,(R Z6584 u104 104)⟩,⟨(R (R Z646 u69 69) u79 79),(R u7 Z1996 7),Z3840,(R Z6891 u28 28)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2345,Z5248,(R (R Z7268 u11 11) u75 75)⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R u120 Z2857 120),Z6016,(R (R Z7844 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R u43 Z1773 43),Z3446,(R Z6688 u104 104)⟩,⟨Z699,(R u121 Z2117 121),Z3880,(R Z6941 u104 104)⟩,⟨Z1105,(R (R (R Z2450 u79 79) u107 107) u112 112),Z5561,(R Z7523 u28 28)⟩,⟨Z1497,(R u121 Z2953 121),(R (R Z6200 u11 11) u75 75),Z1497⟩⟩,⟨⟨(R Z386 u104 104),Z1832,Z3615,(R Z6769 u28 28)⟩,⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z2175,(R (R Z5065 u20 20) u84 84),(R Z7058 u28 28)⟩,⟨(R u7 Z1143 7),Z2576,Z5670,(R Z7733 u28 28)⟩,⟨Z1588,(R u121 Z3055 121),(R Z6276 u104 104),Z1588⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1659,Z3231,Z6472⟩,⟨(R u12 Z557 12),(R u38 Z1937 38),Z3775,Z6860⟩,⟨(R Z887 u20 20),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5155 u20 20) u84 84),(R (R (R Z7205 u11 11) u28 28) u75 75)⟩,⟨Z1222,Z2680,Z5968,(R (R Z7764 u28 28) u116 116)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1740,Z3351,Z6604⟩,⟨(R (R Z651 u69 69) u79 79),(R u71 Z2019 71),Z3860,(R Z6896 u104 104)⟩,⟨(R Z1044 u5 5),(R u62 (R u38 Z2356 38) 62),(R (R Z5285 u48 48) u112 112),(R Z7297 u28 28)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2868,Z6040,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1815 u67 67) u107 107),Z3521,Z6715⟩,⟨Z703,Z2147,(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112),(R (R Z6999 u28 28) u116 116)⟩,⟨Z1118,(R u57 Z2509 57),(R (R Z5570 u48 48) u112 112),(R Z7544 u116 116)⟩,⟨(R u126 Z1536 126),(R u121 Z2957 121),(R (R Z6220 u11 11) u75 75),(R u126 Z1536 126)⟩⟩,⟨⟨(R u65 Z421 65),Z1846,Z3632,Z6794⟩,⟨(R u1 Z814 1),Z2186,(R (R Z5071 u20 20) u84 84),(R Z7072 u28 28)⟩,⟨(R u7 Z1149 7),(R Z2608 u116 116),(R (R Z5692 u48 48) u112 112),(R Z7737 u28 28)⟩,⟨(R (R Z1604 u79 79) u91 91),Z3107,(R Z6312 u28 28),(R (R Z1604 u79 79) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u65 Z1694 65),Z3256,Z6492⟩,⟨Z599,(R u7 Z1981 7),Z3783,(R Z6869 u104 104)⟩,⟨(R (R Z912 u84 84) u90 90),Z2295,(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112),(R (R Z7244 u11 11) u75 75)⟩,⟨(R Z1229 u84 84),(R (R (R u53 Z2741 53) u54 54) u61 61),Z5984,(R Z7806 u116 116)⟩⟩,⟨⟨Z247,Z1754,Z3373,(R Z6648 u116 116)⟩,⟨Z657,(R (R Z2055 u48 48) u56 56),Z3868,(R (R Z6913 u11 11) u75 75)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u126 Z2380 126),(R (R Z5297 u48 48) u112 112),(R Z7354 u28 28)⟩,⟨Z1461,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6084 u104 104),Z1461⟩⟩,⟨⟨(R u7 Z341 7),Z1819,Z3563,Z6733⟩,⟨(R u7 Z714 7),(R Z2159 u58 58),(R (R Z5014 u48 48) u112 112),(R Z7017 u104 104)⟩,⟨Z1125,(R u57 (R u53 Z2525 53) 57),(R (R Z5610 u48 48) u112 112),(R Z7588 u28 28)⟩,⟨Z1553,(R u121 Z2962 121),Z6236,Z1553⟩⟩,⟨⟨Z440,(R (R Z1867 u104 104) u116 116),Z3689,(R Z6839 u28 28)⟩,⟨(R u65 Z843 65),(R (R u43 (R Z2212 u11 11) 43) u59 59),(R (R Z5109 u20 20) u84 84),(R Z7129 u28 28)⟩,⟨(R u71 Z1165 71),Z2623,(R (R Z5772 u48 48) u112 112),(R (R Z7743 u28 28) u104 104)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 (R u121 Z3151 121) 126),Z6348,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13586 ok13586)
