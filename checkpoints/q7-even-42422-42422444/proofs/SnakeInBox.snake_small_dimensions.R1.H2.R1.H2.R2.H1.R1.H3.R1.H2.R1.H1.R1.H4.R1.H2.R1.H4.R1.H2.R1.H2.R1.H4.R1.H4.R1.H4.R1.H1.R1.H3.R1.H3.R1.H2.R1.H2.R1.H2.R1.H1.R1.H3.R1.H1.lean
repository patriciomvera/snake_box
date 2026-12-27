import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s32282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131957099675659) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 918834384642572342) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211661586583) (lf 134701180551200) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 747680004334469142) (lf 3211543) (lf 3211543))) (node (node (lf 106507) (lf 1117019161894895644) (lf 106507) (lf 106507)) (node (lf 12282388647) (lf 1117018064396517434) (lf 12282388647) (lf 12282388647)) (node (lf 123710025162959) (lf 6051162634893771505672) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 909817289648832548) (lf 3260743) (lf 3260743))) (node (node (lf 10182836931262867980292) (lf 136354072313896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 127007486173379) (lf 1008926177526235220) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712081637) (lf 1071931485487300616) (lf 16712081637) (lf 16712081637)) (lf 3449251)) (node (node (lf 121506572230797) (lf 8486529189186280128556) (lf 121506572230797) (lf 121506572230797)) (node (lf 6375989319) (lf 1130485978969063432) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 76969572384780) (lf 2040053) (lf 2040053)) (lf 136351656796214))) (node (node (node (lf 1335429) (lf 8486276978811053899804) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 8043744286519220420662) (lf 1417261) (lf 1417261)) (node (lf 136903762043093) (lf 1130512369127571492) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293473) (lf 891797393312579610) (lf 3293473) (lf 3293473))) (node (node (lf 95118293049477) (lf 98960878764072) (lf 95118293049477) (lf 95118293049477)) (node (lf 137451504287898) (lf 1035945568885194824) (lf 137451504287898) (lf 137451504287898)) (node (lf 1859683) (lf 675614713715015688) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 891803990382542886) (lf 3342673) (lf 3342673))) (node (node (lf 1252030384766599174) (lf 810742495758942252) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 48933166948361) (lf 1008926177660452950) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126030764498763978) (lf 666609712812425228) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1053928084040663068)) (node (node (lf 158331889221648) (lf 963869282075738164) (lf 158331889221648) (lf 158331889221648)) (node (lf 5839167571) (lf 1103463281961631756) (lf 5839167571) (lf 5839167571)) (node (lf 1117028512710705334) (lf 8191264172823892541452) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 16644104264))) (node (node (node (lf 4630585349) (lf 1116994972638724124) (lf 4630585349) (lf 4630585349)) (node (lf 1974417) (lf 918836583665827898) (lf 1974417) (lf 1974417)) (node (lf 12765570287405265141786) (lf 16844783658) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375405) (lf 8781650062872800903194) (lf 3375405) (lf 3375405))) (node (node (lf 1695883) (lf 131953878057000) (lf 1695883) (lf 1695883)) (node (lf 14161633475) (lf 1053968763756265544) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 74770549047304) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440987) (lf 107756703383594) (lf 3440987) (lf 3440987))) (node (node (lf 10067542152) (lf 8412553061706957799468) (lf 10067542152) (lf 10067542152)) (node (lf 129207314768067) (lf 131956429504602) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 7231799293808627335180) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 16644104232)) (node (node (lf 55528894341157) (lf 8412670159695316156468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531272257522516036) (lf 1130488178797658132) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 81367618813972) (lf 3187075) (lf 3187075)) (lf 123159664713814))) (node (node (node (lf 7231862348606289805445) (lf 1008923974744850460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 8043744288718243676218) (lf 1482805) (lf 1482805)) (node (lf 14832853197) (lf 1103490773510832196) (lf 14832853197) (lf 14832853197)) (node (lf 3227961) (lf 122052099375136) (lf 3227961) (lf 3227961))) (node (node (lf 1543675923) (lf 963886874261880872) (lf 1543675923) (lf 1543675923)) (node (lf 125907840311429) (lf 1080983771027292236) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007367) (lf 7305658325498614562824) (lf 15504007367) (lf 15504007367)) (node (lf 3457383) (lf 972888576092618808) (lf 3457383) (lf 3457383))) (node (node (lf 120409073885339) (lf 8486457131592242069548) (lf 120409073885339) (lf 120409073885339)) (node (lf 121509793800333) (lf 131956832206950) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 891789696731185164) (lf 2023669) (lf 2023669)) (lf 131952938418187)) (node (node (lf 8412526040113556504708) (lf 1035951071677956148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232775721031) (lf 1130512368188047382) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 909808493555695636) (lf 3326217) (lf 3326217)) (lf 16107962503)))) (node (node (node (node (lf 548869) (lf 16644964363) (lf 548869) (lf 548869)) (node (lf 1333088032240467976) (lf 1035927976699035702) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 9076798002144061571270) (lf 138001997414432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 8781397859094644441110) (lf 3326231) (lf 3326231))) (node (node (lf 1155211) (lf 819749693805658152) (lf 1155211) (lf 1155211)) (node (lf 16577388695) (lf 981896874993221704) (lf 16577388695) (lf 16577388695)) (node (lf 1008928926708973774) (lf 7231754255613330292744) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162443) (lf 7305793448880598712356) (lf 3162443) (lf 3162443))) (node (node (lf 12147925139) (lf 16107962408) (lf 12147925139) (lf 12147925139)) (node (lf 1035941177349128326) (lf 1035951073825439828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644964582) (lf 8191237149027105013768) (lf 16644964582) (lf 16644964582)) (lf 3359103)) (node (node (lf 120956816408716) (lf 1117019162968637484) (lf 120956816408716) (lf 120956816408716)) (node (lf 14966972619) (lf 1130493675550572552) (lf 14966972619) (lf 14966972619)) (node (lf 974951) (lf 882782497342423052) (lf 974951) (lf 974951)) (lf 136351925198906))) (node (node (node (lf 1597575) (lf 1008905283046899740) (lf 1597575) (lf 1597575)) (node (lf 1351104630041640972) (lf 8412697182392592056374) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16711885015) (lf 1103512761596231716) (lf 16711885015) (lf 16711885015)) (node (lf 3260709) (lf 738675005042491418) (lf 3260709) (lf 3260709))) (node (node (lf 6346382602072256233604) (lf 1026919677798285352) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12483739806) (lf 123159932780616) (lf 12483739806) (lf 12483739806)) (node (lf 15504023779) (lf 7453160220494521352200) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 1071947978161717286) (lf 3473749) (lf 3473749))) (node (node (lf 10256777044238822162438) (lf 8043591158634331406380) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 58829979623499) (lf 1026943874704900182) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 666609714423037964) (lf 15906726061) (lf 15906726061)) (lf 136349911965724)) (node (node (lf 6644080675) (lf 1053941275965325364) (lf 6644080675) (lf 6644080675)) (node (lf 14430150867) (lf 137998104789004) (lf 14430150867) (lf 14430150867)) (node (lf 2056411) (lf 7453160227091591118868) (lf 2056411) (lf 2056411)) (lf 1053954470104891403))) (node (node (node (lf 2483200005) (lf 1026906483658915868) (lf 2483200005) (lf 2483200005)) (node (lf 3959857203) (lf 1026922976333332538) (lf 3959857203) (lf 3959857203)) (node (lf 121510733439131) (lf 138001997414442) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522861) (lf 909817289648668704) (lf 3522861) (lf 3522861))) (node (node (lf 927828394321723526) (lf 117653516124200) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 55531042021443) (lf 136355146186824) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789605) (lf 1071931485487104008) (lf 15369789605) (lf 15369789605)) (node (lf 3318163) (lf 1071964470836232234) (lf 3318163) (lf 3318163))) (node (node (lf 14496743560) (lf 963864884029227052) (lf 14496743560) (lf 14496743560)) (node (lf 8634058123378647646346) (lf 1080989269525037146) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957436268774) (lf 6125012663782550487052) (lf 131957436268774) (lf 131957436268774)) (lf 810742499986800684)) (node (node (lf 88255274414894044227608580) (lf 8043744285419708792884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1531272257522401300) (lf 137998641741844) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 972858889278324756) (lf 3252619) (lf 3252619)) (lf 123159933149274))) (node (node (node (lf 581639) (lf 8486484144393913319452) (lf 581639) (lf 581639)) (node (lf 11363446580124630417428) (lf 1117010367815008314) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101304989) (lf 1130525565549002822) (lf 15101304989) (lf 15101304989)) (node (lf 3473723) (lf 747687700915863588) (lf 3473723) (lf 3473723))) (node (node (lf 10134659219) (lf 1035944469373550632) (lf 10134659219) (lf 10134659219)) (node (lf 1026932878448541828) (lf 1053965471798083660) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 8781397851398063046664) (lf 16040911015) (lf 16040911015)) (node (lf 3506539) (lf 1071975465952673848) (lf 3506539) (lf 3506539))) (node (node (lf 8043492070650799079562) (lf 1008923975818592300) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1062962225558880396) (lf 16644964576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 738667307521572876) (lf 2007219) (lf 2007219)) (lf 123157383012404)) (node (node (lf 56628540153895) (lf 8486529193584326639668) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834326425623) (lf 1130534358420930582) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7305793440084505690132) (lf 3260685) (lf 3260685)) (lf 16644833419)))) (node (node (node (node (lf 548875) (lf 123155771621404) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 7822338321638029361206) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061472918) (lf 138004682096672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375389) (lf 909809593067438102) (lf 3375389) (lf 3375389))) (node (node (lf 42333143965709) (lf 963864884028997672) (lf 42333143965709) (lf 42333143965709)) (node (lf 171527639580724) (lf 136353132675144) (lf 171527639580724) (lf 171527639580724)) (node (lf 1008928926440472734) (lf 5682263782215928414216) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440973) (lf 7453376408669798318116) (lf 3440973) (lf 3440973))) (node (node (lf 14295474325) (lf 136354743484456) (lf 14295474325) (lf 14295474325)) (node (lf 4899528773) (lf 8486529211176512684116) (lf 4899528773) (lf 4899528773)) (node (lf 1630363545429098570) (lf 8191246156226359771144) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85771235426332)) (node (node (lf 1302683) (lf 8412535051706494795828) (lf 1302683) (lf 1302683)) (node (lf 16040845519) (lf 134699301666824) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1071933684510556172) (lf 7986798647) (lf 7986798647)) (lf 119856096297032))) (node (node (node (lf 1335443) (lf 1116991674103791644) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 1035951071812173878) (lf 15906218125) (lf 15906218125)) (node (lf 16711950553) (lf 137999849816102) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 7453232287984164061210) (lf 3309863) (lf 3309863))) (node (node (lf 7527046286980775231620) (lf 100060390408232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 5033746499) (lf 126458870415432) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 6051225685288554807304) (lf 15772475619) (lf 15772475619)) (node (lf 3408215) (lf 8191237165519779430438) (lf 3408215) (lf 3408215))) (node (node (lf 14429905047) (lf 8633886968994110799916) (lf 14429905047) (lf 14429905047)) (node (lf 99740291233317385788735498) (lf 136354475982934) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 7969660049559096819724) (lf 15906676941) (lf 15906676941)) (lf 94567328481320)) (node (node (lf 15235063971) (lf 8043699249423435006004) (lf 15235063971) (lf 15235063971)) (node (lf 14698602707) (lf 137998104985612) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 7231817312605183361044) (lf 2007277) (lf 2007277)) (lf 136353133191244))) (node (node (node (lf 11074084997) (lf 8043699236229295472668) (lf 11074084997) (lf 11074084997)) (node (lf 12550840499) (lf 7822338323837052616762) (lf 12550840499) (lf 12550840499)) (node (lf 120410684874907) (lf 138003608223786) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 891803990382395424) (lf 3473717) (lf 3473717))) (node (node (lf 139277) (lf 128649974579240) (lf 139277) (lf 139277)) (node (lf 55531042086981) (lf 8634031101774372962380) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 7231862342004387381256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 909834881834975288) (lf 3391845) (lf 3391845))) (node (node (lf 50029725442067) (lf 131952938647596) (lf 50029725442067) (lf 50029725442067)) (node (lf 5167996941) (lf 1080992568059969626) (lf 5167996941) (lf 5167996941)) (node (lf 16175194349) (lf 7305604284502109274124) (lf 16175194349) (lf 16175194349)) (lf 94567328710700)) (node (node (lf 99517413499013) (lf 1117010367412355124) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311307415701) (lf 1130534358286712852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 738671706507608084) (lf 3449251) (lf 3449251)) (lf 136354072313867))) (node (node (node (lf 1630343) (lf 1035951070067343388) (lf 1630343) (lf 1630343)) (node (lf 134152566751396) (lf 1080983769819332666) (lf 134152566751396) (lf 134152566751396)) (node (lf 8265136760400524181660) (lf 1130525565817438282) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3547567) (lf 7453232293481722200100) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 123159664312360) (lf 10403111059) (lf 10403111059)) (node (lf 1630279) (lf 8634103159368411021388) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 909801896485928968) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 8191246189211708604484) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 8412697176895033917484) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 1117021365750022244) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 7453223273088327909388) (lf 2023603) (lf 2023603)) (lf 131953475354635)) (node (node (lf 88859811120685952419553286) (lf 1117019163505508404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 103367511432038939215151126) (lf 1130494776270176282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 82467130441750) (lf 3211535) (lf 3211535)) (lf 131956697292900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349911154716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 7896161326730020814902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1549287205854937160) (lf 137999715598372) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3178785) (lf 738675003700281370) (lf 3178785) (lf 3178785))) (node (node (lf 81000834017446539126980612) (lf 1053936877918584872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 172627285393434) (lf 1053958868151468104) (lf 172627285393434) (lf 172627285393434)) (node (lf 123709958095064) (lf 7453151213295266594824) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178833) (lf 8781559996377811468324) (lf 3178833) (lf 3178833))) (node (node (lf 117108525670533) (lf 136355146186792) (lf 117108525670533) (lf 117108525670533)) (node (lf 4899528713) (lf 8634112170965712289876) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234498250) (lf 8781623031379431981064) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 918820090991050759)) (node (node (lf 1826975) (lf 8633913994989921583156) (lf 1826975) (lf 1826975)) (node (lf 1513252360850833424) (lf 1130514566271811592) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16712130743) (lf 8191237151226128269324) (lf 16712130743) (lf 16712130743)) (lf 126450682888203))) (node (node (node (lf 1089541) (lf 1116992773615435804) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 1117018064128081974) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 1130522264866586662) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 891797393312776218) (lf 3162411) (lf 3162411))) (node (node (lf 1187975) (lf 1026920777309929512) (lf 1187975) (lf 1187975)) (node (lf 15235326147) (lf 1035953265466703944) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 7453178234893030866952) (lf 15772442787) (lf 15772442787)) (node (lf 3211609) (lf 8781541983078813581350) (lf 3211609) (lf 3211609))) (node (node (lf 10134659209) (lf 8412535047308448284716) (lf 10134659209) (lf 10134659209)) (node (lf 120410282221763) (lf 136355549724758) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 675616912067182604) (lf 1957999) (lf 1957999)) (lf 126450682626059)) (node (node (lf 1351717) (lf 8633995059783214399540) (lf 1351717) (lf 1351717)) (node (lf 14698569875) (lf 1103492968776024076) (lf 14698569875) (lf 14698569875)) (node (lf 974943) (lf 8191048004439824875540) (lf 974943) (lf 974943)) (lf 131955623551060))) (node (node (node (lf 13221601413) (lf 8633995046589074866204) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 8043735281518988918842) (lf 12282388643) (lf 12282388643)) (node (lf 9224362949183415074970) (lf 138002265882680) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408183) (lf 111055640805408) (lf 3408183) (lf 3408183))) (node (node (lf 9731940489) (lf 981896874993221672) (lf 9731940489) (lf 9731940489)) (node (lf 125907840311491) (lf 1117010369022967884) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 8781388844198808289288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539301) (lf 909835981346619448) (lf 3539301) (lf 3539301))) (node (node (lf 10404368996933625331722) (lf 8486421102795223040044) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 121509793849541) (lf 1053967672163516516) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 747674506507845644) (lf 811091) (lf 811091)) (lf 1026915282100977708)) (node (node (lf 810742502000967812) (lf 8634058110177997701172) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9002984002601856041108) (lf 1130493676490096662) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 7231871355800711905300) (lf 3211529) (lf 3211529)) (lf 125359359090788))) (node (node (node (lf 9740205138888510980100) (lf 8486529180390187106332) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 1053965470590124090) (lf 1499191) (lf 1499191)) (node (lf 1576312102422495310) (lf 5460866824533992112136) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3342661) (lf 90163711918116) (lf 3342661) (lf 3342661))) (node (node (lf 14161240211) (lf 1026940568519524392) (lf 14161240211) (lf 14161240211)) (node (lf 98531217785703672605851654) (lf 136355549642828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 891787497708126216) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473779) (lf 8781560015069509140550) (lf 3473779) (lf 3473779))) (node (node (lf 18143888187405) (lf 1035951071141085228) (lf 18143888187405) (lf 18143888187405)) (node (lf 909391) (lf 136355549855846) (lf 909391) (lf 909391)) (node (lf 1859795) (lf 747674507715854348) (lf 1859795) (lf 1859795)) (lf 136351522578484)) (node (node (lf 126455045701766) (lf 837769591081353270) (lf 126455045701766) (lf 126455045701766)) (node (lf 122610110881943) (lf 1130512368456482842) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326223) (lf 738672806019235862) (lf 3326223) (lf 3326223)) (lf 1053968763756265483))))) (node (node (node (node (node (lf 90117) (lf 136355146186763) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 963870381587365942) (lf 31338833174537) (lf 31338833174537)) (node (lf 135804653068487) (lf 137999849668640) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227927) (lf 747680005273993238) (lf 3227927) (lf 3227927))) (node (node (lf 221195) (lf 1117021360918183964) (lf 221195) (lf 221195)) (node (lf 12282388631) (lf 1117019163908161594) (lf 12282388631) (lf 12282388631)) (node (lf 123710025162911) (lf 6124949611188743929864) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293511) (lf 972867685371543588) (lf 3293511) (lf 3293511))) (node (node (lf 10182981046450943836164) (lf 125359358771240) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 127008023044291) (lf 8412697198885266473044) (lf 127008023044291) (lf 127008023044291)) (node (lf 136355549855972) (lf 7305793433487435923464) (lf 136355549855972) (lf 136355549855972)) (lf 3187075)) (node (node (lf 121506572181645) (lf 8634103141776224976940) (lf 121506572181645) (lf 121506572181645)) (node (lf 7449731143) (lf 1130488177992351752) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 882782497342308364) (lf 2007269) (lf 2007269)) (lf 102263910105146))) (node (node (node (lf 1597573) (lf 8633850931400998748188) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 1008923976489680950) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564384981) (lf 1130514568150859812) (lf 14564384981) (lf 14564384981)) (node (lf 3326241) (lf 909811792090497050) (lf 3326241) (lf 3326241))) (node (node (lf 112710479093893) (lf 963869282075574312) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532087) (lf 1053959967663112264) (lf 1532087) (lf 1532087)) (node (lf 6913040483) (lf 675614714654539784) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 909818389160460326) (lf 3375445) (lf 3375445))) (node (node (lf 1252047976952643590) (lf 7527082324569524437036) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 5973286921) (lf 8412697199984778100822) (lf 5973286921) (lf 5973286921)) (node (lf 16175177963) (lf 6051198665889813790732) (lf 16175177963) (lf 16175177963)) (lf 131951865454620)) (node (node (lf 19327623184) (lf 123157382496308) (lf 19327623184) (lf 19327623184)) (node (lf 6107603027) (lf 1130484879725854732) (lf 6107603027) (lf 6107603027)) (node (lf 16712130777) (lf 8781559983183671934988) (lf 16712130777) (lf 16712130777)) (lf 123158993141771))) (node (node (node (lf 1409392645) (lf 918820090991411228) (lf 1409392645) (lf 1409392645)) (node (lf 16107536528) (lf 954865381221662778) (lf 16107536528) (lf 16107536528)) (node (lf 122610379350219) (lf 134703328297002) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440941) (lf 747687700647411744) (lf 3440941) (lf 3440941))) (node (node (lf 1302663) (lf 136351924568104) (lf 1302663) (lf 1302663)) (node (lf 15235375299) (lf 131956831207496) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 882780298318970888) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 111055640920106) (lf 3473755) (lf 3473755))) (node (node (lf 118757323341960) (lf 1116994973712465964) (lf 118757323341960) (lf 118757323341960)) (node (lf 8043708269824413548682) (lf 136354476015706) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090855) (lf 7453160222693544607756) (lf 132507192090855) (lf 132507192090855)) (lf 16643325963)) (node (node (lf 88253503491431971867082756) (lf 8486457135990288580660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1531272257522515988) (lf 137998641659924) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 882786895388737556) (lf 3195139) (lf 3195139)) (lf 123159664312331))) (node (node (node (lf 73735) (lf 8412679153700431380508) (lf 73735) (lf 73735)) (node (lf 31339638464533) (lf 1008923976758116410) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853149) (lf 1103500669115629636) (lf 14832853149) (lf 14832853149)) (node (lf 3277113) (lf 891820483057057824) (lf 3277113) (lf 3277113))) (node (node (lf 1812111379) (lf 981901273039798312) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182341) (lf 1117012568046256204) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 7453232278088559411208) (lf 15504007335) (lf 15504007335)) (node (lf 3359083) (lf 999910174259494968) (lf 3359083) (lf 3359083))) (node (node (lf 120409073901723) (lf 8634031084182186917932) (lf 120409073901723) (lf 120409073901723)) (node (lf 130305886822541) (lf 136354878718054) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 909804095509102604) (lf 2056437) (lf 2056437)) (lf 136350985674796)) (node (node (lf 1026919682631049348) (lf 1053965470187470900) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 52232775720983) (lf 1103492969447112726) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 891794094777892884) (lf 3178765) (lf 3178765)) (lf 16107962379)))) (node (node (node (node (lf 548871) (lf 16644964491) (lf 548871) (lf 548871)) (node (lf 10920724715757726105608) (lf 1053942375476953142) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8191327264458147414166) (lf 134703730999328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162395) (lf 82467130523670) (lf 3162395) (lf 3162395))) (node (node (lf 1269899) (lf 837764092583575592) (lf 1269899) (lf 1269899)) (node (lf 1107986125593821334) (lf 123158993141832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8265145767599913156766) (lf 7305541231908302716936) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195211) (lf 7453367401470543560740) (lf 3195211) (lf 3195211))) (node (node (lf 14295408787) (lf 16644833320) (lf 14295408787) (lf 14295408787)) (node (lf 1035945575395639430) (lf 1053965472334954580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16644964580) (lf 8781532959386884407304) (lf 16644964580) (lf 16644964580)) (lf 3383707)) (node (node (lf 990878240020267148) (lf 1117021361991925804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16040714443) (lf 1130494775062216712) (lf 16040714443) (lf 16040714443)) (node (lf 974935) (lf 891789696731381772) (lf 974935) (lf 974935)) (lf 136351924568075))) (node (node (node (lf 1204363) (lf 8412526031313100505116) (lf 1204363) (lf 1204363)) (node (lf 164929764360204) (lf 8634058111277509328950) (lf 164929764360204) (lf 164929764360204)) (node (lf 136904298930389) (lf 1130534359360454692) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 7453223280784909303834) (lf 3162407) (lf 3162407))) (node (node (lf 7526974222789667537028) (lf 1035926877187244072) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1597507) (lf 1035947767908483144) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 8191029983444245594120) (lf 15772459235) (lf 15772459235)) (node (lf 3490133) (lf 7305793449980110340134) (lf 3490133) (lf 3490133))) (node (node (lf 12282159251) (lf 1008905284120641580) (lf 12282159251) (lf 12282159251)) (node (lf 99739700883462732043010058) (lf 1035951073959657558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 7231790286609372577804) (lf 16175177957) (lf 16175177957)) (lf 94560953106439)) (node (node (lf 2886000675) (lf 131953475518516) (lf 2886000675) (lf 2886000675)) (node (lf 14698586323) (lf 1103472078054785036) (lf 14698586323) (lf 14698586323)) (node (lf 2056379) (lf 6051225691885624573972) (lf 2056379) (lf 2056379)) (lf 131955086163979))) (node (node (node (lf 4630683653) (lf 1035913683047874588) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 1035930175722291258) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 134703730999338) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375413) (lf 91262283989024) (lf 3375413) (lf 3375413))) (node (node (lf 1187857) (lf 15032975400) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 16644964424) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 6125057697579801018376) (lf 15906676933) (lf 15906676933)) (node (lf 3342687) (lf 1071965570347876394) (lf 3342687) (lf 3342687))) (node (node (lf 14496727176) (lf 123156845625388) (lf 14496727176) (lf 14496727176)) (node (lf 8634058124478159274122) (lf 1117018066544001114) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957436268750) (lf 693631311247785996) (lf 131957436268750) (lf 131957436268750)) (lf 810742494416699403)) (node (node (lf 99517413499043) (lf 1008923976355463220) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510599237843) (lf 137998641856532) (lf 121510599237843) (lf 121510599237843)) (node (lf 3285391) (lf 999880487445200916) (lf 3285391) (lf 3285391)) (lf 123159932780555))) (node (node (node (lf 1122439) (lf 8634058096983858167836) (lf 1122439) (lf 1122439)) (node (lf 1387137825643986964) (lf 1008926175781404730) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804045) (lf 1103512763877933126) (lf 14832804045) (lf 14832804045)) (node (lf 3506491) (lf 747687701855387684) (lf 3506491) (lf 3506491))) (node (node (lf 10403094675) (lf 1053958868151468072) (lf 10403094675) (lf 10403094675)) (node (lf 1026937276495052932) (lf 131956429389900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 74770549129224) (lf 16577781959) (lf 16577781959)) (node (lf 3539307) (lf 1071978764487606328) (lf 3539307) (lf 3539307))) (node (node (lf 8043618172539944263818) (lf 8412679162496524402732) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1062970472097464460) (lf 8634112179761805312100) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056439) (lf 738667308461096972) (lf 2056439) (lf 2056439)) (lf 1026919677798285323)) (node (node (lf 88858040197222780681601030) (lf 8634103146174271488052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232641372183) (lf 137999044313114) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 8191237155624174780436) (lf 3293453) (lf 3293453)) (lf 1035953265466703883)))) (node (node (node (node (lf 286739) (lf 1026906483658653724) (lf 286739) (lf 286739)) (node (lf 58827831894059) (lf 1008918478931460150) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 134701180600356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440925) (lf 7305793441184017317910) (lf 3440925) (lf 3440925))) (node (node (lf 42334217805837) (lf 981879282806915112) (lf 42334217805837) (lf 42334217805837)) (node (lf 171527639564328) (lf 123159530078280) (lf 171527639564328) (lf 171527639564328)) (node (lf 1004422578034032798) (lf 666607513789169672) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457357) (lf 8191246171619522560036) (lf 3457357) (lf 3457357))) (node (node (lf 12147925125) (lf 131956831207464) (lf 12147925125) (lf 12147925125)) (node (lf 48933166964805) (lf 8634103163766457532500) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098538) (lf 8781541966586139164680) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 774704907143184412)) (node (node (lf 14966579355) (lf 8633895980591412068404) (lf 14966579355) (lf 14966579355)) (node (lf 1071978770998051014) (lf 137997836550152) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 7305793435686459179020) (lf 7986667575) (lf 7986667575)) (lf 15033491528))) (node (node (node (lf 1597587) (lf 7527091322972686172188) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 1053965470321688630) (lf 130303739076749) (lf 130303739076749)) (node (lf 1117015867454570708) (lf 1130512369261789222) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326247) (lf 84666153779226) (lf 3326247) (lf 3326247))) (node (node (lf 385041) (lf 954863182198259752) (lf 385041) (lf 385041)) (node (lf 13356277955) (lf 128657893703752) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 6125012661583527231496) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 7453376409769309945894) (lf 3424599) (lf 3424599))) (node (node (lf 118209782145171) (lf 1116991675177533484) (lf 118209782145171) (lf 118209782145171)) (node (lf 113813212455107) (lf 1117018066275565654) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 8191020978444014092300) (lf 15906676909) (lf 15906676909)) (lf 98959536488459)) (node (node (lf 12013854883) (lf 1008918478797242420) (lf 12013854883) (lf 12013854883)) (node (lf 14430134467) (lf 1103489670241091596) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 7305604288900155785236) (lf 2007261) (lf 2007261)) (lf 123159530496084))) (node (node (node (lf 13221568645) (lf 1008918477186629660) (lf 13221568645) (lf 13221568645)) (node (lf 12148170915) (lf 8043699252721969889338) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029675210) (lf 138004682096682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506485) (lf 909818389160312864) (lf 3506485) (lf 3506485))) (node (node (lf 2214731785) (lf 16106717224) (lf 2214731785) (lf 2214731785)) (node (lf 97926090784102505085681668) (lf 1117009269511323724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 972885277557686328) (lf 3424613) (lf 3424613))) (node (node (lf 50031738724379) (lf 136350985158700) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336231399437) (lf 1117021365078933594) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 7453178237092054122508) (lf 16175194349) (lf 16175194349)) (lf 918828887084204043)) (node (node (lf 125906229502117) (lf 1008926175378751540) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510330671253) (lf 1130488178931875862) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 7453223277486374420500) (lf 3514795) (lf 3514795)) (lf 136354072715354))) (node (node (node (lf 1122313) (lf 1053965468576858140) (lf 1122313) (lf 1122313)) (node (lf 134152566751380) (lf 1117012566838296634) (lf 134152566751380) (lf 134152566751380)) (node (lf 1826911) (lf 1130534361910591562) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 7969741127546529169444) (lf 3178821) (lf 3178821))) (node (node (lf 12013723795) (lf 131955757334568) (lf 12013723795) (lf 12013723795)) (node (lf 56630151028807) (lf 1117018065604477004) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941351) (lf 972852292208640008) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359091) (lf 8781541999571487998020) (lf 3359091) (lf 3359091))) (node (node (lf 18143888236565) (lf 8634058105779951190060) (lf 18143888236565) (lf 18143888236565)) (node (lf 647243) (lf 136355549839460) (lf 647243) (lf 647243)) (node (lf 2056419) (lf 8191093036038052151308) (lf 2056419) (lf 2056419)) (lf 136351521865735)) (node (node (lf 88859811120685952352403462) (lf 1080992565509832756) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122610110882003) (lf 137999044395034) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244303) (lf 909809593067241494) (lf 3244303) (lf 3244303)) (lf 136354743771236)))) (node (node (node (node (lf 1106053) (lf 6641602571436743295004) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 1008922876978036790) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 189121973370952) (lf 1103489671851704356) (lf 189121973370952) (lf 189121973370952)) (node (lf 3211553) (lf 747682203089240090) (lf 3211553) (lf 3211553))) (node (node (lf 81000834017453136398098442) (lf 131952938418216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 172627285327898) (lf 136353669611592) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101313244) (lf 675614713043927048) (lf 15101313244) (lf 15101313244)) (node (lf 3211601) (lf 91263223545894) (lf 3211601) (lf 3211601))) (node (node (lf 117110136348821) (lf 16644964392) (lf 117110136348821) (lf 117110136348821)) (node (lf 48933166964745) (lf 1117019165652992084) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126030764565946594) (lf 8781650052977196253192) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 981870490002604060)) (node (node (lf 158331889221648) (lf 1116994974249336884) (lf 158331889221648) (lf 158331889221648)) (node (lf 184723188580368) (lf 1130522262853320712) (lf 184723188580368) (lf 184723188580368)) (node (lf 16577781975) (lf 8781532961585907662860) (lf 16577781975) (lf 16577781975)) (lf 128649974579211))) (node (node (node (lf 872488965) (lf 8043618171436002656284) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 1117019163639726134) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275482) (lf 1130525563401519142) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 909811792090693658) (lf 3195179) (lf 3195179))) (node (node (lf 1302673) (lf 131953609588776) (lf 1302673) (lf 1302673)) (node (lf 13624729795) (lf 1053967664244621384) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 8781343808202534502408) (lf 1876069) (lf 1876069)) (node (lf 3227993) (lf 7969903258232626429990) (lf 3227993) (lf 3227993))) (node (node (lf 14563860629) (lf 1116992774689177644) (lf 14563860629) (lf 14563860629)) (node (lf 129206375243971) (lf 1026943874973335642) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 6051207673089068548108) (lf 7449960551) (lf 7449960551)) (lf 126453166161960)) (node (node (lf 29140078370853) (lf 1117004869854134324) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043744303020015894674) (lf 1130514566540247052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 909407) (lf 8781343814799604269076) (lf 909407) (lf 909407)) (lf 136353670029396))) (node (node (node (lf 11074183301) (lf 1117004868243521564) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 1008922877246472250) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 138003205521464) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3424567) (lf 107756703383584) (lf 3424567) (lf 3424567))) (node (node (lf 1187981) (lf 1026932871938015272) (lf 1187981) (lf 1187981)) (node (lf 125908377182403) (lf 1008926176989364300) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 747672307753074696) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359079) (lf 972886377069330488) (lf 3359079) (lf 3359079))) (node (node (lf 10404369013426299748362) (lf 1117004869317263404) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 112713566560397) (lf 131956697989220) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 76968632778764) (lf 811059) (lf 811059)) (lf 1026915282369413164)) (node (node (lf 1026919682631049378) (lf 1080983769416679476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9003002017000365523092) (lf 137998775959574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7305658332095684329492) (lf 3227913) (lf 3227913)) (lf 126458870685798))) (node (node (node (lf 79791760605864921497911300) (lf 8634103132980131954716) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772698647) (lf 131956429242426) (lf 31339772698647) (lf 31339772698647)) (node (lf 123710025195735) (lf 5534653800828964536328) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162439) (lf 909817289648717860) (lf 3162439) (lf 3162439))) (node (node (lf 7748434236364146507923) (lf 1035947767908483112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821735768226848774) (lf 1008923978502946900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175128805) (lf 909801896486043656) (lf 16175128805) (lf 16175128805)) (lf 3506547)) (node (node (lf 1279038238836817932) (lf 1053965469650599980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302214727) (lf 136355549888618) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7231871351402665394188) (lf 1859763) (lf 1859763)) (lf 123157517230134)) (node (node (lf 1035927981061849222) (lf 1008908583326662710) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804250415303) (lf 1130514567479771162) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 7231862349700968775702) (lf 3195157) (lf 3195157)) (lf 131956831207435))))) (node (node (node (node (node (lf 155653) (lf 136355146457194) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 123157516714038) (lf 31338833158153) (lf 31338833158153)) (node (lf 122609976533143) (lf 16844668960) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 7231871356900223533078) (lf 3277079) (lf 3277079))) (node (node (lf 352267) (lf 136355549249564) (lf 352267) (lf 352267)) (node (lf 12282290327) (lf 1117021362931449914) (lf 12282290327) (lf 12282290327)) (node (lf 122610245099727) (lf 630578717441228808) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342663) (lf 999889283538419748) (lf 3342663) (lf 3342663))) (node (node (lf 10182981059645083369476) (lf 126458870415400) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 127008023109831) (lf 1117012568583127124) (lf 127008023109831) (lf 127008023109831)) (node (lf 16108011748) (lf 7453367386077380771848) (lf 16108011748) (lf 16108011748)) (lf 3219847)) (node (node (lf 86321998758028) (lf 1080989266438029356) (lf 86321998758028) (lf 86321998758028)) (node (lf 7449862223) (lf 137997836353544) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 891789696731267084) (lf 2007253) (lf 2007253)) (lf 123157785698362))) (node (node (node (lf 1204359) (lf 1116987276057215004) (lf 1204359) (lf 1204359)) (node (lf 164929764409380) (lf 1117010367546572854) (lf 164929764409380) (lf 164929764409380)) (node (lf 136904298930391) (lf 1103503965503078436) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195173) (lf 972862187813208090) (lf 3195173) (lf 3195173))) (node (node (lf 112711552835717) (lf 981883680853491752) (lf 112711552835717) (lf 112711552835717)) (node (lf 1532063) (lf 131955757334600) (lf 1532063) (lf 1532063)) (node (lf 7181475939) (lf 7231799291609604079624) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 972868784883171366) (lf 3391829) (lf 3391829))) (node (node (lf 10256777044238822162438) (lf 7822230229749414133804) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12101460469257547055112) (lf 8634058128869695373398) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726117) (lf 6124985642184786214924) (lf 15906726117) (lf 15906726117)) (lf 136349911932956)) (node (node (lf 2617548835) (lf 1026919677798449204) (lf 2617548835) (lf 2617548835)) (node (lf 5704933395) (lf 1130485979237498892) (lf 5704933395) (lf 5704933395)) (node (lf 136905708437720) (lf 8191327223218675843084) (lf 136905708437720) (lf 136905708437720)) (lf 1026932871938015243))) (node (node (node (lf 2483134469) (lf 954848888547246108) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 981886979388538938) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 138001863180330) (lf 122610379350171) (lf 122610379350171)) (node (lf 3457325) (lf 90163711868960) (lf 3457325) (lf 3457325))) (node (node (lf 1695879) (lf 112155286896680) (lf 1695879) (lf 1695879)) (node (lf 8338874188302428700867) (lf 136354877718600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848296484) (lf 891787497707929608) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490139) (lf 122052099375146) (lf 3490139) (lf 3490139))) (node (node (lf 14496743572) (lf 918828887084433452) (lf 14496743572) (lf 14496743572)) (node (lf 8634004080183119200394) (lf 8486529214475047567450) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192090831) (lf 693631310576697356) (lf 132507192090831) (lf 132507192090831)) (lf 16644137000)) (node (node (lf 88255274378863047984037892) (lf 8634031088580233429044) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12544182333624451366932) (lf 1130494775867523092) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3219847) (lf 891794094777696276) (lf 3219847) (lf 3219847)) (lf 1035945568885194763))) (node (node (node (lf 188423) (lf 1117010365801742364) (lf 188423) (lf 188423)) (node (lf 1387139475112869924) (lf 8412679170193105797178) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15101305045) (lf 1130525565414785092) (lf 15101305045) (lf 15101305045)) (node (lf 3359035) (lf 909835981346619424) (lf 3359035) (lf 3359035))) (node (node (lf 1812127763) (lf 123159530078248) (lf 1812127763) (lf 1812127763)) (node (lf 1026937276964839618) (lf 1026943874033811532) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577847527) (lf 7969741112153366380552) (lf 16577847527) (lf 16577847527)) (node (lf 3441003) (lf 1071967769371164728) (lf 3441003) (lf 3441003))) (node (node (lf 120409073868947) (lf 1117009267363840044) (lf 120409073868947) (lf 120409073868947)) (node (lf 1062970472097464516) (lf 131957100642410) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007267) (lf 972854491231813644) (lf 2007267) (lf 2007267)) (lf 136350984929291)) (node (node (lf 1368103) (lf 131956429193268) (lf 1368103) (lf 1368103)) (node (lf 48934106488855) (lf 1130514567211335702) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 909808493555810324) (lf 3195149) (lf 3195149)) (lf 16644833415)))) (node (node (node (node (lf 155659) (lf 774704900767809564) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 131953609736246) (lf 32438747504683) (lf 32438747504683)) (node (lf 9076798002144061571222) (lf 138002265882656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195163) (lf 909809593067323414) (lf 3195163) (lf 3195163))) (node (node (lf 1663115) (lf 94562832187432) (lf 1663115) (lf 1663115)) (node (lf 31339772813353) (lf 1035940071326974024) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008928926708973726) (lf 7453115184498247565320) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3342667) (lf 8191237164420267802660) (lf 3342667) (lf 3342667))) (node (node (lf 10537312389) (lf 1053967664244621352) (lf 10537312389) (lf 10537312389)) (node (lf 1035945575865442438) (lf 131956429455444) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925227) (lf 7453376393276635529224) (lf 1925227) (lf 1925227)) (lf 3441023)) (node (node (lf 120956816359564) (lf 136355549380652) (lf 120956816359564) (lf 120956816359564)) (node (lf 14966972615) (lf 134699301552136) (lf 14966972615) (lf 14966972615)) (node (lf 974903) (lf 909804095509299212) (lf 974903) (lf 974903)) (lf 136351925231674))) (node (node (node (lf 1335435) (lf 8486313007608072929308) (lf 1335435) (lf 1335435)) (node (lf 11611185293) (lf 1117012566569861174) (lf 11611185293) (lf 11611185293)) (node (lf 15101272277) (lf 137999849701414) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 747682204297248794) (lf 3227943) (lf 3227943))) (node (node (lf 7527046280383705464964) (lf 1053941275965161512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4765294659) (lf 136354072313928) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 8781325793804024987656) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 7453367402570055188518) (lf 3539285) (lf 3539285))) (node (node (lf 12282224791) (lf 8412526040109193527340) (lf 12282224791) (lf 12282224791)) (node (lf 99740291179273090748661770) (lf 1053965472469172310) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 7305577262904345001996) (lf 16175177933) (lf 16175177933)) (lf 94567060045864)) (node (node (lf 11208532131) (lf 136351522029620) (lf 11208532131) (lf 11208532131)) (node (lf 14295916739) (lf 134699569987596) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 6125012668180596998164) (lf 2056429) (lf 2056429)) (lf 136353133158476))) (node (node (node (lf 9463472261) (lf 136349911416860) (lf 9463472261) (lf 9463472261)) (node (lf 3691405347) (lf 131953878171706) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066907) (lf 138002265882666) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 91263223513120) (lf 3391797) (lf 3391797))) (node (node (lf 1140957193) (lf 125351037042728) (lf 1140957193) (lf 1140957193)) (node (lf 55530505183301) (lf 1008922878454431820) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676901) (lf 738665108498317320) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 972888576092618794) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1026915279751938092) (lf 1269787) (lf 1269787)) (node (lf 1679437) (lf 1080990369036681306) (lf 1679437) (lf 1679437)) (node (lf 131957436235982) (lf 693631312187310092) (lf 131957436235982) (lf 131957436235982)) (lf 810742500255236140)) (node (node (lf 125905692565667) (lf 8412679166894570913844) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510599237829) (lf 1130514567077117972) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 1071938082556870676) (lf 3318163) (lf 3318163)) (lf 123159933182042))) (node (node (node (lf 1237127) (lf 1117012564825030684) (lf 1237127) (lf 1237127)) (node (lf 1387139475112755220) (lf 8412697184591615311930) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14832803997) (lf 1130534361642156102) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 7231871364596804927524) (lf 3522875) (lf 3522875))) (node (node (lf 12013707411) (lf 131955623100456) (lf 12013707411) (lf 12013707411)) (node (lf 8412670172895966150788) (lf 136354475901004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 882780298319052808) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 7453376426261984362564) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 1117010366875484204) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8707854107422429315212) (lf 1117019166726733924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 7231862344203410636812) (lf 2023651) (lf 2023651)) (lf 1035926877187244043)) (node (node (lf 88859811084653856798556166) (lf 1117018063993864244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 65426780905495) (lf 1103472078994309146) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326221) (lf 7453178242589612261398) (lf 3326221) (lf 3326221)) (lf 1053967664244621323)))) (node (node (node (node (lf 548883) (lf 1053928081825529884) (lf 548883) (lf 548883)) (node (lf 58827831861283) (lf 8412634131997808754742) (lf 58827831861283) (lf 58827831861283)) (node (lf 1777753) (lf 137999715483684) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 7453367393773962166294) (lf 3490077) (lf 3490077))) (node (node (lf 80999653353768227677749252) (lf 123156845396008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1531963) (lf 1026937269984591944) (lf 1531963) (lf 1531963)) (node (lf 123710025212121) (lf 6124985639985762959368) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490125) (lf 8781541981979301953572) (lf 3490125) (lf 3490125))) (node (node (lf 14295408773) (lf 136354877718568) (lf 14295408773) (lf 14295408773)) (node (lf 40136939708425) (lf 1080989269122383956) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 7969903241739952013320) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 837755301926486044)) (node (node (lf 1302679) (lf 1116992775226048564) (lf 1302679) (lf 1302679)) (node (lf 5302231113) (lf 1130511267736879112) (lf 5302231113) (lf 5302231113)) (node (lf 16712130791) (lf 7453367388276404027404) (lf 16712130791) (lf 16712130791)) (lf 15032975371))) (node (node (node (lf 1597603) (lf 1008906382558543900) (lf 1597603) (lf 1597603)) (node (lf 129753983254668) (lf 131956429209654) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794139) (lf 1103492970520854566) (lf 1794139) (lf 1794139)) (node (lf 3408169) (lf 909811792090578970) (lf 3408169) (lf 3408169))) (node (node (lf 9961593105863934033926) (lf 981884780365135912) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 13624713411) (lf 16107962440) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 693629112224530440) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 7969885243834116915238) (lf 3490135) (lf 3490135))) (node (node (lf 118209782210711) (lf 819749695013699628) (lf 118209782210711) (lf 118209782210711)) (node (lf 120410416455883) (lf 1117019165787209814) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301)) (lf 9328721960)) (node (node (lf 15235080355) (lf 8412634130898297126964) (lf 15235080355) (lf 15235080355)) (node (lf 14430134419) (lf 1103490769752735756) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 7453178241490100633620) (lf 1941725) (lf 1941725)) (lf 1035944469373550603))) (node (node (node (lf 10000375941) (lf 8412634117704157593628) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 1008918479199895610) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675162) (lf 138001997414456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522869) (lf 999890383049900064) (lf 3522869) (lf 3522869))) (node (node (lf 139273) (lf 16643588136) (lf 139273) (lf 139273)) (node (lf 97926681079912863791333380) (lf 8043744298613848326220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 7453223270889304653832) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 999906875724562488) (lf 3457381) (lf 3457381))) (node (node (lf 50031738707987) (lf 1008918478260371500) (lf 50031738707987) (lf 50031738707987)) (node (lf 5167947789) (lf 136355549757530) (lf 5167947789) (lf 5167947789)) (node (lf 1974511) (lf 7969687071156861091852) (lf 1974511) (lf 1974511)) (lf 981879282806915079)) (node (node (lf 125905692565637) (lf 8412697181293080428596) (lf 125905692565637) (lf 125905692565637)) (node (lf 9003002018649834406084) (lf 137998775877654) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3383707) (lf 8191093040436098662420) (lf 3383707) (lf 3383707)) (lf 125359359058020))) (node (node (node (lf 40134926016521) (lf 131956428996636) (lf 40134926016521) (lf 40134926016521)) (node (lf 1098977826827436180) (lf 1026943872825851962) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376087639) (lf 1130534362850115672) (lf 6376087639) (lf 6376087639)) (node (lf 3195205) (lf 8191102056431446442020) (lf 3195205) (lf 3195205))) (node (node (lf 14161207443) (lf 136353803845672) (lf 14161207443) (lf 14161207443)) (node (lf 56630687899719) (lf 1117019165116121164) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1071931485487185928) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 7969903274725300846660) (lf 3391859) (lf 3391859))) (node (node (lf 18143888236557) (lf 1117012565898772524) (lf 18143888236557) (lf 18143888236557)) (node (lf 647239) (lf 1080992568865276006) (lf 647239) (lf 647239)) (node (lf 2056403) (lf 8781388846397831544844) (lf 2056403) (lf 2056403)) (lf 136351522545716)) (node (node (lf 127005875298467) (lf 1117021362528796724) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311441748167) (lf 137999044509722) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 6125057705276382412822) (lf 3260687) (lf 3260687)) (lf 136354743484427)))) (node (node (node (node (lf 1138821) (lf 1008900885000323100) (lf 1138821) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 8634031089679745056822) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 189121973354568) (lf 1130511269615927332) (lf 189121973354568) (lf 189121973354568)) (node (lf 3244321) (lf 84666153697306) (lf 3244321) (lf 3244321))) (node (node (lf 112709673787525) (lf 136350984929320) (lf 112709673787525) (lf 112709673787525)) (node (lf 1414162721943142426) (lf 123159664312392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101313240) (lf 6051207670890045292552) (lf 15101313240) (lf 15101313240)) (node (lf 3244369) (lf 909818389160345638) (lf 3244369) (lf 3244369))) (node (node (lf 7822230220957683957892) (lf 6715425585324827770924) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 5973286981) (lf 1117021364676280404) (lf 5973286981) (lf 5973286981)) (node (lf 1126030764565946570) (lf 5534689831825006821388) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 123155771523083)) (node (node (lf 158331889221648) (lf 918833285130944564) (lf 158331889221648) (lf 158331889221648)) (node (lf 184723188547600) (lf 1130525561388253192) (lf 184723188547600) (lf 184723188547600)) (node (lf 16577781943) (lf 7453376395475658784780) (lf 16577781943) (lf 16577781943)) (lf 128652189450312))) (node (node (node (lf 1409359877) (lf 1008908581581832220) (lf 1409359877) (lf 1409359877)) (node (lf 1417361) (lf 1117021362663014454) (lf 1417361) (lf 1417361)) (node (lf 1558297154224209946) (lf 1130534359494672422) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 7305793443383040573466) (lf 3244331) (lf 3244331))) (node (node (lf 1695889) (lf 136351656099880) (lf 1695889) (lf 1695889)) (node (lf 14161600707) (lf 131956696973384) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542276) (lf 738665108095631368) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277145) (lf 8191264187117543702566) (lf 3277145) (lf 3277145))) (node (node (lf 14563860617) (lf 837764093523214380) (lf 14563860617) (lf 14563860617)) (node (lf 129207314784459) (lf 1035951074228093018) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960527) (lf 675616912738271244) (lf 7449960527) (lf 7449960527)) (lf 128652189450280)) (node (node (lf 55528357437477) (lf 8043735278220454035508) (lf 55528357437477) (lf 55528357437477)) (node (lf 1744981) (lf 1130525561656688652) (lf 1744981) (lf 1744981)) (node (lf 210014640652382) (lf 738671705165398036) (lf 210014640652382) (lf 210014640652382)) (lf 136353669611531))) (node (node (node (lf 13221666949) (lf 1008922875233206300) (lf 13221666949) (lf 13221666949)) (node (lf 12550824099) (lf 8634031091878768312378) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 138003608223800) (lf 15101305051) (lf 15101305051)) (node (lf 3178809) (lf 108856349229088) (lf 3178809) (lf 3178809))) (node (node (lf 1187977) (lf 131955086164008) (lf 1187977) (lf 1187977)) (node (lf 125908377247941) (lf 8412697194487219961932) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012120989734) (lf 747672308692598792) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408231) (lf 999907975236206648) (lf 3408231) (lf 3408231))) (node (node (lf 120407194837147) (lf 1008922876306948140) (lf 120407194837147) (lf 120407194837147)) (node (lf 121509793849485) (lf 136354744500324) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 76969572302860) (lf 679987) (lf 679987)) (lf 1035922479140667403)) (node (node (lf 1026915284114751620) (lf 1117012566435643444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9003002018649834291348) (lf 137998776074262) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 7453232284685629177876) (lf 3260681) (lf 3260681)) (lf 126458870415371))) (node (node (node (lf 9740205152083120300038) (lf 1117018062383251484) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11437512781245968695334) (lf 136354475753530) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123710025195727) (lf 5682227753418909384712) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 882795691481956388) (lf 3211591) (lf 3211591))) (node (node (lf 1220629) (lf 1053962166686400552) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768159698950) (lf 8412679184486756958292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711999717) (lf 972852292208754696) (lf 16711999717) (lf 16711999717)) (lf 3539315)) (node (node (lf 86322065875085) (lf 131956429127724) (lf 86322065875085) (lf 86322065875085)) (node (lf 6375989323) (lf 1130480481410842632) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 7453232280287582666764) (lf 1728691) (lf 1728691)) (lf 123157516566539)) (node (node (lf 126456052375686) (lf 8633913996089433210934) (lf 126456052375686) (lf 126456052375686)) (node (lf 119311441649815) (lf 1130525562596212762) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227925) (lf 7453223278585886048278) (lf 3227925) (lf 3227925)) (lf 136354877718539))))) (node (node (node (node (node (lf 286725) (lf 16644964487) (lf 286725) (lf 286725)) (node (lf 1333096278779019300) (lf 1026920777310076982) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 135804653068439) (lf 16844783648) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293463) (lf 7453232285785140805654) (lf 3293463) (lf 3293463))) (node (node (lf 614411) (lf 810742494416699432) (lf 614411) (lf 614411)) (node (lf 16577388711) (lf 136355549495354) (lf 16577388711) (lf 16577388711)) (node (lf 122610245099679) (lf 630578718380752904) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457353) (lf 1071946878650089508) (lf 3457353) (lf 3457353))) (node (node (lf 10537312403) (lf 128657893703720) (lf 10537312403) (lf 10537312403)) (node (lf 963883583311200390) (lf 1026943874570682452) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16644882660) (lf 7969876220142187741192) (lf 16644882660) (lf 16644882660)) (lf 3416479)) (node (node (lf 120956816408724) (lf 1117018063456993324) (lf 120956816408724) (lf 120956816408724)) (node (lf 13893198023) (lf 1103472077786349576) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 909804095509184524) (lf 2007221) (lf 2007221)) (lf 1053944576715079738))) (node (node (node (lf 1335431) (lf 7822230220953321111580) (lf 1335431) (lf 1335431)) (node (lf 164929764409356) (lf 1008926175512969270) (lf 164929764409356) (lf 164929764409356)) (node (lf 15101272279) (lf 1130525563267301412) (lf 15101272279) (lf 15101272279)) (node (lf 3227941) (lf 6125057707475405668378) (lf 3227941) (lf 3227941))) (node (node (lf 112711552966797) (lf 123157382332456) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499295) (lf 136353803845704) (lf 1499295) (lf 1499295)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 999890383050047526) (lf 3424597) (lf 3424597))) (node (node (lf 1252047979033059334) (lf 7896017206044386557996) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1663051) (lf 1117012568717344854) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 666609713483513868) (lf 15906726093) (lf 15906726093)) (lf 136349911056395)) (node (node (lf 2885984291) (lf 1035926877187407924) (lf 2885984291) (lf 2885984291)) (node (lf 6107619411) (lf 1130488178260787212) (lf 6107619411) (lf 6107619411)) (node (lf 2056427) (lf 7231799298206673846292) (lf 2056427) (lf 2056427)) (lf 1035940071326973963))) (node (node (node (lf 4630618117) (lf 123155771883548) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 123157785149498) (lf 3691421747) (lf 3691421747)) (node (lf 121510733439179) (lf 134703462531114) (lf 121510733439179) (lf 121510733439179)) (node (lf 3506477) (lf 891802890870751264) (lf 3506477) (lf 3506477))) (node (node (lf 1695903) (lf 116553870278696) (lf 1695903) (lf 1695903)) (node (lf 1613893) (lf 131957099675720) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 909801896485847048) (lf 15369789637) (lf 15369789637)) (node (lf 3539291) (lf 909834881834975274) (lf 3539291) (lf 3539291))) (node (node (lf 118757323341960) (lf 954857684640268332) (lf 118757323341960) (lf 118757323341960)) (node (lf 8634058124478226456714) (lf 8634103167064992415834) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 6051225687487578062860) (lf 131407411994831) (lf 131407411994831)) (lf 810742494416699399)) (node (node (lf 88255274414891845003001860) (lf 1117009267900710964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1531270608053633044) (lf 134700106858516) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 909808493555613716) (lf 3227907) (lf 3227907)) (lf 136353804247126))) (node (node (node (lf 319495) (lf 1008926173768138780) (lf 319495) (lf 319495)) (node (lf 1387139475112869908) (lf 8634040099078023069754) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15101305037) (lf 1130514570432561222) (lf 15101305037) (lf 15101305037)) (node (lf 3440955) (lf 999917870841004064) (lf 3440955) (lf 3440955))) (node (node (lf 3422740499) (lf 1026937269984591912) (lf 3422740499) (lf 3422740499)) (node (lf 954875284410613892) (lf 1035951073288568908) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911047) (lf 8191102041038283653128) (lf 16040911047) (lf 16040911047)) (node (lf 3457387) (lf 999917870841004088) (lf 3457387) (lf 3457387))) (node (node (lf 6862900449933387776138) (lf 8043744281021662281772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 990904631520952460) (lf 136355147153514) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 6125057699778824273932) (lf 2007251) (lf 2007251)) (lf 136350985707564)) (node (node (lf 30239724216359) (lf 136354475704372) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232641470535) (lf 1130525562327777302) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 999880487445397524) (lf 3244301) (lf 3244301)) (lf 16644833291)))) (node (node (node (node (lf 286731) (lf 810733698323644444) (lf 286731) (lf 286731)) (node (lf 58827026571307) (lf 136351656247350) (lf 58827026571307) (lf 58827026571307)) (node (lf 9076770979996205891734) (lf 138003608223776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277083) (lf 882787994900561942) (lf 3277083) (lf 3277083))) (node (node (lf 1155085) (lf 954857684640038952) (lf 1155085) (lf 1155085)) (node (lf 1405154423445291048) (lf 1053954470104891464) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1008928926708908190) (lf 8781280757807751200776) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375437) (lf 8781532974780047196196) (lf 3375437) (lf 3375437))) (node (node (lf 12147990677) (lf 131956696973352) (lf 12147990677) (lf 12147990677)) (node (lf 8486466157489704943750) (lf 136354475966548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 7969885227341442498568) (lf 61030076604459) (lf 61030076604459)) (lf 3473791)) (node (node (lf 10671579287) (lf 1008906384169156660) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 137997836435464) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 999876089398886412) (lf 7986798679) (lf 7986798679)) (lf 112159514787912))) (node (node (node (lf 1597579) (lf 8633886960198017777692) (lf 1597579) (lf 1597579)) (node (lf 15906218149) (lf 1026943872557416502) (lf 15906218149) (lf 15906218149)) (node (lf 16711885013) (lf 134701314932774) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 7231871359099246788634) (lf 3260711) (lf 3260711))) (node (node (lf 7527046286980976582794) (lf 136351521865768) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 5033730115) (lf 125359358771272) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 693629111553441800) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 7969876236634862157862) (lf 3359063) (lf 3359063))) (node (node (lf 14429708439) (lf 8486313016404165951532) (lf 14429708439) (lf 14429708439)) (node (lf 99740291233317385855918090) (lf 131956429471830) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177901) (lf 7453151215494289850380) (lf 16175177901) (lf 16175177901)) (lf 94560953106443)) (node (node (lf 12013838499) (lf 7822338320538517733428) (lf 12013838499) (lf 12013838499)) (node (lf 14295916691) (lf 137998104870924) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 693635710233821204) (lf 2056413) (lf 2056413)) (lf 136353132675083))) (node (node (node (lf 10000343173) (lf 7896125283639350624284) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 136351924682810) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 138003205521450) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 882796790993436704) (lf 3424565) (lf 3424565))) (node (node (lf 2214731789) (lf 126450682888232) (lf 2214731789) (lf 2214731789)) (node (lf 55531042054213) (lf 8486457149184428113996) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369543845) (lf 738665109437841416) (lf 15369543845) (lf 15369543845)) (node (lf 3375461) (lf 891820483057057848) (lf 3375461) (lf 3375461))) (node (node (lf 32437539397651) (lf 1035922479140896812) (lf 32437539397651) (lf 32437539397651)) (node (lf 5167996997) (lf 1117019166055645274) (lf 5167996997) (lf 5167996997)) (node (lf 131407344877774) (lf 7231817308207136849932) (lf 131407344877774) (lf 131407344877774)) (lf 837764098019508268)) (node (node (lf 125906229436579) (lf 8634040095779488186420) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510599237781) (lf 1130525562193559572) (lf 121510599237781) (lf 121510599237781)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935)) (lf 1035947767908483083))) (node (node (node (lf 1368199) (lf 1026943870812586012) (lf 1368199) (lf 1368199)) (node (lf 99517816152213) (lf 8486484160886587736122) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832738461) (lf 1103503968053215306) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 136353669611560) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276964839556) (lf 8486529206778466173004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15503777959) (lf 891787497708011528) (lf 15503777959) (lf 15503777959)) (node (lf 3309935) (lf 7969885260326791331908) (lf 3309935) (lf 3309935))) (node (node (lf 8043618172539877081226) (lf 1008926174841880620) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1062970472097415308) (lf 1080992568731058276) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023635) (lf 7305649320498383061004) (lf 2023635) (lf 2023635)) (lf 1053941275965161483)) (node (node (lf 88859811120682653817520134) (lf 8634112153373526245428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215151174) (lf 1130493676758532122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 747680004065984534) (lf 3162383) (lf 3162383)) (lf 131956696973323)))) (node (node (node (node (lf 548899) (lf 131951864643612) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 1117004869988352054) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106603593) (lf 134701180715044) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 8191264178321450680342) (lf 3522845) (lf 3522845))) (node (node (lf 81000833945388945089052676) (lf 1026915279751708712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 172627285393450) (lf 1035944469373550664) (lf 172627285393450) (lf 172627285393450)) (node (lf 123709958095064) (lf 666607515399782408) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539277) (lf 8191264186018032074788) (lf 3539277) (lf 3539277))) (node (node (lf 14295670933) (lf 131957099675688) (lf 14295670933) (lf 14295670933)) (node (lf 5973286983) (lf 1117018066141347924) (lf 5973286983) (lf 5973286983)) (node (lf 13355938164155175485482) (lf 8781559980984648679432) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 85771235688476)) (node (node (lf 14966579351) (lf 1008908583192444980) (lf 14966579351) (lf 14966579351)) (node (lf 1513252360850833424) (lf 1130512367248523272) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16712130775) (lf 7969876222341210996748) (lf 16712130775) (lf 16712130775)) (lf 15033524296))) (node (node (node (lf 7158066364012550996100) (lf 8633895967397272535068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 136354475720758) (lf 3154468903) (lf 3154468903)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 882790193923817498) (lf 3457321) (lf 3457321))) (node (node (lf 1187979) (lf 123157516566568) (lf 1187979) (lf 1187979)) (node (lf 14161584323) (lf 16644833352) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 693629113164054536) (lf 15772442819) (lf 15772442819)) (node (lf 3178841) (lf 8191246172719034187814) (lf 3178841) (lf 3178841))) (node (node (lf 7896026205551422750854) (lf 1008906383632285740) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 129206509478091) (lf 1117021364810498134) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855504637150434525356) (lf 5682272791614206427148) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 15033491496)) (node (node (lf 1017911383462019235) (lf 8486421107193269551156) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14698569923) (lf 1130512367516958732) (lf 14698569923) (lf 14698569923)) (node (lf 137455329968348) (lf 7969687075554907602964) (lf 137455329968348) (lf 137455329968348)) (lf 131955623100427))) (node (node (node (lf 11074117765) (lf 8486421093999130017820) (lf 11074117765) (lf 11074117765)) (node (lf 12550856883) (lf 1117004870256787514) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 134703730999352) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359031) (lf 1071947978161569824) (lf 3359031) (lf 3359031))) (node (node (lf 270353) (lf 954875276826345512) (lf 270353) (lf 270353)) (node (lf 97926681115943860034904068) (lf 8412679180088710447180) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13208400242012121219142) (lf 8191093033839028895752) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506533) (lf 1071964470836232248) (lf 3506533) (lf 3506533))) (node (node (lf 10404224881745549475850) (lf 8412634126500250615852) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1495237412451287052) (lf 1035953273654001764) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974509) (lf 738667307118886924) (lf 1974509) (lf 1974509)) (lf 981879286095626284)) (node (node (lf 125906229436549) (lf 8486484157588052852788) (lf 125906229436549) (lf 125906229436549)) (node (lf 9003002018649834406036) (lf 1103472078725873686) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 747678905762365460) (lf 3178761) (lf 3178761)) (lf 125359358771211))) (node (node (node (lf 9740061023700435124228) (lf 136354475507740) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134152566636692) (lf 1035951072080609338) (lf 134152566636692) (lf 134152566636692)) (node (lf 6376054863) (lf 1130534363252768862) (lf 6376054863) (lf 6376054863)) (node (lf 3227973) (lf 8781397866791225835556) (lf 3227973) (lf 3227973))) (node (node (lf 12013756563) (lf 123159932780584) (lf 12013756563) (lf 12013756563)) (node (lf 98530627489893313900199942) (lf 1117021364139409484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 882780298319167496) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424627) (lf 8191264204709729747014) (lf 3424627) (lf 3424627))) (node (node (lf 15944730714125) (lf 1026943871886327852) (lf 15944730714125) (lf 15944730714125)) (node (lf 778319) (lf 1117021365884239974) (lf 778319) (lf 778319)) (node (lf 2056371) (lf 747674506776330252) (lf 2056371) (lf 2056371)) (lf 136351521865739)) (node (node (lf 100066766635142) (lf 136355549446196) (lf 100066766635142) (lf 100066766635142)) (node (lf 122610110881991) (lf 1130511268944838682) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 738672805079711766) (lf 3293455) (lf 3293455)) (lf 136354743804004)))) (node (node (node (node (lf 1204357) (lf 8412490002516081475612) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 1117009268034928694) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709622509781) (lf 1103490771363348516) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277089) (lf 882790193923620890) (lf 3277089) (lf 3277089))) (node (node (lf 112710479126669) (lf 819754091852234792) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824091) (lf 1026938369496236104) (lf 12550824091) (lf 12550824091)) (node (lf 15101296856) (lf 6124994647185017716744) (lf 15101296856) (lf 15101296856)) (node (lf 3260753) (lf 882796790993584166) (lf 3260753) (lf 3260753))) (node (node (lf 1237015) (lf 6862999537914772619308) (lf 1237015) (lf 1237015)) (node (lf 4899512329) (lf 136355549708372) (lf 4899512329) (lf 4899512329)) (node (lf 1126029664987136202) (lf 5682263784414951669772) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 1035913683047514123)) (node (node (lf 19327623196) (lf 954862082686779444) (lf 19327623196) (lf 19327623196)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7969903243938975268876) (lf 16577650871) (lf 16577650871)) (lf 16106717195))) (node (node (node (lf 2483101701) (lf 8633913981795782049820) (lf 2483101701) (lf 2483101701)) (node (lf 1974445) (lf 136355549462582) (lf 1974445) (lf 1974445)) (node (lf 1558295504352788506) (lf 16442130474) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309867) (lf 8191327230915257237530) (lf 3309867) (lf 3309867))) (node (node (lf 1302667) (lf 123157785034792) (lf 1302667) (lf 1302667)) (node (lf 15235342531) (lf 136354743484488) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542244) (lf 747672307484590088) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359067) (lf 8191327237512327004198) (lf 3359067) (lf 3359067))) (node (node (lf 14563844233) (lf 8043618180232095678508) (lf 14563844233) (lf 14563844233)) (node (lf 129207314800843) (lf 1053965472737607770) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 675616913677795340) (lf 7449960495) (lf 7449960495)) (lf 16107266088)) (node (node (lf 55528894308389) (lf 1008922876843819060) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933972254741) (lf 1130534357749841932) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 747678904554356756) (lf 3162371) (lf 3162371)) (lf 136353670062164))) (node (node (node (lf 13221798021) (lf 1117009266290098204) (lf 13221798021) (lf 13221798021)) (node (lf 12550824083) (lf 1117009268303364154) (lf 12550824083) (lf 12550824083)) (node (lf 14832853205) (lf 138004682096696) (lf 14832853205) (lf 14832853205)) (node (lf 3211577) (lf 111055640920096) (lf 3211577) (lf 3211577))) (node (node (lf 1204243) (lf 136353132675112) (lf 1204243) (lf 1204243)) (node (lf 117111747289221) (lf 8486484170782192386124) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 7231871349203642138632) (lf 16040911075) (lf 16040911075)) (node (lf 3424615) (lf 1071965570347876408) (lf 3424615) (lf 3424615))) (node (node (lf 102814874558611) (lf 8412670155297269645356) (lf 102814874558611) (lf 102814874558611)) (node (lf 130305886871693) (lf 1053968771675144294) (lf 130305886871693) (lf 130305886871693)) (node (lf 1666396739890462770) (lf 882782497342226444) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1053936877918584843)) (node (node (lf 1026919682161262724) (lf 1026943872423198772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1761367) (lf 1130511268676403222) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 81367618895892) (lf 3293449) (lf 3293449)) (lf 128657893703691))) (node (node (node (lf 79174032212100) (lf 8634112140179386712092) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512781245968695318) (lf 8486529196882861523002) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123710025195679) (lf 630578716770140168) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 891802890870915108) (lf 3227975) (lf 3227975))) (node (node (lf 46732801187861) (lf 131956025802792) (lf 46732801187861) (lf 46732801187861)) (node (lf 118211393151171) (lf 1117010369559838804) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712081639) (lf 999873890375630856) (lf 16712081639) (lf 16712081639)) (lf 3252619)) (node (node (lf 121506572230805) (lf 136354475638828) (lf 121506572230805) (lf 121506572230805)) (node (lf 7449731147) (lf 1130484879457419272) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 8781397853597086302220) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136351656763446)) (node (node (lf 31338833174565) (lf 1080966177364590646) (lf 31338833174565) (lf 31338833174565)) (node (lf 122609976631495) (lf 1130534358689366042) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162391) (lf 8781388851895389683734) (lf 3162391) (lf 3162391)) (lf 136354878021734))))))
set_option maxRecDepth 524288 in
private def p32282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c01a80cf010216a42d380c7033206541a58c7717d231cc7cb80e5086e222a7d5c7050c193ea62f285c50c36066a7c4c23d04293d86381867a92d31a641cb488b82b202d430687218e0a17c210ac21518a6304439080bb033206540c88c7717d22ffc7cb896901ae039403280850eae02d410681570c171d54305472198223d8439047318e6217da390cc5312ce222c1428c3d046e06ac03382791822317c39080cb0336037430c8b9f0b82080c31581ea8e43314c10a871512ce222c1428c3d046e019c608893f010a3e247d347158b5e16ac2d380890116062439082110e293e9e0648fa586e2247a7d1c0b51f3725cc30c4f89911630442d780cf01a62efc5cf8089009a078c0548139030d222e4b3827918222fa4032888b024217fc2e086190e5e3d860b88f2d17fe25a40ba80db177d3cb62d585a902d7022c0b549699f3605d40448bbe92cf16ac154493f8aee15ac036806f05163e4a48fc0b50eaf17bc3aac5c10c3206723a6c1911f091d2630286ed0c5d1d1e09080770e5717fc38185d68bf7066c08085d58c36174638285fa842b1cac10a85d10baa314c04285ab0b4e317c3aa81db185606fc1028749123e24c43a68747173e084c06e82a90192304413c837101ae02d42f785c10cba0a423aacc5f0e5608542e885ab0aee15ac2b1827104e6016c0ee81ad187a0aa4145820302722e7a395c72b0b521d5c3aa8c530b4e15d42b580bb033206540c88c7717d22ffc072893f18e63d14636841307d6259a448c70b0de5222e06f80e51f11221e0468f2c8e6307ac396c5cd0c611cae2d785a90b4e15d42b58199032a064463b8bff08ea10dc6398f450826126c4b442158b52169c2ba856b112608543958199032231dc5ff8475086e22446398f4508251cae396821517d216ac398872b0ba216a42bb856318be0aa413c888b02de007c01880eb03ba2f441398c2b04c6221a445cc1102e22ffc07281210bfe170430c872f81ae066a396c7310b56222c2d48893101a05ac7b042158b4e22642d5888b0e62314c10982150e561cb439785a9112616bc0ca81e317fe054c4068c11031206542d580db0552032413c828506e230f40f580d71f3b18c405a85cd0bed078e2d585a91f39076e0ed802103c53e860458f9c9f3f06ac0f54f9d81e205ba4b9c7030bdd24fe5ff8c111f363e5c04185ab0b52169c21b8973127e084c0ac860d0b8a17c406b80b49f3705c40b9817517a22efc7ccc05501513e5e2d485a707020df47cacc6d1e8a31ca7c9c5ab01860aa27c8c5ab1f1f02ec1544f8d80de226e0d681f68ba317445cf806b1f1917462e8850109fa317c44d8203040a30f46158c7580de06b40fc45d18b5225d42d3898b18ea254c7c78b9f131a13ec4c484a70b123e4436f85d10e1a16f423a897f084e25b27c8c31909ad3e3e3b18f8d9e3616b42b9856300a2014c2684c758b4e3e3463a898a9f1b15ac2b185a49f17008c01a81d898eb31d44a9898d09f626242c484a71f161c342e886df062e135a7c5c5af0b7a11cc24b897e9f133e145ff4f8781ba090a7c2c5ab0b523e0e045816e9ec3054c5ff45d5930e25dc2ea85a912e215ac2b184751ec225aa2eac5d518ed257e4af86649f0306cc0da857e9eff04c4145464d8e0e19327bdc5871ef53df62c782f507dd3dee12782729ef316647bbc5810b493dd679880369ee7043c7b146578e16195a7b1c58104a209ca7acc111030d26162c283a9084611b408883d692bf1c2c32549418b0a094408b8272912f0e8c1e1475b83d209f237bc6f70abd1d6630986a78e021a9a35fc6bf0e1618422eac977130e16047b189850baa25c423f847d0eb61d647ab45d5930e160423983a71ede207c44b894102a63d6c21d892d0d7e175435181990ba60aa4122859904e6169407e841508560f0c4af48979eb2225a7b8c5d50d7e10e244bc43507be261c4c281990546124c1c6838909fe260449c85ab0b021d644a6889703fa0bd40f48eb91d4214ec1468983125a148c28c82511e6a12e4139805b03b93dbe2348f6d8862127a7b5c6c50d9a19aa7b4c6a31ecf1c2c35f4f6587de0ca435984390ba21b027b1c96b0b2e3d8621285a49ebf0fbc7aec6a30d5f1c2c3574f5b8492054c1d385d388761b142e9866b05313d661c887590eb6066406482411309193e380864e9eaf09040644f558aa216da7a9c46f013e06227a8c5730aca3c0a7a7c46b0a620b741b24f4d8a4e118419e83649e97105c7a4c3a107813d1e00f803305cd06be0d782a09e1f0aec7874f45811a0e1c15d834a854316ac1504f43817602f42474f41871a065c202848a9e7f1a0479ec6ed0c093cee03883871e730c2479bc4e109d615fa79ac25104e13cce06080c5006d3cc60d781b10afd102e2cd840b00e20e1c1844f2f80e20e1c1834f2d87120d2a795c39101913ca607783ba9e4f119c1b54f258ada15e42064f2386e60e6a790c46706dd3c7e28585050b2a169278ec06b1e37037403f4f1980d601fa78bc3971e2b19ec789c7030d313c4608481cb006d3c3e046838706851046208856f08153c362d7849e891b2e6421b8b9c8913123406384889e170ecc1da857d0ace09c4784c1d7039e00da783c5351e0b15d42b38f0388de16da368c7070da13c0623385b69dff0ca421f47098e161c2277ec0f902d13bee1d683af006d) (ReplayFast.packedGroup 6 0x68a3abc19117ea020c06980631fc231043ab8237204d2ec6069819117622fcc11b801304062fd25d8c0d300c603945e086650bfe18140b881750e061bb42eb862f176240ae0318201007e01da5d8c0d320562ec41018baf046e004a815c89b2056080c60c502d818e169c2a784ff0a9540ae06980c700c6169c0098077046e08ec00381ef09a6153c629502987d6298a7ffc0c70b4e0dec1bf8c6918ee3fae27a854e9f8f16a42d38fea842b031c05f806300e616a42d38c231e8a0d2c61082ab056a0fac10a82f69f2f134c0fc4747818e169c7ff45df9f3e3012009c0630bbe1b2431881eb0026001c3a345df80c6177c3038fc6870b0e147cb41f19f7207c27cdc0b51f36068a813c377016940960cd8bd4a04716ac808463f8d9218fa810c5550a9119de37f86768d0b19bc342501f8aaa152a7dbcfb70169406e2f880b49e2702d41ce8f130bdd3f860b8817511362ec278dcff303352fbe7f885e6978303940904b75810a085a5b7cf8501d606325b5c65b14f301cc3aac1e320020502332c06301a61d5232dc6651782196c4ccc06b009e3c6a32dc65b04f2406c5c18063054e2fd449f8beb040a080c0698bef17e206b414281f917a6134c27784e917f22ffc1c1899917fa0fac0938a5d8bfe1c0c4ecc61903452666031899907be049c30286ed0d020c6417d499981a6018c2d484930712068c5fd861d06320ac437f867f05f120fe350866f0bd917ae31f86c90bd519962d780fd0cca2fd441f818704c62fbc2d389990862226c5e188729137022444d49998b5e061c2d3880511062f0c44dc0db045a3f8241fc0fd0b5e158c2b585a70aea0f5c2d28b1d01fe061c441466581fa15dc2b182730b4e27d42d485a713b2158c2b585a5085210c44e7848908ea2ff231bc6f10c6d196e2d3865b0b56226c4cc89fd0cca2dac80885a70b5616bc2b185751782061c41f80ff14ba0f5c2168a7896d740045fa489b8b4e16ac32d89fd0ac615dc44d82708cb7169c32d8a3d0b4e158c2b585a5086228ca32dc65b11373e4c4b38191032a2fd45e9827b11362fc232dc5630aee09c432d8665a036158c2b585a7051a27d42d2843113c5196e2c6824b2036169c80f82990cca199c38587010c96196c132827d037e07a45b58b7116ee13ec5bd4b6b8b4e2dbc5b5850116e92dbe27f84fd16dd407e2d389f50b1a092c80d85a7053227cc33387010cb609f40f484ff13dd17de2fb80b4a03b2f740f18bf48d4b1c1c352501b8b4e24642d385630ad616942188906a0330924133501784920a6280ac0671f3e2fca809c24904c940460c882a883c7063c0f1500f811616a42d580eb02fa05b2806c24b0531402e5f9850f17f540262468b82a00f039409450058722123a7f5c38106fa3faa801c0d90d054006075874c9fff13a42a74f99817602fc7cc4bc397863ffc5d18173174d3ffe0bc817517812f0e5e18beb02ee2ea27f4c2491fd11c8610c80b50e4218ea31cc7030c713ff62d485a7189a3d146244ffb835613540f94ff980ce3e7c0f884d518913fde05a8fb91f3d3fd637f862c9fe718747f8c6ff0bb53fbe2d485a717323d145cb4fed810a30b27f5cc371e8a30ca094c065016a3eec0944fe984ca257c14c4fe78e1619927f2c0c70551179638285e49fc712fc448c55f11221b3a7f0c05701513f7e382863a9f733ee43164fcf80ce3f3a7e6c38d1f993f760ba80b5012e3ede2f787030bc51a0e044804d0151173e1bf838318cd173634280b50b9e17e22e0c62b0c6217042e685d70d063eda2e4c5c91fb717cc05a4fb79f6e01ea7ecc6ff0cfd3f5e31886c90d053f56033806918653f4e2e085ef01693f461c484929f9f06ac0f64fcd8b52101424941e38116078a7e5cf4518d1172e03285ca9f93037c072874d17e53f1e03b8fc5800a04827e1c0e50b953f0603281209f7f3eec05a45cb8b9602d27dec6ff0c053eee3018fb98dfe17ca2e5c5cb0be93ede00482f898bf020c0428bf2925f14ec4974c1d8e0617fa608c065123d2f46032803f01a625ce03b80b512e6175a307c6ed0c1d085660e8b89062a3082000cfad00de000404482150b5616a42d38bd118220aa411f80c7033206440fb8c7717fe00d41a58c73086e23fa608cfad18220a145f4827900ca317c09085ff0b823ed630c80d703453e260b8819a98bf037c072874d17fd2f465e88fad18be01bc61580011f1208147d78b9e9f673d8430c4fad97a230ac0008f89187a3eb41008b9f1f6301ac7d7c04d00fd3eb65e88c2b187a0694033800101123e242d58c53010a08dc7d68faf055209e40f5862d0dfe24fc2f980c906e202d27d7cc53046e02140338199032a31dc5f48f97016a17cc2e4862d1f3e09ec62f4fad81ae30422e5c5cb0c0a04825e8c001045a08525dfc1f704f20482445c7030c55000644580bf0001222e5df8c11019e0204629888b0002030c0cc8195032231dc5f48bff02ea03940328f970eae02d411b8c3d03ee09e43aac1210b8b1d542ff4001842a30445df82210b560aa413c800102e205d47968bfe8003033c040819b0c32186c2e085c50bfe179404a8001000a010c01d812117a22e7c09c8be8911716b410a823518a62efc60880cf01023e240138031035a1d3461e8bff00ce08dc0ba8fa7177e085460880310e9a2ffc0ba8c530b5a08d40d68c3d046e)) (q (ReplayFast.packedGroup 6 0xe14041806318a630b411d80d50b9218b411d81510b560aa413c8ff904063102302c43701aa055463983850106054403185ab189a08e405a85f30dfe180c3168605055209e43064605847205442d58c37055209e40318f9f040631620aac5a90b4e0554302808d1e8a0e2c1a3834b18d20d3415582b518ca0c541ba80d50b4e153c26983991e2a2eda302c1550f0a31442d3854f09a6055463881510b560aa43028bbb148b0dcc03182b114892eee2738c68976f018c522c31905f11e160aa838f18d231442d5815105520c640aa8c7105620dcc03185a70c0a0be4398c4d32041181613c8c7106e6035404180630cfe1a0437f86ed0be6181405a8237187618361428bc1042905562d3860d0a9605540a885af0b5618ec24d87848c7724fc7ab460d82aa183421b80830b5e15ac2d58575071e0e2c6338731082608541f5849b14c5183621b81510b52169c306854b189a02341a580291ead18361c58c4c82ab054c0aa863b0c1a2f9c0a885ab055209e43328c0e8c1b16b42d38a45011a16a41c583470b5e0d2c15a836f005205443064a45886e18ec0aa815302a216ac10a82a904f21994606463b82a216ac036863b05520a1461d8c5d040605442d582a904f2018c2d380d5176e29146384bb781060dcc62882371fed18ee0368151086e020c2d3863b0e622916046838b0e8f0324120854a8e630ddc398463b886e18ea398c15100c616ac06a82a918b209e41428c37046e1c1e0d582030e6202d231dc06d02a216bc2d485ad0b4e3134046838b068e0d2c15a836f0c1b036c064415181aa1c1c0c880c70b52169c522815117f23d147f5903882a306640a8819118be1d1c3068195000208e46028bdb1f9218ec30581588c771c1c3068747148a000411c8c0518823ff45e781510322317c05d80bf00c605c45e48175175e226c02a8c15015600fc102834d00ee175c38186890a7e0cba306c7470e0e29145e781510322317c03185a90b4e02d42f887050c1a1a2c0ca80010c76056400a80e517c22f6c7a28bcc8c77064462f8063016a17c4382868b02a216a42d3863b176e3d145dd801501ca2f3681a8be49777169c2d48bb71e8a18ec0c88c5f00c602d42f986ff0c0617c4382868b02a22eec5ea8c0d206a048c1ef8bcc9777169c2d48f4502e2064462f8063016a17cc37f86030be21c1434585ef0e06175c0a8817517b240f41ef8bcd206a31645dd889b17ba308a5e6c0c701860aac1834bb782e229140c88c5f18122f8462a8175176e226c5ee8c208c7705c40c88c5f180a2f6c6208175175e226c5ee8c14843717e405a421597ce10dc5f24151833229140c8870718be018c5ef8bcf0e8e000411c80b50bde1c0c30c8151042a066c607421582a21c1c5228bdf032206543a3800104722f3c62f85a90b4e10dc10a8f45181a30445f24215948a064462f8c0918222f820a8c1910e0e317c5228bcf00c62f7c3a38001047202d42f887050c7616a42d3817102a6054410d8c6882a3054c0b881910e0e317c5228bcf00c62f7c0ca8747000208e405a85f30dfe180c33f85f10e0a18ec2d485a7086e05447a28c0d17ca05cc0ba8bcd1776226c7cc8221042905460a88be108ea40f25e7c0c70b52169c5e7838518d23ffc6364bcf9fd60ddc634421b981e3d140b9817518e22f3c5de850f1f32088410d4bf78b52169c7ca4bdf9ffa10dc6284a458322317c031874706ea29145ff8bf317ee08e405a4a458b523e5c2d58bdf063229125efc199032a0dd43a3819118be018c0008bdf016a08e462280e517b52f7e8128c2b01ca2f7a812c19506ea1d1c0a88199188a40c27cbd041032a0dd43a3819118be018c7cb9025016a066417885a90ad6169c2ba8413207e0002812c1950322317c2f785f10e061c1430c860d02b203948124f97a08206541ba87470322317c0318155185602d40cc8c45818e02fc03185a90b4e000411c8bdb18a20fac21b903d189a18141a586ed05560ad434082f7062a3112615c5f30dfe180c2f787030c3206540cd8c2a97bf06541ba8707018e030c05f85a90b4e2f9c21b8be506963e5c15a8bdea083054c0a781990e8e00040ca82f10b5215ac2d38575082640c481fc23917b631441f5853f164940c60ca817106ea064462f8063016a17bc2f987030dfe175c3018c2b02ea2f6481e83eb18ba2ef444d8c2717bb08145e84bd980c62f745d2889b17b200fc10280769857018c8188bd5042f0fac09142158322317c10b821b034e30ac613850f04292fde1ba87470e0e064406380c3017e16a42d3903906963e5c15a8bf6979330140b98bc8a07b018c091503b804207e281cc191206f2dac805d00b17fd40d62878330a06705d40cd4f978be61bfc33f82ab006a018c18a8f9705f140c60cc8c0e9fdb3fc434e4feb8b4e3faa636cf4518e1173e2e78c6d06f631ca3a3c7470e0f06543834fcb86320e727cecfcb18e130f618c83968eaf3e740f647078e0e1d5c8178be88eaf1c1c0cc85bb17cd1c1e3ab8c3d0e0e3fb411b8c049fdb06445f58fed04f6301a383c203180d1bd638386f50abd3fb603185df0c621b243038bc09f8f1bfc3018bc0987b300c3abc06301a606643ab8c3b1f8e40bc61e8c2d1fda08e47cd502f818e407e2d3901e9763034c0d14757976209ec0cc80d318ba1d5c60c902b204f176c37f8bf58c3a) (ReplayFast.packedGroup 6 0x37c0188f2d02e20aa4142827900de018c2ff8665017a0dc40428fa7016a1a2c5ea4b2582422fec62f812100c62fac1b98f9a8b9303542e447cd8516408a2e4c1510aee15ac2d585c905521f340f1828a8f9b04845f885db846e2fca2e4c12102a2018c2bb856b0b560aa413c828b023e078c80e8bfb17e2021c2e485db01691a2e03185f30dfe180c5df46058c0a2fa22ffc5af0b5216ac2ff467f824240da332cbdb0cca3012302c50f17b517fe0458f2d02de009407580c901b606322f8cf610bad173603180870b9a2912090c0d5024107c637a86dc824305440f88121042f0dc42d4837506f20dcc7ca8bf7091e3fac5ec8c66824304840f8808302a216bc2d485ab055209e414285f1042e17fc00086050926123c1ef8c648c0b020c0318c510c0a08e47df45ff82a216a47f58c690926314c24745f18242020c03183190bfe407c00082391e25085e78a901f024307c40a885ab055209e41428121042e17c4000460580c62eea2f8c08300c617c411c80b50bde17cc38186ff0c32180c5e08bc48be3018c7ce8bdb1f8e187210bc063071e2f846048a5d178104860f881510b560aa414281210106018c18c8217000219fc30283890bfe08e405a85ef0be21c0c38286190d161f340d18c0c8f9b0ac481a45ff83e205442d582a9050a09e40318c0518822f6c0728bc10cca17fc0b881750e062ebc2eb889b00fa081460a46058c0a314233fc31905e2048404180630ad615d42398b25082608e405a85ef0be61c0c37f86190cfe1f341f58bc583462f523e6c5a90b4e1f3210bc31903e205442d582a9050a09e40318391042e303c62e8be701ca2f0433285ff02e205d43818bbd0bae226c03e8205184d085e0f881510b560aa414283910b5e126c090808300c616a42d38b25042e02d45d28213167d2e962d485ab14d5085e1c581f102a216ac154828500c617cc37f8603174a2f940728216974b17cc37f867f0be21c14345831903e205442d582a9050a02f4060806f0242020c03185a70562291417b832b09a60fac1a683510a9240ec5d2823f01592c962ba856b05e2104c2d7849b0b522f6c1f58b208f9b2c9429d82fa8bbf018c03e41f182a207c42edc37106ea31147ca41f183e2054409085af0b52311424d87cd0c762d022e4c5ef0be61c0c37f85d70c5a018c2ef41f183e21724000856b0aee16ac0a882a90516048404180630b5e16a42d385db1866300c7e6849b167e068c29f8fa28bbf080c03b800703d5176e11d808300c602d42f986ff0c5a176c0a885ab055209e40318c070406177a2edc08300c608ec7cd41f18ad617242b982f109f2000409081f10bb60e2461b82b1178a08e46164bc58b920004090808300c602d42f887050d1631ca2edc5af0b52169c24d8b3f0a762cf20f8c1510b560aa413c808300c608ec26a80b503e217bc10182010e06301c60c86191fc2066a0f8c1f1016917261c885af09360e3c09085a90b9230cc7dd8c548b930c642d78391093615ac2bb85ab02a20aa4145812100c616a42e48c3b1806068c098861d16421bfc1f085db187201e409d803d178919ee11b8f9e8b9316bc1c8849b0716048404185a90b9208dc398867b18b23eee10188f68cf7291433d87030c323e760d18c048e63169c3984f998cfa3e5e382868a868f02341a34f958b52169c1bb83731f393c562dd800098e740d46164c6d86ea0e720aac06302a9048606a812098cb127c1fb8c4917c208e48034c5382a215ac2d585751fd60aa41428427081d31162d4848f092616bc2bb856b0b560aa424f83f9051530f605a8fbb0245308e05a85ef0be61c0c37f85d70cfe055603c800905ed04862d4815502a204842478c23092530ae14282a8984716bc610c427093d2f262d485a7069702341a547859e2a0e7234cc9130a76245a090c1510b5605541c68121055209e41c8800106e2020c0318785050a312434c8be08f0b05541c681210b56054462a82a904f20e4400083710106018c619823b040602d47dc8ff88d3308e47e1412186e2020c0aa83910002048411c85c882430dc405e80c102a2018c2d58785055209e41428c0517b60394332812102e205d45e485ff175e015438180ab0d320d3461e478582aa0e44000838906e2020c0318c4d185a08ec3c24bdf80de03225eec31f072d2f6604685a90b4e0d2c15a8029068e16b406480db1e412f3e813807c8f0b02d42f986ff0cfe1e125e6c5af0b520e342498385091d1e1626a8a448e0f0e4480f438587ee127a0aac5a90b4e05541c287071e8a31a43c280d50c0b31dc11c83830106054403185ab016a17cc37f86030c0a30ec1548279050a2eee5e08be68c0b08e41c186048f0b0e14628470781aa05541c28c7718e20dfc041815100c616ac62882390e0e30ec1548279050a3f0c10a470782aa0e1463b8c5104721816041815100c616ac15482790e0e31722e4c063016a17bc38186991f950e1606a8155070a020c2e480010472018c05a85f30dfe19fc2f787030d32186430285a70b523d143c281a31811299e13c82a88f0b018c18c808d0b52169c23a82f7072e0aac1a683488b93169c2d486051e8a05541c2808302a215ac2d58575000217245ef82a901aa09e41428bdb0826301407283eb0cca04a40a9853f14cd183605a85ef0e061a641cd45c98b4e16a43028f4502aa))) (q (q (ReplayFast.packedGroup 6 0x19c432a46498ce2192230bc6710c2d1b1636686c48d6b1b3435a46ab8d9a1aaa34ac6cd0d29185636686148dc71bc437346e18de21b82349c6f10d251a1e37886868dab1bc436a45c78e16171a36dc70b0dc51b2e38586da8cdf19bc36546a18cde1a8233cc66f0cf11b2636486ee8d7b1bb435e46638dda198a30fc6ed0c3d170e38285c28ceb1c1433a46258e0a18922afc6fd0abd1be637d855e8de71be42af45c78de6157a00cc5c70031170e2e180188b7f16fc00c468381a6018c341467b80ce19ea592c0e51f812b5602f8f18868702341a140b1811202c2056c089015909d62c3827483ef01bc0fb4345811a0d121a4c08d0691146e2d3851a83f701bc0fd41f980de07e20fec06f03f90f5e2c283d688ab16a422a451f8b4e147a22bc5a908ad11662d4845888a716a4229430980e20c2209bc06d026d02ae04480aa8153022405440af811202ba268c58309a10f762c283dc87b316141ec43d58b0a0f521edc58507b514762d3851c8a43169c29045198b4e1462139c58704e509de2c3827684e3161c1384a7981163bf20b4c08b02d1059e045816682db022c0b6445b8b52116a185c07106150c36038830c860f01c418340b5864e02d2515c07d1fdd28862c38f3493fb0aec79748b580fa2e7a435c07d173921a603e8b9a90af01f45cc485180fa2e5a41dc07d172920de03e8b928f9b01f45c7474f80fa2e2a3a3c07d17111c6e03e8b848e2b01f45c0471380fa2dfa383c07d16f91a3603e8b828d073c6c03b41578106038c0b981568c8b0c8c5e74631896e00da315c5270b6d188632886058de219122fcc6310d9218840d145a58a6216da187c30f02ea05cc697430f9ac605dc6e342158a6a0d92109c1751ca50546038830e802709ec00940b58aee15ac05a81e30f9902d605a8151042608542d582a9032a16a42d38a2b0b4a01342facf931f2201fa2d2c07d17022e4c13d8b8a842b054432d85ab016a0aa40ca819900fa16bc2b1856b0b4e402410a84371876317413d89fd02a620dc0c3813f0b4a28f2109c1510cb616ac05a82a9033216bc2d485a70312084c2fa886b178604fc24c8b3e8beb16ac1548199032a169c10a843718763174346827b106d084e03e90090e9d05462d580b505520664109862b0e0e0542109c0b50b560aa40ca82130bf206642d785a90ad615d43418187027e103438380010c0a17d42878c2d1882313c13d83e314411c1e2d5902f05511a0e2d582a9032a084c0638f910b52169c44d8683047e152c00086050a1e30b46208c1504f607fc45a462b886e40bc2fa45f98b5602d415485f9205e05422fcc0b50b5e06242fc85ab0552066406385a70e0e143c7d6854b093608fc31547078e2a3012346cc0f02ea2ef2315c5a9174a08444b745f98b560aa40cc81950b5e16b41948215086e303c61d8c5d177a09ec0ba836b1065084e03e8b8117262e2c13d874682df0ca442d40b582de15ac2bb828b042602d42d781890b4e04e45e18883027a3de2109c93f01ba3eba05ac56b0aee0a2c0ca85af0b5215cc2d68189016a3f3438384f9000205442878c2d180a2ebc624817509aa21a4194836b10ad02d62d7818902de15ac2bb828b0b5a02d45d3836b09360d442fc8852816b16bc0c4816f0ad615dc14585a9016a084c3158c0e842716bc0c485a9042618ae21b871b0bf304e45e142138182169c62885f50e262ef205ac16f01ba15ac2bb828b032a24fc04380c906e2084c6018c0f180a2ea40338237086e143c7d6838f0c56302405a8351056217e419585f38cde1a32109c16f0ad615dc1458195127e17cc2b585770516065449f816f01ba03242d78189010e16a42d587150a1e3eb41c7862b1faa04e45e1883b04263e9a38ac5af0b5216b45d7817506d60d4442845f381ba021c21b8c3b18a22ef4033823702ea033c7d3416f80fa2e2c033856b0aee0a2c0ca893f04f2021c5c782370e8e1c5404480db0be60324000837102de2f340908b97016a3ee47fd416f80fa40240b7471580fa2e145c185af0b5a169c0c48b7d02ea0dac1a888588e27152c0ba823f0e2a1c4a3a7c07d170a196c2d785a90b4e06245be817510d51d1e03e8b8b171e08dc28785f3173d17d62fa8c508e6300cc176468b80a23c7233fc555048518b606e8fb08be7021c033807d02420dcc05a85f30dfe18b439881f303562e3a332c5a709d2408231dc1ad03b918ae06b80d11751180e035805100fd17fe1c684f88beb143c63b45ef8bea02d22edc17510b117261f58ad4870b009c010807e842f3edc04c420f870a124a0b7c5af0b52169c24d8b3e82a3402c32d412180fa035c5c2407d841e035403e81510b560aa41428279011a16a40908f2d02de1a2c2ff817101be0e2c3328239000104860a8820f01aa01f42d582a9050a09e403785a70b523d14046812116d6018c5fc8c5f17e62f4c10b83190b9202d411c821317fe2eec3a345c980c617bc2f987030dfe175c3018fc500f101f610785a70b523d14090815100c615dc2b585ab055209e4145811f03c640745f88bf904060c6403e85d70e0618ac2ed9014841f03542e481510b560aa41428b2514f216ac0a8812116d6169c33f8bf30426083c5dd854b0c7608fc3a74bbb97a616bc2b585ab0aea0e441c78bfd0826126c8148bf8964b1724592868b8b5216ac045815102de) (ReplayFast.packedGroup 6 0x354c0c281790e2108361068e3b038b07fc0e2420d9c4638ec13d820c812b025406e80db191a331c0ba80dd198e02f411b808500ce09040cd86191fa60de41ba8d171a1a139c2a6415794ce19ea04ac2370356021403380950c7e32a4036819519f6331c0ab81ff19aa17ac64681750336021430d86191fbe0c3c7e945eb8112226c06481711f49055e04a8cc7046e18fc654819500da055c64681750bd630d466a801d1701055e11b81ab010a019c0448c35019217e40ab463f846e06ac042806719f6300c3008f3d1fbe17bc187c2190442090c2aa83791a2d025631f830f15aa04e411b85eb0d1608dc04280671c92374c0218fa9012a088412185551d32066c1bc8fa2845f01ac0288139170206140648815045e090c29185450a392b560478bea861f08dc0428067061e17ac5c98199178237cc6fe8e1715aa3854023835506ee1bf25e0c68b1c923a042e28c0297270c3c0358b93172f007478c4b93846e021403380c906e23f4c30c8c11033637ca5c0c71118aa0612381cdfd0e063a02187c08f061e238e0278f188d0736a46018de48c7f1a0c31f8b8111c636325c0c63f1ac606540358beb186a04e40c287108c7f0654035823703560214033808901920dc431f8c370c522f042f7463f80d6065404480c906e2013411b81ab010a019c31485f702e218fc61a8219044202b42378b97030d1a0e3418d8d1732238e0ff868b1ae11a0e471868317262f8c5f28e1118a22e025c9cc37011201ac11b8085182206645c98ee318e231bc0ff8c511d2d30de6058c0d1cbe31440ff8e48982308dc042806701920dc47ed8fbd18063e9c72f4683846e06ac033817102ae226c31482210332086431e8fbd0d0638445c0c1ff1bf91a0e0728c030d05238e044806b046e021403388e3182237cc61a891f03322e02608c08900d6304261ac237010a019c7d34c11846e021403387031cbe3e9c0cc8ee317270ddc60848e3846e06ac042806702e2055c31482210332086431e8fdf1f7a406c4718b8186ee385a471c0e50e061a0e0918e5f1dc60f8c0b98ee1027e3792314c06b010a022480180c90bf308841b887208427198c314420d8bf219ea0e2c68b1c55055e0b890030152331c02a81731931053e7188e9d18ba338c0a78d7d1ca6084c066803b00c6020c341819b1d46187430d861f040a3fc42f28fab1ce201e404a8097072a17bc106815703890b2611c8fda838b377402d831f17023ab20a7cc5d19c630dc61a80db029e0714738821d9136015c62741c5840a3a8a0a7c0db18ba338c7188c371d3a30d4729814f0d0600fc020803d1ce23ab46ee889b04662e4a0a7c0d301b6018c041817102e6226c6ee8e7100aa069c01f80a9015601dc11085d70bb218e4312821d038a054c0a785bf046230dc61a85b708d611841b088e305923ab262ece9d1c6218b46be8e5302ea31743458e7098bb033c6294c59854a0322117c22f0a3e15ec0d884ab04e6077a62ac02d0e221cf408781d903be08bc5fd4c53808a088c5c24c51809a037444d8c4f845a090c056852d1e0531260cc8f2a988b15342a58c3b8962147a61cc2ad05ed30ce2a280c8985b14b42db4c278a5208d260ac0e9026d303e0ce80970bca186a080c04904c60402604c70b05d5301e01d81750d05301609d8ecc980709ec5924bff872215325fec289050615fa5fdc4ab0a3d2fe604180670072015402b805900ee378473d8ec70bb2038c0d282630ba218942e181050592071a5fbc5fd0bcd2fce291851e97e33fb41cb46459a5e04ec3228d9e97d704e41874be986463c6c2ef4be7871a0c1a5cdcb9b0cf517ae11185ea97c3092414b4bdd86aa025a5edc46b07ad2f5601d80768e93048c3a481f296fb08845be4bd385660fdc1834bcf85660b9a5e2c03505d12f0630f8f88977f16042db4bbd87d604925ddc3bf02052ede0d781d8975f05c408e4ba984f20a541544ba788d616da5d2c38f173f0acc1844b9d855a0be25cdc62f0cc60a3a5cccd8d0e06350a5cbc139172b397c6f9870384f61c0a5c9c1830b6d2e3e26782ea8d6b1ad437c4b8b9e3601e25c4cc1d16492e167d480949707187c0ce4b8186460c6475d8eb307a2133c5bfc2b305d52df631f821896d705cc01e86828bd701140d380950bd608623abc221200602b423781868e5708cc2db470b85720adc2bf423380ae08cc1b180ac8e0b01dc3958b248c4f069c13182190386189c31e47038cf618bc79e8b248e033f5c17c464580c6191210bc081042d1bfe03387568dfb033c7ee46fb80e23ce22e6c37b0b99170603485c08817102c20646f785763cea378c1131e211bbe06a8bdc8ddb0ddc1ce407f80e201fa373c375176d1b7e03e9008891b01f4246407b80c601ea03bc06300ed01e6031807883d7019c0f540998102026210ec08504390866042821882b3020c0ac415b8106056a17cc06905f102560408094865b021c19642f780d20bda17ec06905f90bee03482fa83df019c0f741f380ce07ca0f6c06703d9048e0328122824b0194092412780ca049a195c08706550cbe043832e812f020404b409b8102026a10fc085043d0cc604383308da71c0437b46cd8e021b7a359c7010d651aee38086d280331bfc00c46898dfe1aea330c6ff0cc1189e37f86268bfb1bfc2fe45bf8e0616fa338c7030d1119b6338866c8cab)) (q (ReplayFast.packedGroup 6 0x331c3fe8581058e046c177875d0a6a1e9c3da83d305ba1fac2db87cf8b4e1fe42528beb0f8b12f435d86e48f4f046c177875d0a6a1e6439ccbf90ffa160439c87cf0edb16a42db47398106021c65c8be685df1e6466380fd058e046c17787b50fba1ff41138f4b078e1f141d18d630f9d0bbe16380fd05ba1fac17781170ed91c7e0408085045206f439c42ef810202140e082290c86193c35d826b0ab6130a08dccc70f4e0bbc1e982c70ffa1604043808106ae1a3c34b86db0c2e19246d182db0fd62fac3fc85a702361d7429485b6823703f40418081010a05ec114871f0382046a6d1ccc700ba17ec174411b82361db22fdc7fd0a021fea177c7a7198e01741638799010e02043da82e7056a0d5c04180870d221a3c3538f671e962f9c3e287cf0bf61f72172c2e500460bba663ccc70fb9367e02c835b1b3b0ad41734d538caa0992663c7fd0f32331c3da8bf90b02021c0418cb917ce1f3c2d48d530b6d35f62bd84d0844f089c3544d638b2e0ec423d85fb08120ce419a83089aa71e6466387b517f2021c0418cb917ce1f3c0408d530f4e0b2c1ab86910d4e3d2c3e2847b092d354e29687fa97f31ff43ee8bf908ce1b043d386a70596345e7a587c519e3165c7bb4cc7998e11943ee4cc787ae304465cc6c3044f089c3fd4c9988be0eac1eb4c7784a20a82220c475088131ce1d583da98e30b741ed4c6f826231a62cf841298cf0ea41ec4c6587520f5a320c6db0c81317616e84d098af257c80c4c55882a125a628c4ab0a31313e230833d08a531362318c369897167c0988423081930de0b084549823020c043839f0756304261ac4af095a00da616c3ab08a5304621f87ce981b10b424b4c0b82220f5a603c6050cd1301607f817a97f719241144bf98106021c22e84650f9e2f9c3da4bef84920a725f5c087010a2faa113c227047e1d725f5c4a50a29089e04280810c0a089a5f4c5a70b6d2f9e1d1843e97cb021c1bf8fd297c7007c0ec4bc188de3d4c064808903112ee6230845897330acc18341f183e213625cac05901552e4e1a3834b056a3c825c0c5e50cf901ee17c85f100f52df660e85e296d712c428c4ad588d20632533c041062a0be440ac5f100f11d5e6d184d51b391cae3958cc7019a358a395c0d3019e3232388c04d01551c0e24283b108a51a0e0c780f102cd19162268a788c7f02f42a684b10a9518e661682428c6303dc12881668c530374313c0531e3117ee1d8845d08f6114a1cac2b3080a2f9a15fc52517f508be0b3816b01f2114a10fc4b90c61066e1bb83751ded053e23685b682030afc15e857e8093119c1b24039809200e406b8e58812b1c2c17340498072035401c804901ae388a024c039029e087c0248095033604e408040498092087e06b80d11ac50126024809483871b0421c40498092066e06b8c368093032c05980d7009a30346058dc71cbe314472480490eae189a080c0d71729025606b8cc6807300e40a780950202378471a8ec30406070c6c3803b00ee175c60e8c031c1a066c72c8be91809070e0cd81011bc23b0c1018c4d1896036c0e181831cb23c6c81580771cf601043958ec6833738d40b881c30336361a0e1c1011bc23b0c1018e35189a312c06d8bf9113602a40558e7b044208c40d2803f2056175c2ec8c1d0c4a300c0e18e0d04c203a45d3811c820338d4761820316d6396204ac039029e33c40808cf1043e02520cdc1751cb1025671a8d871d86037472c8175033618742fe8fbd180638340ca8139045e378404a8e7a843f33c47618e35189a312c6288e7b043e04e46f08e5901c6012413181730bf5087e7618e0d1806307430c81a31cb10876127827082033b0c0ff868b1cf5025607181008073053c04a8039043a354c1ca803b046e06ac03b85d7111618e433d821f04f20a5471d827b0c7e37b210ec039043a0e561018e3a843b00e471d80db011208742eb8619205638ac44d8f891c45087611b808500ce222c7e9867b06e209ec30d8dec807308dc033821d0072080c1ca8d8c861f0de41ba8ee5061e3b621cac085072a17bc30f90331cbd0e5601d8e5f02ea066c30e8ff100f20e54607415786f2368a01cc21d007202ec3148157007600f43228d62841b0ddc7e94157835608dc106821f052a01dc2eb888b02ad00e60d58237041a0864110821f052a00e42eb888b0cf609e4314863f832a0aa2314c2371732301c314403980fa01dc31f8039008200ec01e8d95177234bc267824303ba155c01a82eb07a616da31fd02b00ee00ec6b8421d843a177430f863f0402080c7408e5f1f12226a31fc08901b608dc0338085043a175c7e983710c3606ac31c82190442177430f8c1d0c5218fc5b586828c7f036c02a8f89015118a66f980131cbd186e03681950191087606d807d2056186c1018c57043a3a0230dd02b01b601f403b80390c36226c11680ad048611bc29685b70b0e160c0ed461b811208dc0d5808500ce1c0c724806d032a032461a837102e217dc5be80a88bf300ec18f835500f217ae5f78096861f139c18442f38bc21a841ce420d846e0214033863d1fbe3fc47fa901b00ee177c7e78371008200ec17984d31b2a2e7c6ce41c58a4e147a04ac14f012a32e471d81c5041a37b40ca80dd00d608dc0d580671c4604e46da830f186a05c40bc86291aa50c3e6da8e230112) (q (ReplayFast.packedGroup 6 0x5e46074bf78086033c5fb4baf8af20f6a337ccc306223312061c66f018601c40358cf9171f0c4467b466f863e0c6406180711d9d11e623c866f0c111f260698e208dff1ab432a826c81873184038806b01860f4464b83191bc5030e37f87c9018631842398319093601ac0368ca307d61f0421487e48f9301c46f1806b00e233e45c78e5c818701ac41b8baf18c21bfc0388029003616d41e682e708ce11841ac80c31db60c6476c87c91c713b6e03588370b6a00a400d83cd05ce2ebc23080c306b2119c67d8cb70f9310dc3e44e2181ca3882630c07120da0c641918eda97230c7c63046ffa0ea0c645c841ab83561bfa837cf9d09892e468379071172241d41918071063e41cc7774fcf846e3f3a83acb9120e241bc038806b20ea343c18e90731a0541d603583170622341c839c49f0052006c1e9846705cd41b6038806b19f20c5c67e50458a5e16da5d7c029003616142c182ea97232ebc0358cff20e22ebc822806b092a0c442168837172241b467b505d816a215a822d073175f01f483880710052006c83a8495085a418c175905d0b0616da5c7c02900360bac25d80d300e201bc01283191d422e3c73f9045007e069481585d90bba189430f81c7033a09845d750798632397283bc3191cc541d603883191db941ce038806b19f141c61e287e4a0df41bc0388de2a0df0c648374e2182ea3882837c06b192d41b682e85b6a0d715e42b6840ea0d3142c28484a909a11bf604186fca0cf11ac6324b8f8052006c5c7506580da01ac07e81409c43020401d80970bce178c7f88fbd1fa601dc0f38fc097ef05e45fb4d519aa238840bb8d609aa305e40b98d5098e311ac6384f5d818a00a47ae506185620caa061c0c3004a3c0c0b44c93823a0502648d061192631e40ba8c90a0c3418463f8177195d41860bc817318f93df60e084c497ef025c5fb81029ebb14b4291834480f7418c67c4017802e001c03d43c5a0b210bc1e285010fc10f1683080fd20b210543c987b30faa1f8421482cf09fe1f043ed83a11efa3d741e2506386320c7c767506180da01ac0a0505f88c23b0a5c0cb81012d4176014801b09960baa82dc5330b6d411e2cc9046a0b301b4035814894cf0ab453350578f26105c3e04d539aa61faa82ac67505a5414e3bd87db03d21cda828c2f5194d413e23185b6a09b3cac80c504b847e0762824c53303a635f66be8270a08f01bc036824f05154116038806b19f2080473f504385ea0b3c75546b58b1e1ad47be41558bba1a0418c81548b83167c08041ed8b8207b2820c463031940fe156831305ed40ee11d81eca0733ccc1845037871e0c2281ac4ef18e918f61ad8219856a0d0a00cc0450472069c11180190c7a0862818c44d1f0540be7c081f682b710dc0ad5029817202dc15a805d006d1c0e23083350e05409e171805b09a140960c48ad501d63e0a361c6e30d85408e036806b0285408603781f9005a032280ec4a5094e2bba80ac5ab0b6d402e1d490098b3e15fa803c2cf1fff129425e4ffd88d2126a7fdc2cd09793fe62da8ff78312061c02a80ac9fdf1a5436b4feb8956146a7f1c59f08111f163e285109fc31b6c2884731803e1cc27eec059016130ee0468c3a9faf3a6c751850f1d513f5625284bf1aa7354c36c4fcd811214cc0e982349f9710bc7bb4fc9847230f27dbc4671f6d3f1e73e8dfb04f639b27e2c1bd09893efe0f481f09a830d441a78d409f7710946784fb988623dda7a9c4671ea53ede04680890a4e0daa7d8c6f91f5f1aac1e04fad87863e9e35586f89f4b14ac2db4dc18a3e1484291854c9b5f37046d781751a513a7674e86529ea714b47a94f9f897e3e7636a86509f33091c1334d7181260ca46b84f9588ca107c6324f939b7a05d46914f53811a02241b54f3b837a3ce625284be9e6b08442894f2f865210e278ac08d0116117c78a4f2d8786099c795c6550d593c561d584589e2302fc1544efd88e610ea77bc4df0afd3b360de87ea9d8f02dc1214ec38b0e16da74ec6ab07853a661d884589cf70224045846903113966044808b030935960bb8d649c93165c2148f7691cf016405648d791ce235c16688c69c770dec15882fd1f320cc271ac0e5187938be1a2834b08c21ce2715c08706fa3f4a1a9ce3106a638ba711c31f1da5385e1c7830c986f0ec461b4e11894a130a706c351069e34aa6f9c6a70dc9205640a82f69bdb00ec1a880969bcb0c6417d415786e6055a005c37f0a1e08e40688351012e178c338832d00162f925ddc04b17753786293851a9bbb03840728d1e9ba732b42878ca8987b019461e4dc780be00da6dac4b31b5316742bf4da3817a152a6b1c4d10a6214cc0584d17817a331e1c281f89973063c078813698230fdc5fcc38d0619089e1c382268ffb3efc09347fb81b602b23fcc465093d1fae25184be8fbb1b2c36747cf89463f8a3dac10f04e51e9e08b82728f3311942db475d88ca0f5239cc3b108a91c7e075816682371ff43ee8431023517ee1d583d485df148c2db422785760c2208dc7dd0236089c3ae411b8f320bbc08d87fd0b0217ec3f585330b6e1ce42ba83d50f6917ee3cc82ef0ffa16043d385b70a5e1fea113c79905de046c3fe85fb0fd61c7c3da82cf044e345a38fc3d518221b0c302871e8f4f046c3cc85750f9e0f5416787b485df11945fc87b48237) (ReplayFast.packedGroup 6 0x8fc048895501fe16ac193827f21e2024c151910503820b4434b835708ba1a44519864f21dd44165b890e116b143c62d5898b12f6438622e8bbe84ff2ba413f8af69aff0e841e1495593ea278c13fc58121b502460b8823f0122160c8388345017a0e2c05784fb0a020a8c80a81fd08ba2bb44bf8093146e2d8c485853b03d235fa048d10501fe08fc193809104fe117422582a1048a095c4aa809321c22d7451790f104ce19443719107221713fc5ab50f1851a240a4aacae521e2070432886d51c2222561678a8a84ff4414048832701fe16ac13f809321c22efc29fc49b16b909fe2d5827f094a07041518bbf142e0e961238f9f04d509fe2d58bbf15e5024611f910501fe2554048845d08960a84122825712ee24dc13f82670ca21b546b281bf112909fe1468894812308fc882832712aa03fc2d5910b094a0b4434b808101220a8c5df893b048e163488682670ca2192c37186570b8e144413f83a1074a0de429f8c3ca21b0a3444e510b8b562efc4c351098b02405234bc0ff06ae1a4434b86a70c2e0f1c602839f029a11524aac95b0b02436c4aa50e183820b448705105a20a160c80a850108ba279a838c035004641c2883c4a70a761442882c23f064e441422e89df13661294168892b21ff024c87f5105847e16ac1938bbf13da26ec49982d101260d5c34886bb1aca440e0de88aea203024c1ab50ff86ae1a4435d84bca1fb217c5df845d10b943ee58e8581202a117458550f9938e160480a845d137d43de4068d64905316ac4188bbf08ba20a287ac65504d543ce0df81c1112943c65098955038243be123826aa1db07046b250eb8d2a0d5a838c2c3056a41c2874c2e709a1439e7ce826aa1cb1b5c36c86550d5609ac2ae83c6a1c71aac1e450e19aca3fbc1ab50dfa1b62d9a86ecc550791373607f88769b7736ec6e681751a69436e22e9014a1b306fc3f550d785a23d2286ac2bb070e0d123b6c1610ed9434e150819102d11afe35f8be6a1a3165427c50cd856a4332867c6e50d763ffa866c42f07a9432e7b5829ca1932cbc20b8ab4a18f16ec21c50c58a762d12861c02303bd43061d98036a17f119c5df4425884a42f62cb8408a177119c24d495f92be2f82853c4a70b12429a85cc6ab0dad42de0c780f102d142d61c5854aa1671b9435386cd078e0f0c18984d6a16314ec56150af8a762d82856c41713953efe1da857e9ed30e8c5f38f69078122a645489d513d226441d184a71c47162429d8fbe99fb388c67e50ab8c9e1b0235fc6bf180942a62b085b6a137426c0a450a7a062145a852c2f509ad145e253853b0a2d428e1678f4aa1430c1c27c476d88aa159c3b646f5894a1bd284fc2e1211707542685083910a03fc58f50318da61b9224bc431092d4096170836e8ffb01943fe500b859e384237fc6ff0791330e075811c98a311a4812401981020062082c04b0209206e069881a82ab03540aa40138406004a2e6c0d50b9930de2c2900a97bb03445ee4441874e11022fcc0d10bf11bb606b86ec8f57118c3d5476b88be1daa615c3732115203e0c9880e9847064c8394bfb8086330a5f7c19518552f4e2318c3680ff037403f48018b5216ac0c8816a8fdf149462847ed832640c23b8c4e321051d860878f7a8c8b064c32247338b563c42320c52f0a4614b432080bd015e02b43d280230691190629785230a5a0d1c1a287a5004602c228ac5150a4614943f787330c82020404380850a521d840e082290ee2191a3dbc347068a0eac15a83da8f57058422b47a58b6a1e7e0b084550f3715f4150475f810602145f745158e6619040438081010a1454400875f0a561fb40e082290c8e1a541ab82cd0f35145639985570c821e941a685b50a6e021c04288090f3e1a3c36d8515094e13f408d47a9871a2f4a3cfc809010e02041ab879f093e1f8a3cfc7a90f6e0b2c3cf47a988561f8a3d2c087010214cc29787ef17d61ba43b8c69506ae0b343cf475f900214bc3af476f838208a23b5c16121211906320852b0a621eaa320c6410f4a14b43f74641810202143b586410a5a149c40087610ea72fac0e08bfb0dd519063b58081010a1eac3a9852303821ea4114864117d51dae29785350f551d2e35d84be8e671dc4297874b0a561dac291876f17d61b9435d84a5097e06f43994105877e0412008c031003e077a001cc230006004440a41ef84f607aa00bc01703dd42762be828aa13730540a541ed802e07b20f5c1a503fe07aa84cc391212f06642474e2580b604726b2c2d11c2135566aa8d651c49425616882cf1189424e58d82d115e940c607c90308e230364388509187561152847c1930e3d085e0688379042d423625a8036a1170abc1a7832a98a702cc0ba8c52a1130a84154508789ce40da842c0f908a23e0a40dc5c51649204e0698076901f0e24227848e901b2034407881b037e207a407c1bb037a20aa406c80d10260704407504588d24112841c56d0aca15cc2bc90819f0207e283fc059015140ee26a903aa0fb11bc0c640c5818a15442a5507b87460f0283ac6a1073541ce227816898c3010c0678c60a0e307642684b85819e2e12775c3bb0afd35560bc81731aa93b8e1a682e69d8b3bac771850f1d8941b61f58122a0cb32641734edb88c20daa061d0650185388611d82371d95330e0bc80cf012d325e2368c6498c3))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5e4f3834706920e2c01a8023056a07844bf8aed16ba0b440e0868f9d1e16ec746453f812214fc11f868f20e20d2428090bb16cd1a3e11f853f02e2024434782a30d2e1e7c07f87a521760d1c1a480bd018e0e2c01a803300460ad4057816903c204746dd85bb1baa37ac0df90948f4b25ec51981c1048e241c13586510daa3b3427f8b5e8f3f05c449889e321760d1c1a489b9017a00d401182b505a2024c05781e11ada06f4456469782e202444f5898316b203fc85d834706922bc405e838b0066008c04980af023a34d42dd8d328d1f024429f823f02e227d407f898b16e22d9c85d834706922bdc05e803300460ad41688093015e0474695453f81220c9c29f80ff0d1e42ec34b84fb0a022d8c5a18ab7094e14ec2c49107074642ca34bc0910d1e08fc85d853f01fe0c9c34b82a30de61e7c25281c110420b3c55483a309fe28144658ab1048e388a3cfc903037613fc42746f392de24dc4bb83a3048e163425286f30da61b8c36090c70a211a5e4bf8b5d038220841678ab68d1f08fc29f80ff02e202441a38349017a031c1c58033004602bc0b4811d1b7616ec6e58d3302ea36e229fc0910a7e08fc34b85ab064e14e41c5834b05820b0c838868f094a144437286e90d8a42ec4f385810546263c4e9858d074610e43698475048a272c2cb857e8d1f16ac34790bf13bd1a5e2d586970976076c3cf8bbf054613fc23381fd1256229c4f08fef131e06f40f48e768f3f12ec0ed89e7126622bc23381bd202a30942dd8c288d2f16ac3478bbf0a02119c4ef468f93ce27b423390f08a7f05c40488f45068e0d2405e80c7071600d40198023058605a4055823f20e2078415182a103ee09142b4857109f222a480a8471093a10c44dd8933115e436c04981bd1ae9125e88389e0812314fc048868f163a125c585468f81221e9429f868f10be125c42e468f8d1e024429f83270d2e12943cf81c10f8a024c41482cd1536125c54947c58a5a2b4c24b8acc8f3f14bc4ae849712c91a5e2958b17092e2c1a347c0910a5e14b43d2853f0a5619041938925135e271441389c101261294172899f059a0d5c6cc868f0b763f8229fc091064e1e9429f86971106125c43946978a5a16d43cf87c50d2e2074574849715ed1a5e296852b0b6a2bc4049869705962aea3e2c52f1316125c4bd479f93ea125c4f1453f81221e9419387c5103e20b429f81c105a220843cf849710e11e7e2da849b10ed14fe04887a50a5614fc437887d092f16d424b453f905a1f1440f80910b6a0c9c07f80930d2e0b2c29f82a309fe14ac3cf81bb11991e7e2958ab90f3e281a427ca2f0f3e2d5a29fc52b0b6a14fa416c81f0f8a024429687a521aa14ac4168855094a0704429885b0546210c41982cf048e163470886cf0b8e0e7c1d08425109d20b63e2881f012214b4295832701fe20b40e08821059e22ac27f8a90915714b41518a01151a1e7e123879f220d20b686a832715ca2bcc1518a15048e163441684ff203a43bc577482d873e0e842128ad6904303fc8728e10903f1f14048852f0f4a207c41084ff104920ae87186d69043208441582d101221e943e2881f054613fc07f852f0b6a25fc49d910d1f32194c35590dc90570244297852d0f4a1f1440f84ff12b52086048852f0f4a1f1440f852b09fe261a40fc52d21aa14ac2978327103e20ac416892d104120b6168852f0b6a0c9c07f882d0d9e1b5c36d86ab220e0f2462a8978905b0b447ff482b8a5a14bc4ac91070dca1aec8038944903f14b4295852f12ae207c4c080ff220e1b943538987129a0b2c7a583c9078e25ac20a839f21791f1604887a5064e1f14415882d09fe20c2416c327012214ac3d287c5105620b445582d1094a43fa491c02103ed22ae193882b0a5a13fc4dd482d89fe27b2415c52b0a5e20ac49188ab105a24b688386e50d7643da455c2d101260d5c348868f0d761b6c6b281bd220e22aa491c82b0a5a26dc88386e50d76401c4ce482b8a5a14ac4da89e91056441c04986e90d2a44123e2c0910a5e14b42958327125a248c16890fd0a5e14ac49684a5125e1f1225ec2d1097944161ab82cb134943f627f89328e9712940e0874a9d3b0e8474e50fb848e16442e343a5894e14ec8524091874a0244230849b0b562efc58750e1894a13fc25f90e1161143e61238264874b024423083a521e3160c80a50efa062441a3b6c4510afd0e960488461074a1db424d910910ed21c625284ff097e21c4870c6cf0db6441a1d2c09108c20e94884846109362d9a1d2c23f0122438423090ef054643c40e0849b08c2442425280ff074a28da878d109093625fa877c461221214fa3a5c5110e961b92870c4610b562efc24d89e6a1b714ec4f84fef8a762782414c3571fde130a40ec2d101261a5a3cfc6e50c9e09aa048c27f0b56024487e809121f602443cf85830a02436c587479f812208fc2d590f90f3e129440e81c11052024c3a586430455255602b80b090532b4c8708acc903b2594870895c8f3f2c5c8708b06812309fc048879f1106160486d88728f3f09fc048879f0b06140486d88768f3f08fc13f8091105216ac193879f103a255425281c105a2359436786db0a2216ec86fc1db05ca3a324aac86f21c221f240ec85321c2216a3cfc5ab104a438440e427f88c61e7a048c09104fe160c28090de84ff) (ReplayFast.packedGroup 6 0x9fc2808b65161a2d041d184fd1c920a9412180dd01b6061407e8c15029210541e186a90dc626da6bac40d081e0e342474acf96822b3c5754d7385963bd41a88d9698ab091c1d18f2c985314045864c258b1e0e847d84c0d817a124213fc27f133a392423185ab177e05840cc8b5f892202f47fc4b5787120d1a33ec5d10cf92c4e7b3843a903b091c0dd881c95e3162455049b796822bac5b08329220d26764ce8b6908c626da577c38906892b9e07e818695af0b2c7a5499d93ce24c4151892d146e28645a18b67048e2bb4194858d16d213ec5b1899d07cd2b3e1d18efe9577008401a82e69533160c2548da8952f0b642684a3388de14c4051902494332d0c1d18b0e904f209c4f4c3890921270e4e18b0e938b022c15049c3956e105c59849c181b6090a4dbc5830a5640524dac0db11cd26be12e825f006d267e05e8242933b129c81849838b063e92496c5830b5611b42db852b16d2132c236892c930301947e14963822206324b0c1bb04c925661c783069263160c29887a4925b10bc49848239d120fac6fd476b856a0d220f0c05501510246048884f0ed6278c11f8827125a0d241608023006a3d143b58091084a078459f8b6712f62d6441184ff03822cb45af8ab308ea0bd4749493182220f72413c09108be3034048845f0b5624c44968bbf0a56209a498c76b16cd24be29790148ed71dac048892f10f60d1c1a480c7006624c42368169054215c47e54931925e02443b5887b06920b04866492f81221dac4968501104f10bc4134823884242f23b5c091109e279c11f876b125a0d2415a82c1012221cc3b5892d0692008c212803503c20d1c05e80ad07162d74576887712fe024c0e08822925b21ec04849258b3a12d42bf48ab80aa22a606d80a8912711d4598487f854215c43a5487b8b0a14b4235901490e711b408883da90e30704449484f88ca3032417c47516511dae0488585064e117c3b590150a5e14ac296882f13da20c44dd8933094a024c42782cd1359213e8818828905f02443b5884f10ee161422f90150a5614b4417484f8122213c2c2845f202a14bc296852b104e10b44bf484f8122213c0e084a50b0a117c80a852d0a560c9c4138871012620a4166842d156d21c62168aec892f193c35d826b092e130a427c45f0b0a4054296852b104e10b45ae482f885a209e22f83ab07aa326415a870f80ba0ba2366c0fd1f311a3e2cd857e892f0b1c07e83da87cf441c5b142c38dca1b3426c40918122125c1f390bb161502460488349047e0b0c212c52b20e10b0e24b83e715a208fc4b189c501220d2415a82c30582008c01a8b1303c2070458e884f09fe287458c81fb153223ac166887087cf209c280823f07ce209c24b842521760c9c4ae8b0703824382212c3e7092e42ec4df43e7904e125c0488f45064e0d1c1a480c7006a00cc01182c105860ad427f884f0a0208fc0f0882f0d1e16d424d8b09094e14ec2c491070dca1b8c35d86cd0e1e215426c84d71ffa10940b483e705411a3e1c5823f0a02031c2d58327177e21cc5888961152e2b3c0e082cd0d1d21ce253853b0b12441c37286e30d761b34387885509b2135c212864107cf091436985bd07ce28640f488e090e307a47364855960e257476688e4909f16042d582570b3215fa417c9c1135e270c4cf9107059a433a413c4970122209c2c1852b202a20b42338b0e905b14ac1a4823f20e1209e24b882721762c3a413c49701220d1c1a480bd071600d4011823f03c202b44e38b1715a625940e08b0f1ffa217c04988239ae616ec6ba481f87421f1616790070de73ebc36b464188d205a4150453f830208d224bc53f0b6a126c29f852f012214b41a38349006a008c29581e1056a0e2c7a287c509fe125c4f18b5915d20a8c168897b16be07ec0e08e6d1d1e13547444497812214fc2968349068e0e2c3e284ff0a5e00d4011852b03c20ad432083270de6125c36789df125626cc7f782d11aca3b241118d9a8f8b2d9c29f852f012214b429589e705462d74576897f168628dc25282d103820e8c123858d0d2d1d2e0fb84f88d2f2244708453f8e96140404887c50e961a5c29f8f45047e42ec1518ffd068e0d24417882310f621641c5803500460ad40e082d103ee078427f8e891d1e39b426a887e8f8b1d2c28080910d2e1d2c2c0853f047e21cc3d28f45068e0d2405e803500460ad40f08f19167e278c5ac87c5103e11d47248b2c903f3a347788d09037e0c6446847c585a20b3c547474b8a7e1a5c3a58ffd11051d2e5b386978d2e16043a587c508ce40523e2c0910e961a5c7a28347069202f4063803300460b042128f1905463ff409b8c928e971a5c2c0853f064e1d2c3d2823f0a021f1240ec28d04c91f16437880d10e11d2e34b8091064e0d1c1a4838b006a008c15a850109fe1d2c0ef823f0de70a8c3e284a50de6070425f86cf0db6144488385bb15ce0b4474647c595ca1bcc4818b57155e06ec29d82cb1d1d1e962d58f028e97277c24b86cf1ffe401c168899c892f1b6c24b46978a7e024434b8583047e41c41a49015217611bc43b46978a7e024411f869721761a5c3a582a31ffa203441c885b10da21f46b282470b1a0e8c25288908f3f306c2db474b9ffa20c234bc8770d2e11bc2d585b713ce0c9c3a581db12fe2d740e085bb18491d2e4bf874b16b9)) (q (ReplayFast.packedGroup 6 0x5227bfc25b006d3dce2cf83b504b615fa7b8c13f03093da62cf8f7e9ebb043c13b4c6f98de10ca77fcafb08ea2c0277ed0c91619000e0348002826b04d46344e9788d22efa747c0ed01de15fa5f4c52917d13a2e124824713f5388e48581e916c5384e2948e231c2614a4053846f046a133c1b74e238b06118c80a4e13895614a428f851b071602341a18029047a31626cbc1810b6d359629485a7194b11a42db4c4d9e4e2e4c199888697a7046423480a316b3105424f4b2da0de0992594cca50632384a4b7c989038227c243fc1c1037e227237cce791d0e143c740469185660c2a1abc32915b1028e051811908d2127c216811884ff030c3d040a3823211a42d580a30afa09142b4825104ae1a4413f86970b6e0d5c37c887f12de262c57b8b53147a0704168907b0d5a1954132828d123125be2528b29074614444b78fb10382163449d451185a21442594c97515c628b40e082d103160a34480487f937627d44ca89dd05a212941d1858d1f611be6234816108b23d7437c4357823211a44b287bb163a2b4c4e381c1094a1be4582832915360b3443f882901fa0d5a37cce7b189a11fc23e8f5684ff028c3488569023211a42d58b2d04fe2c7c5bd811916522d541d187c5159509fe12b8569048a15f408c84690b5616dc58f8b5916f6046423484a50f6e2d5413f85c70df21a8c36283c301fa061c0a68efd1ff92d660b08e2308b1223e0df888e965b14dc2db4b2988f62f4a567c83f0735028e56780a295cf26340e089f6959f0464566c469184125be7f0907a8e9711a424f46f386f6299a051c0a30d221d2c4b786f3166e2bdc5a983a105a211d41e086a31ece2b3c21d46f3823211a425287b5159a365c1688975164e1bcc4ee4acd95c62b644dd827f08ea162c57382a3142d1d2e051869115fe2c7456984a5054205340b08b0504fe3bfc36082a3143e3da43da89c68de70e840e086f281470464234869112de2b34296849b0332124c1c48391071a0d941b5852d0d2e15847a880a305d6141c01a82a30e952b365bd8acd04fe2ce4252811908d2162c23a8b1f0f6a27dc5738b13854628fa573cf69048e1b0437c843b0d56053457383c2959b25bc5aa47b78b161634512479b9f2e1a6a348cf6f0231157e05e84928a230b3c548443d859e3f121f3c2cd1f8909fe1d183a715fd070e23683d68233046413f81c316b90d5e047818c8233070c08c8b6683173fe413241198f3611b42528acd04ae0944122857d038625fc3f487e513ce28dc0e084970d221b043728b690b1a21ec2af8aed0f6e2d0c1d38329166214441f385390b76046421e83db029a0b1c1ab818a8f6f070c566825113ce15f43cd846d12fe091425281c1092e1b943f287e902c231347478459090a0c9c3db851107ce14e408c487f8382439c708411984ae097c12e857b023200dc181829f10fd1ede23683db03160d6c3db4acd959a070c5b34acd8f36261456681c312fe07044b78b43094a2cc41d382a3146e164c2afc2470abd2b962cd857f096712cc8464acd83861ed44f3497b806a07723cdc1c304fe2d740e1879b125a2d9c4bf89e7094a0704566857d0ad215ec12e8257146e2da434b897b15da28646b2816108c61164367832721aa1b6c1f385110a7221fa566c1c312fe24b44f381c116ce12944b78a1912f60a8c51b497b848e16342afc55f0caa0994146890a86af023c1ab496f82c20a82448c52d06dd1eae1d98db48f37070c587470d907e0e5a34bc52d0f49070e7248ef503860a8c13f85ab16b228bc5948b5b160e0e847968ae51ee6277c3d58b3b065211d421c86c11ed2129c88541c39dea39240e146439e560f1a19acb130c95070e13f83351ee63f0c24481c315d225ec5858b2d13c62cfc16881c108ea437a0e1c2a3066a3dcc7e186430386284c49b898f1446286c19482d1038211d41d38f711c21070e15183351ee63f0c32184a50912070c048827f0b1a076c386824721e61e6c1d188950d2d1e6e5668afb06523a5a386c2e5125626cc4df8fef1d15190e252896f16422c0451389d31f4a164c1d08890838727945b28b0d168212941d18aeb165e28d419481c2866b0a8c2d5846f1d922d9458684a5066a2d041d18f7313ca25f45978a350382164c23a8f690c861b0438682250872143c2de433582c21e6c19a4fffa1723592745c3a305a20ca470886cf1ece10e4239809105a20ca40ed8e8a9d2f11d474b4ff99f3a38427f7c1c1037a229a0e1c4750385225616888949fc342e47084f719ee21b3a379c6f31ac93f0e2c0827f08c6405429b8e490f553ebe7d383c69f4b274c8768ada83873da40e14b5f814641f2438c2cf1f61209e0df88708f570584152858108c640542d588271e5a2d7c3d54ef588da3bd27b4c2470b261b4a77acfcb0ade3bd2796c46f1d91224612388909deb044421783d69d9314b45df4513894a144a747c46302c2313422c819913d10cd60b08bb9189a0cd4744c1990921388e1af81889bf707a426c4dd58712122a6e5cbe70d871b0c2884db9806a0eea6d4c3c721723ffa6ccc1c121f1365e19482d11ed22b3e0a682a0936f0b4483d899da172131213fc27f133a24b612887b484ff24b4614827f02c2053415189311c9232e42808b6516822b3c1d186c10d4e090c06e8141029203f420a83c284ff0a8c498892d18ee) (ReplayFast.packedGroup 6 0x16440f4828d12c21364365864a829f16140a7517d837e0a341238fd4a2f713e481782810afd45e67c681f7036609c28bbc3f713f92f160108bc4a2eb0154058517388d60b741ea50cf8762433a13ec1e9049609f28b8c06300ca01a4653516f86ea0de474a516d8b6a06228b5c3a922d3167c098840ea2cf16142d4845f0b6d459622e846902d14456026911498970ea462551639f2a119420f916180ba0f527afcf4907423d7a14bc24b052d1db62d5876d054143861c8854a9abf12c48704d4d9abe35340bb8e1c9b93150c5b54d5f82f235326a4c17902e635221eec46b07b9353e6a7817702e6357a6a7cd4f02f2387a6d9cdb31a5936b66d68d249b6f34c46db81751b9136fe6d881751b8536ce6e281751b6536b66d681751b7d1c066958d251a5a0e0c0d282ad06261c026a6cd5d02e635328afc5951f71264648888af0382227249cc1bb037a27b248ec91d132206ec49c491d837e06f448e515d807e01e28adc02f05d14566072812284330e242278218a2af0e2410c515589d207e28a9c43502d1454615c82e8a29f2004346514d87ca10628a5c03b00f11dee3bd81a2a29303d409b5143803e450a8a3c19302cd451604280831a95450e01982e8a28329747e0467988ca3f822f6c6790bd944fe1c382bb02a144f60ed863b2277093c02d8272a2731dc463a84d0a26f0c5c1cb5135856a2bba7f5c5251fd543fe19e8bb8a1fb03fc7cc50cd826205221ccc373073142467e18037021209ca82fc24f21fe433282bc3890685414e2c390fca08f169c2938bbea0370ed42074fdf8b52417a7b5c05f20112dd67b5843a865710dc716409b85620dec03480870436406c2f98fdf0bca0cac5ba81530135410e0be8168a07f3e040fd4ff389de2e7a7d5c03d01c605cc06981591f5601e275ac27b040619ea6a9c381207d302e1ba83e5207d2e2e1bd82b105ed1f9607181588fc30ab418983bf05a51f6e22f90908fab06fc6a947c188da302a3d9c0d317151dee7f980788ed324fc2db47378af615b414543c58492171a061c7dd09b5006e39b801b01861e4a00dc7e500e201bc1e2877b051a1da472487930f82006c2b885950f4e1f6c82987b305ea415c2d18eb480371f941e28e490f821f843c9807100de00a400d8fcb09fe14043d982eb0fb6414c82187d4878b1f941e284730fc201c4037806d0052006c01390470a023de42cc876903be1f5414581bf0f2615f4634842f0f821ecc17582cf104544ce294851aa2630d1c2968b92a25f3dec0ef415586ea0552846c4732119438629190e0a13f14d484f4c5d8a62317287bc45d21ed17ee22f85fa8f9316647dc436980ca1f22187c373061d0d9e1b485b506cd1c0626a8701207544b618f912b808201e240ac15506323cf481e8015000a205271ac0831c6944a68778118a24f08f4064512581fe4062891c05d05cd4486063854a86db0224046836ca23f022c0468458a23b04cc88dc40f218e103288cc1330515445e095828aa22b03640565113a01211627d5cfab0bb144461d183c6875f0eac1d78f82a21f224c5a1510d89120e4a885c4af214d44161d982c4a207076487fc1ad1ed143f61278db4844b084411250f788f61ce2878c05b03b143be2d58ca4a1db0b741b743ad85b60eb41ed50e18a86146a7dfc59b1f7d429e29590a6a01302348704fe38b523dfc1d8900896df16dc5b781889eb331bc7f1469784220a5a2a2c6970a5615142348f588a8b1a5c2a2852b08da3d625eec04717b93d662c190e68a8b1a5c29585830a8a439a593c25104e5151611f8b2708c61a5c2a287b5021e09540c28d9783223e0a2a2cb2708de118c2a284fb1eb12f8e0188be2964f08fc6cb4357964e0d5c59b4d97925a365a873c5b721c70624800818ca1c30ad401b50df869212b415a84d09eb32d9c53e897f13ce28645768b63168608441248f58a1bb3f942a750a7804200d48744d9788c611bc2a28118936b03840914545895614ac28d851f0a8a10941a146978d2e26d40e980570a56160c6cb85b71c5f15dc3da4d9788de1fea4dac697136a14ac2c185b70aee09c24dac18304ed1a5e2c18e2f0d2e08fc4da8d96a11b0df40cd4f598652429a717ce2f1eb2160c295846d0b6e15cc268805918ba437a7acc5830a5638bc23685b71eb215d4236817d099e0f6a717c62d0a5638bc870846908de060c0c0823f01b6239c268857b0ee2437484650e18a5638bc31685830b6e15cc26880591b3e215c06d8087047e02b42aa905d02420d343e688b506e62fbc11c871500ca1832717c0571c5e11bc86f4e2f80ae18b429585830b6e169c2d48e2f047e076401a81ad1ffa221c82e4e2f80ae38bc86fc0db047e02b2717c5830a5616dc02b862d014e076401a81ad0e9a38bc43489c30aee3da40a4819512cd38be2bb85a708663da44b3905d018e066471750dd88663da40a0812f2111436e0dd89e69fdf3fbc499474d80621d32867c2c10685365e2d5852b0b06329408c84ab09a2015c0ec8d97035d157e05d855ea19b07e47b449e993d21162864c17d0295431e1c68308a17f0fac71a50bd895614ac28f5079a0f23302859c15d08a942360c1814aa0e316747bf857ea06300f403c502585663f0a80ec1bb20253fe614580f50afd3fbe4cd821113e93f86216849e9f87094c12a80369eff09647bf4fa5832e))) (q (q (ReplayFast.packedGroup 6 0xba46954f13998e34d427b8d2500ce03c41bc8d1f010606d48e544f782563c4a278c4f109ee15fa0dacfdb036a34d27edc2391a4d3c4e01881f68c670c648e78c78836b06d40189154836b47bc69241b38c662e8c5d081b3036a0fd4698803500420c2469a8d270472021466380bd23e60de403183231e2518ce01a830a8c5f0e3c1c2912d003a01fa006cd251a5a069481d862f1e7a3fd41c1823b00ce331c3198d31027a34a468e8fdb04f60032319ccc71a4a34b40d2903b0c661a848e351fb870601a411c80851f47331c6908fa3176147e611c85cca3eb34848ef8f171a5e0e248964e359c6a008c03f4e35a18e38d42778d249c6b0e3418384051a3a0ffc1ef90c700d60e145d18ba123ea331c27084e70df634d411d8e3523f2347c77b808b053e41c415451f9a18e134c66381ab1a4d47d61bc90871a691c161b987049bbb1a843764385998e34840ca8d1d032237741c28d251a5209ec8a051ef846e349a663c0d71a412f4603c800905f12ef61888c38924709ec69447059a6a34bc15d9086870b0654382892317a234d468e80bb070a34b45de84d3198d0e161c291d389de07e25e8d1550176008478c87059a42347463c91d301a61c1469a9155035a348c01f80770bae30740c891ef1bba048a382cc790e0a00fc8fa8d228e0b474c0698bd10e0a064468f49238176248a8e9d1fb23fa47e48e942fb8c121a1417d51fd83ee008405d8f1923a547e68fc84d309d213bc69a8d2d177b02ec3138d2b04f20e0c156831105f21a040c881991e7a37745de8d32a3f302ec66351d398f247e463a91d31a4547e68fc91fb832a34728fcc4ef18f247ec8fc81991a6547ee0fb81ad1a46474c63c51f99a5a0fac13c81271e7a05528f8c46507b52f4613c8d27047202140fb81ad1a4600840fe80bb1e3231e45e8838323e147de0428d26a3eb31e406981ad1f1a40d463a8d2d09a613a469a838314ce34ac02f84cf225d47c62778d2c804f34748f883eb1a6606641ef84d3004e47d42e68d2ea3eb07d40d981990abe113c84440279a3a0fac699802d004e008406483891a5e17348f9cf1918f147be2748d27035a348c1ef8035005a009c8f78d2d07d634cc2018c48a3e3349c0d68d2307be00d40168027047234d48f68c491a660fac69684f523df0e3c0a851ed847234d42748402a3d7065409b432d86e60abc1964fb39f66068a8f4c1ff1a4a421606e89231e3200840fc84d30ee20a1c5d18ba1050215fc3148d2b055a0dd46908f17062234bc17c86811e7a42123a4c62f1fea3cf47ed800d801a3f02007c00d001e1d228f3c2851a3947961b9837506ee0de46978d2d1a6634d415d840512b1100e06e8c790196479469291e7080607e28f3c0cb01ba31e48f28d2523d234b48f381f8a3d3037463c80cb06320bcc8ae51e7806a02f4184440397462e841b9837506ee34bc6968d33080644fa8f2c2370027004c69451e3863a231277bc0511ded36be3018f191a46008c8f08daf1a4947862778d170611477e00e80b71e31477626991db8aaa1532896c06b01ba03225f8c0cb1a563834896831f17e147663508396a3af04c41ba83731a5a47564fe8d2ea3a708146944dc78e16371a78bd1cf0c52383406b82b106e6474c78b82f8a3a70c9c31483671c1a037426986031e3223146948d23004207fc0fc8d24a3a302f42a651cf862218a469551cd9f6a34828e5cf9b1a4138ee1f58e3a870b0e1405e803509de0c22380cbdf1a4a3e04380492392463c62842c279054e0a8c8428ddd1f8106ae04281aa9f031a2c77bcd231b5f07fc6944c5798ae405a6a6c4e51ded1f061eb87c10e3d341e18883191a0d0fee6a68dae87eb0fec1fa857e88070ffc2018f809757306c1aa8baaa393167c20650b388c642ca853c035036a429c17651c786ea0c5c1ce51c580aa04728e1c34f0732143c34d8f970659470602e811c87330d3c1cc51bf81aa0c8c1ce8fed00f146f663a8234a30b01648c251bb802a0bda8dcc193088a05aa8dbc0f702cd36ee1d383ee95e3162c5784443886210a4244435986b2110c8ab4db781fe36ea1b6c53106d91e1e108808d0112022c0498d871a960ca40a987869aab35546db436d88d60b741b651b5847e271408c857b1b83357c6e051b3803a00b40ef46c386521b0c21c51b18a5230ea7c9c5351e053866622851c9b573e4c6d54dbd9aae38640bb8dbca35f4074310c621044936ce0bb8d589aa335446d94dd39ba632826e0c0c1011a37028d6ccdb0a1e33a28d5c3d105d531de0458c76a3530ec422d51a7844e0daa5d7c46b05ba2ebc62e514780660edc5dc914708a5469604682bea11714cc171908aa34708d48d0c0db0155467e25781cd18b946761468a36a33718b40a051998b6630828cbc38b0a9946468c889c6a32b0cdc28c51938b061604285519185a226ea879c8a713be06f44954977a1e625dc0dd8902a30703f420a9183029546260698078a30710548c891832311464620a80fd0b6618b40c6849f0b02161c6e6cdcd13cd17c62f88b8a8ce73d8433950fb894643ea8c7c0ff13752e060688b8b06a22e028c6c0d52259462e07f884ca31316042c28b0ea30f21dc07f8b0ea30b160c2c28b7e8ac315842b3806d00e2103a408c0ff1021460e2d9849e8fc3012c3f0518184920a76108829c9bf716446fd517f848e) (ReplayFast.packedGroup 6 0x6fc7ea45c9856a0d2a2a0c1931ba913de2c1905a89bb0bd426e42c3a20e129c16144f59a0e0c7c68744f38b5a1342278c5a721c20002222c5230fde454428c4403849207048c082110ede05dc1354401875245ca1c7c42318c90e1607f904d07910a1e29984d0841b17f408141ed84220a5a0f5c5290a3d06ae19e81c482b7036c02b80ad1e06226a03fc35b0ed5009e0759042802f10dc2e4401383220612007c0d7041900362a4854d0716147a003c52716d5000e00b8d250026000c68e807f017202dc0068c79000e2e8c5d081ab1a4e47b411c8d231a6a3e340d684f30502003a00bd1ef0027004c1ba8d2d06f21c12009c07f017202dc0068c79000e2e8c5d080131a4a056c0138281050e34a41028d23035a003e00b800f1a55009e0018d1d00fe032c0068c7903ee07f42778d2d004e20520d9c25104e9056e0098d2523ee000c68e807f0196003463c806312e6001401f85cb1a4609e47c640138006347403f80cb001a004a00bc1ad1b8d000e00b8131002e01fc0018d250356166c0ad400380fe005c0018d2d080a34cc1bb83fd1a62003463c8323093a47340658063119628143ca81e71fa5000e03f801707be032c0068c7906320dd469382370005056e8e68f6100fe005c1ef800d18f22e8c5d081ab09a640bc2008d2d23ca379207dc0cb0345005e07d8d2d000e0e1409b91d704f201fc065800d18f20c641428d251a52080c2ef85d71116005c03f80bd09aa477469a40fb800e0e1409b91d700fe02f40068c7917322fc48ea40f1888a05a203fc0f100fe349427781b280ff003463c815b198e03c4038807f001a31e403183851a4e021411b8fcf0e5a03ec06483710bed03ee693808d0e7634bc27084e70a4234d4287873c81e3349c696807f001a31e40f58d2f01e2349411b85cc81e334b403f800d18f207ac69780fb070a03c48fc8d3483d703ec1c2808d17be3494696807f1a4e0dd40068c790632331c11b815b03d903ee696807f001a31e469081eb1a6a03ec340821b8c3e2ec207dc00d18f20e2c07d41eb801a07ac63c41f398ea3e3427d913c83d747ec693407f80fe349426981eb0aaa34d411d84d51a5a0de40068c7900c6089c69780871f4507ae03f8d2509a614140f58d2d09aa34d42a6854907160afa0f5c4d300fe34941c2822703d607cc1c78d3483e734bc1b98087001a31e4031823b1f4507ae03880c9005e0c2203fc4d31a4e01fc69a81b31a5a00348fd8c7880ff155433f91bd0a521522006d1df198e01fc68e806501ba086c69a83790d163c646948d23004605140068d2d23c2349413d823b0e9207aa006c07f1a3a0bc40f991e90019086e69083850c5e13c46968f171a5d01fe20183850c5203748ef821b09e201fc69a8d3307f20e242028d310e021a2c691421b880634846978f171a5a0ff410d8d3080ff11cc3148d2b080613d41fe807f057634c424e91e1063a232c77b8d2489eb0ddc3148d2b198e100c1ef8d2d06220ab43c282f689e30e2c89644039a42001c1c2813723ae04f469884031a5a0c5c3148d2b055a13c469983e105ee3d847da44f1870a100c8fa8d2c880704f469889fd043734bc31480dd1a560d9c7068daf23c507ce09e90851a3906d61ba8311173906ce0da838f0366474a0dac1ab070a40820d5c1fd18ea348c693840323cd04a625584d0824b0acc84340f189d24082012cb972259003e8e98d2d03f2134c2748d3506f2331c5334007800e34b41ba91f7198e003c0788d1d036a037c61e400f998e03c468e81291a4a248c1ef80f11a3a06d406f85cb024a34cc0078d1f004a00ac1c280871a5e0e24227855f019104a60078d1f01f200cc00f8025005600c45d18ba103ee07e42719070824b03c468e80071a5a0fac0da80df198e47dc61e40f5870242fa007c00f1a4a03c468e81b500560e1466380f5225a004e0098c7881eb03d469a80f11a3a020c0038d2d00ca06d41b8838b0722086c6978d330d0a0ac41f5863305ed03d666380f11a3a003c692892301e903ee5228d2e81eb001c07a8d2c801f05340038d2d01e200940158031070a331c0fb827904b603ec1dc83b5001e0dc41c080c90abe34ca07ac383001f03c468e808301be06d42e5400781e23474003800f12463492007c4ef00660c240788d1d036a037c1b883871a5e021c6638c3d00660f7c1854007800e03c468e8371198e037c0da83871a5e021c2e5400780660c242698307036a331c0078d3307ee34c471a8c79024a0c8c3038f3d01ea1cb42ee8d2500f2001c0f9400f998e00cc18484d3060e0ed41ef80f11a3a06d406f8ba317420ddc0948083001e347c69280f709e103d601880f5035504960788d1d01be0f7c09241ab81e234740da80df00660094015838517462e8406480cb0b96020c68f80f701f21bea07ac3791a6a13d40fc40f19e2603cc07a80f117462e846a691da81e313dc69280f11f0231e40adc2031a5103c627b8d25198e349c0788d1f01ea056c696838d070e0e3c699845b1a5e34d421b850f0a8223f20adc4f71a4a331c693837100ce03c468f8083036a037c1c281ab1a6a0e441c58d331a5e17bc2fb860f0e5a056c5d4867a83570dc40da84d5035515066978d3506e2020c0da8067043617cc2fb86c90a1a1fbc7ed84371a660e3469684d50a813f6e1b88033003e0cc419782af069a)) (q (ReplayFast.packedGroup 6 0x512897c45d08ca0eea889c6490449343e04980028737343c07f8ef6813302641cd41b586aa011c18882ad036a19cc16a51038abe12724c0c08313010bee17d8122a1d321b423a8864970b011c0ba8b84813320fc04c50c5810a02040438d86a1833bec1ed40f5810603d26a0cec907b130f60468d411879414e2d4857f1a870ee41db80369a830b0482948db9a82236c1aa8d429df30dd41bc83731df142fe1c88492a16703948a050a19c4a4704268509d8daa1a1c37084c1064a080426d50998b323f2a84ac3611729423e0f5838b2265421e4f3894b14f938ae1b980d71c5625a2842c191053e46da83fca0514620bd45114fa188ea272a5d3c585174d3c967d08f24a0d7041c0c2504da09a0612830c185031a118c6cb505b9e7e4562826d041031d410e2da849ea06702140408d84a04b034c0668d608fdb1fb484791b907ad40160c983891f0a00cc5e4500186d641fc1b24faf81fe0e841688fae9ff3128c7fd4007867a001a7facb9709f13f6e8b9857918b93f561d4842307a93f3e1d4842307aa372462582b3218d3ed61d4838f0846372476482b307a912e67bf8037097230da7d6c01d22b53e8e019802302393e86863906a9f030acc6e44b7582a60e8c5ba900c9eeb3d1c8e04bd5819a2f523aec3a90eb93d962bd880e9eab09242e64f17859e0e125fbc0e117ed3c4e1e48f2b12953bde795826a9ddf11ec24d473987f21a0c39c40f381e647aa5d0cba108b11bd627d8b688d63108c4fe830b085e10b43588daf16d11ac6777842d084610bc5b389fd060e0e346168415048a0bc459883a7221e162c77b83ef15da1ac47a786f516b93bde1d38f649ddf108c18389fd071a30b4217842d16853b260858115006d13662c484d88f4b17b43d24e8981ae471a71ac339228d2f4e25d8bd2814712ec0514e1586f64182196c34f065934862b28d20977b0dd45de4e0d8a6a3f7a6f2ce7b2369012629680489bab03348a54dc9884645aa6a9c3e11aa51f960b987e4985b117c6164daf8a46372269ac081228934ce1d49162831f063c7d04d3184b63fe2697c52f046934b629590e89a571654850430f86e20c3a320c45d0c81249612c89249a5311e44da4d2793fa0daa2a0c44f0a81349602d8f749a47033c8194d0786b6367c4c2871082b708b40ad479b86fa0d3c615879b0ddd05fe02c82b506b60ba2078c19301d605fc0784887889e221a2b7c56f213913d627a83171a0d13d627a831d0646340a27ac4f51ddd34862b6857b0ae61cb268fc117071d3476297814e8f4b1e9408c49e38b260bd425181e909b51e9629a87a484fb164413e48ad915a278a4fac1f5036d27ce4fe821493df16547bb48ad915a27ca4f5c5352029273e2138410937316143cc48ad915a27d24d4c1e91d5122b67dd8431135222b428089ea915b273c45689b91327119c24f48ad89fe27bc17a84a30b1e3fec36786cb09b622b40f487c91325343e07f83c8998f15f412b825902ce444a25fc4bf1f3a252a63ccb790a762dea622c59b081d30f62fe909089b3129c29d84d8927b11ac1ea4721810a1c823b4c05d23551b365f18e248d1f12a43474207911a1da4490893d126a0a3436686510c6e254428084ff129a253c0df81e9040d1b363b48921127a24d414686cc92970924135493d8f92252a3b4c21d0ed1203e840828a8ed31da472489488ed324d4510893d0496254408b894701fa0e842c982710ae23ddc20a850109fe25344a784a31f5919fe26585048c7f09c42b88f768bdb149c3d241298a4a04a20a3c1311f16051c7bf91028b97417c10e4561808e0b4c2f680968aa706ac2bc90fe8aa3065c24843f381ae172a062c21f17e501be1c8819918f20624045806f1eae03142d8806f187a31e40c4839107e646644078c4487e70e442af844f188903160378c3d033231e40c4818d20020e4406282a902c20a7c24990990c7e40542cd85530afe0fcc24f40c580de066463c8189031a40040458391018a3a242db8f5721c21494272c7c90a15031663c8189031a40047aa8c790312063407582a31b2e11ec05cce4916d101be0cc8c7903120634800839101720314802849102c20aa403788070aa21da2037c06f0ad23da2062c0c50aaa2ffa062c19918f20624037806d0722139406285690ac2124c0b0828b0551031663c8189031a400405c8cc7100d02e605c8c79177e0314294867e998f1544652463f87222ffc177854e8ac3109c2b045538aa618fa40ac375102931e62318469213130f60cc8c490116062473d846320092cb61248b2c97e3160c84f8fe2975312ac0d54ba389d207f22e4c3890b9101c603890249743059c0b6819308a52d1e1a88d0491b7350470a48d7968e235c46d4b9d807601140238cd0972f040418348d791ae2d1c16588cc96d701746044b47a12a235a37fc0ff0dfd29161b7846106960d9a491ce431ab2088c72545d58e5e17545dd48fd831201540c3478581de43023a4c48109391cf607581688e770154055472d82020c2a382c3b9076e3c2231ec51f046a0e2c31e447f88fe42ca2fbc1bf0bee09b2380c4b903551b26018801f03b919ee2358ec88c6714b4780462f83ae06ca307d0c5168d0bbe2d382ee8c0f3f0c13a45fda27608722fbcf9d098117ce1d98303081d051e02d8051028d17be01b8109225d177e1278f688b9b) (q (ReplayFast.packedGroup 6 0x48060df90f8a1ff0d543064f2589523c92853c46f21fd06b60d690a683e708fc0f9513781ae44da40ac0d310291d062d387409c6b118471a50e38b5e438a079c28301e547fe2d7804d009e063231ec63d0a3517be2f781de92e7018c4b951c386e6470a663c25b198d0b0e29d82c2a14f008485347c1875e1f028fec529234544de1ba913696470b2c56b907b164547ee052805d06dd45862bd85710afa0b1485a84f897432e841a280c70e3e4582176c05d05d928461678a1094a30b3c1668a50a3f33d142e48412a3ef027c83e51f588d22b54075818882bb02ec0ae429d84960a728f9c19905511fee11687fa9b6705248f58dad829603a40a449ff848e27fa035c5ab00d51b4e12886d3164d35266d68d491b66386a797c3a31e5d1b6e12886daa3df42140c891ed8e3e09ca8f4c0d70c19479e0ca8199082547960cc81950821478e2ac84c2a24f2e8464c44878752117c2298459224e121c8db51e1885a264a8efc14d011e06228eec2490f25476e124839aa3af015c02d818c939f04c44e751d5876a44726f4c2db1bd1399e0a691808f4f093c3d34de989520b8c6f44e3f8b06169c2558f729b4b369471f81751ccd474e07f89caa23b167c88e51cf88461002792c4ad1e491b0e25386c2a2a316ac8a851cd981a40028e5c45d0b6d471e00f80aca37b20bc59d51618fb60e245d0415d88c605747fb4ba18756117c5d080eb08b104d61d884870269229641388a4981b02ec60651278b0a16a41d5857e9bd316146f49070a22f0acc4ac43d7a2c20f5a3aecd33083e0ba43ae50f381d605b225cc5a709710cd619a90189f5f096c88b4ef788fa3ff25f0c225180e2f8273ac2a701911e4e1d080ff1dee0f0a369c6f104e112f61d98ae4852f2b2c50791bd156e293c55f8679109a092c54d86d3155a0a5c4d68793047e254c893826b0c963f9c8068be1029a084487b8ac90aa6357c7d742978da62ab422e85a90b0e18cc87982ef1522254c5648211094a0a5c33386bb09791b4e125858d02a60e8c80686670cd61b4c36284a3094a39d45f351bda3162ada73acac51cea2b228dac3a30c8640628d5c41f0eb9462e15481991ff945ce20a874aa2d72aa423a8a9c881710442058303044d458e053846f0311444e2339112a2b7151c06450918496084484848c5951a07a446250cb903a2332848c329074e054c865843e80d734742c2846d00d51b6e84882a0866b054c19a45138d9e1b6c2894e2b837606f44d24e0b990e33ac1118cce9a7f34fc6fc82231c15363611b8e2a991b32341a8834f1b11323676883551b191dd63ba834f06aa3232446c8a1038222328aacf0b0515449e89389ac9feb15e42be8ff4a24f07044a950c18322061a7f0c46d1fc142460b4873d0d9206ca00dc01b2181414e00d90529a87006c6a14c3d803630f26a0c01b1a813ed600d8fb48973006c25c4d2580363492764c01b1d91051e00d8146998f006c66340c580360312303c01b0c0d1c1600d87048bdf006c2f7478580361e12259c01b09652b9600d8ae497e3006c5f84c33803630ca6e3c01b1b8d3dae00d8f6aa0e3006c8384c35803630d2804c01b224d3f8e00d90909f87006c8044f7f80363f8a62cc01b18b13d5e00d8fc29e17006c7bf49af803626ba5e0c01b1781312600d8c489e13006c7ab46f180361bc277dc01b1e1137ae00d8f0a8193006c0644037803600da6f4c01b1df5369e6f48deb07d6369a8a8c469208a0bbc05151138a6a3b0a87fc9eb0bda2f4a835c0db015d41664fe84f89f5f2a445538ac5109a163c2518fae9fa7161c177445784723f4a117c22f08ad411e29a8bbea04f161c1278b969ceb0c9c6d74db988de411a6bec0bb04852d1e5a38f3897ff1f2455a4b47a2261b6249fc0311b71201e0a9809302f51fce00d90ff02ca313c19e8523018a1474624809d1db50f6e171902707b51f1e0588fdd00ae04a23ddc527067a06ac28e84b117fd1eb662785790355144654d8511157d087e00d821e8f27462c54d43b988c20cf42938c4f08ae3c141dc816682bf057c83547898a623c823bfc52d1e411dd65a38c888ec70ab416947418a4e119c761472586ea299a13fc205040639d2036c1ff19ad01ae177811880530d5400b401b803645543a0880704fe416420a915122aa1eec035806d028203f421387c707420f0c35486050daa1e4c49f8029047e1d8c3c4877f051a1dd42c3810f0c661c943d6912307ce024c3f9822b037214ac6be4789a2aa08fc3b19059082a45443dd806b00da050407e84270f8e0e841e186ad0caa0a8c3c4915b0eea06ec4a5515ba2aa08fc3b19059082a45443dd806b00da050407e84270f8e0e841e186a90c0a24fc2c3810f043a18cc39281b90f5a1e86049822a8f271e4c3d09155886241628a8c42d20b109fe13f806d00d6006c218814898e7117c639514b86ea0bda8a3c4350685053e299814e9d2f14cc74b50f38a5e3b0a811c6cf0db23f9c324865508050f6608b827707b23dec3d3842301e62506345814087b3045c7bd894120463c4408b82770f4e15f41ec805f04aa15c47e590f3006e0b6c13b805f03ba451611f850aa1e7094c3d3509d894642726d5c427093925de4bb90f29a8f351c6d54fa190ce11d443049d384c6274a6dec7112006119c10a4d479b7a05e40b98d4693a73e844e9513b8262) (ReplayFast.packedGroup 6 0x75c26681cf03a6133c28484a90b0e098427784ed1f1a090c13c824f054602dc05d80bd01960a448f690530cba19842af8c1d0c3a07947908b93050a2be446d81a3164a35141aa8e1e83cb270c21984f5109a45ac6d2406d83ca01b258acf6b056a073c17541e58d1642ba036c1e500da141440fc271043a28842bb8ff514c906d66698cd91902332c66884d50369197e10282031c86359c7368e2702ea17e2149c6a504260ad40f787f1034a07fc149865f0cba189460e81c7008a300a3f8ccd519b2143c66642139912138c5ce86d1034a07fc0e3821305251b46669831119a11a9617c82b50412487c149803b007e197469d8d691ace222c75a42f99a72487c01d803f200d01b60f28a21043a0be4036463599c632cc66d8c8318a632fa26fc3191cdd0be67f2854a80db09d40f28efd09fa01b2104c205040639dc734850f1ce101de102807680db09c42b885870af615f42bb917b13fa087481790850c7e105451091f308b60824465916b00d9082690d881f00db09fc03681ee83cb3bf413a81370b2a3ddc27e8587195a09bc09d81090226137c3cb84b303ca13a46d191210516090c84481cb20a61cf20f2ccad0212044c77e87970966079405e823d0c76077401a8d2a83cb32b408481131dfa1e5c25981b911a609bc44d85950b0e090c0e581e501920a9c7c684f913fa41745cb41e5995a044c08480fd0b2a3ddc20a84d30b0e098406080c706e23ccc259905305560c040b490d12112079413c82910cba198c7b085dd05f22144604857f073e1a9431a82091baa40948958d9289bf32b40898109026e13f426f80b7017a08f4259863b03ba00d46d18d2a89c7337c1888ce089bf04dc2ca8f77195a04ec13782430396074427184df09d20a2c368902d12cd1b462c3857f0a960304063905314f24222271c24303a2072c13a8cad021204dc2ca8f77027609bc07e889b09fa098465d827905460a2c153829123de138c81a865d183a1b4434687b9964a1c52368cefd0b2a3ddc20a8c3d0da22f7c3dc882b0fe11b462c380c120a64432352c6d10d4a3ce41e18b149977090c0e881cb0b2a3e3465d857320b2417265dc2210b2a3ddc20a8587181232ec5cb90d10966023410b8d190406207a10bd1711912342c0f787750622011c71082171a2532ee2c380c11e6612cc0809216995b09cc079814081eb323c6568cbb1a26346c06880f4826f04dc831cf791b6504de28281cf03ae074c12180b71fc600cc05d889b1dfa133426484cf0b0e04da676c89b1dfa14140eb84cd039e074c26484cf0b0e090c05b80bb017a3f8c6768033026f168c53f8967026e2efc0a0826f20c615fc8d6c47105820d9a6abd2211a73080c68cc31f06323aaa68ac31f1af5322664483111915338e64180d119c533ce6798d190a1e3452676c30d09e9338e64f8cb319c203d467341efa35a338a059cced0446334203bc2930cba198c44585dd102601dc5ea80b31aae34e40f78d589a1733b4685850f1a09488e18f8b28a4430a4c33185dd01aa01da90fc2930cc6177490ec8131ac32f546b0521980ba017c13b50af8c7e04fc13b42c5858a116a803c0411ad9300e63d8c83180631f26b0c3191ac114de29b88a906cd3d3e41d831110a12c665998475169501ee58c807a98b70a8c527487191be0ca4480482b859e20ac803427584ea3bf48578acb1dfa221459c8b1f1e9e0e8420b858b01fa042462d83c30d521a8c36a86051fce21c2870d0e1093942be8578274a33f08444b250af882a3bf4565888516722c7c7a783a101fa042409f83c3106e1aa435186d50c0a3f9c2c5887190e22dcc7fa898d215e087415181b9044a2a1a857c98d147e07b4543825114420a841529165099a3b0a7fad0490a66074c11e84f7212a08d2438c2cf10e2384412281b904e13bf63e48431233d09d613a8b6890e31294438427584ea27bc2a490af1dfa3ba213ac587082a09d410e8f7b049e166409f813b106e0a2c63a84e309fa15fc1cf8ab5161a1f145ad427590ea09d427e85950b0e486413a85950b0e47bc8f98fe50a963d3c0848113027e20dc15480bf0966485c4fe84ef1fea116c762921b965e11d45a052198b563d8c63b825114420a945b58109022612cc2bf889b054205a43b683b708921bc45df83670a6d485e2c384f922f63e342be827084eb09d47b18c7704a228840848113054a0a840b490638b0e168c28281cf0992414a13ac50514ca3d3c29981d304ea2e3e11e873b04692c668318b8e943b02240468366921f0c7c72d481f91da243c40f88f291d7287447581e91631485620a8e491ef2467e31f904f8d1636ca7a7cb2704ee47bc44d83fa933b0b3c4ce90a294ff08747bd824f039e04ec0fc828a858b30441624a659afa0aa21d6c5a9209d0db661a8f0b186d006e5d7836d05ba11ac29883ad06de015c00d919f015202f41a58f4e874b292453283a514fd36d66da84b320e148161b68baf18ba042c08a8c3484eb09d47e681d3209209c40899204a427129c1e2521188663a9254bc559078d181e044823484eb074c29a82750c0e15ec54b460783a63f3413a86070af6427a8f6c63123d9483e21183a91279483621389929bf7129c29d8dfaa09f14cc2c1904ea41716a4827520999f634042878ceaa40f0b74639520585b23d5a7e8c44f03263f42901c53120d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc2aa8557003200e44fe905d1d86002c8f58225042705241098432844b0064036855503e608fc02d82170072155c4fe905d1d86002c44d826101eb43141b381490866125422e80f500ce08940598775052609d468081c9190d0a4e63f8cc906f2034430642758166019c862827504f632a4655837d23d109d6862828f1066055c1bc837702ea3902112c2250526243c18f8c8d1da2383c76b8e3706fe0da2112c367040608dc13d88db11bd03d61b380f503de32fc6418cb30eea176a07ac3671a2a08940668bb10c461a8407a81751106217c42d886d05960ca4756400b913627f41b3905d04de042402d858704c209e415382a323da002c09d8289020209d47988b971e5244bc1c68435138633f417c823719e61dd41b08ad085f333947578ebb0f363afa005c27913fa4314145859d061a0dc4005828f046e243c149831f191a383c1b48e3685270c7c6c4428f80ce02cc14781a5193632bc0688980851f31fc63e8c7b01ae260211bc20317360a3c33185dd17aa0c7c6c1400b801632fc6418c9f1966033c859400b9a2a002c112c31f1c9d002e066803b176218743118fbd0d4203d459281751c0238240058e0681eb38c41a98f22807301b411f805b042e09bc08481f3113615542ab801904c213d4219813b042600e407a4217899e123207ac0f500f5084e400819122ca3b0a07ac1d122e20a8469a8f1101363224059866f034a0dc4784819906f203d204dc1d1013609ec911403980b601b40f9889b0aaa00641308279054647bc69a80390a0e133c0e8807b09ea019c219813b14fe15ac4c184950136322405980f50cde07261bc81a5819e3e6a059c237047633d204dc1d104061cac5cd80cd01a6356a01cc23f09f6167424686d309e90066036858704c23bf427f8501042e08741388a2104ee18fc2be85770ae209541298f110226105409d903f006e08fc84282410aaa02a40e481a5156645c469a82ab01660b9415a834d0072026c483820720f2084c6518ceb1a02321c65b8ccf01ca0062109c2011bf238a48b783691ad5081e0ff82031962333464e8cbd22de039411b827b07e5026e1038e6b1c9a3aa46bc8cdd1d363a8471680d30446069c11c809a840f47cc48381e5040a137a059c1d100f623ac17c8c8904261b4416781ff016622620d2c1c901fa069410388cb23e60a4c17282b51c6a45ac762827f044a07ba149c293044a34fc70582011cfa3914714916f1ad60d541b44225840607fc64e827b04490a4e0f2865f1cd635e41118e9a83933f9418641a5a2e2069415a81c905261be483c80d7241240ac18c85d71dbe3b647108be485271a941498dd30fe220ac13d81ff116507260f786a51fad06960e8807b0d4a0a4c368882b03fe069447488e10392414210bc06d0a0208fc36482171ef6204a10bc06d047e3bf410b92150a0213fc02d81dd091a00d41858ab30a0208fc02d81dd006a00b436484ff18ea155c27a81d100f6168c36988eb0892111c2d58fe51791111e2c38ec31a4a111c7944449847e016c0ee8035005a03f4364889b0372161c82e83671a4a0e7c1e186a90daa2ba41658775098a080c4864217842e105483143a586ce32344624217a0c601b428084ef042e168c36986c91025089649a8a07168e27e210bc06d0b46140427f84ef0da63e340dc858701fa016c137813b03ba123401a81b10aae155444d82170b56405415282a10db611242bf42178616161c1308fe5148a0d1482e857f073e085c1128a9514862d1c4a3422587862bc435486d50c0a1b8479c83a5044a253210bc1d100f6196c68582170a6e2d1c528465b9aae00ec020881e8a6f374c3ba827b142913be11f806d80da13bc345806c89c72cdc58e84171591074668c84e280db01b40e8906286c335cc574406d80da2dea0e8c1d11442087453281d104e215ec2bb858706c21972246c97b05d5074629b921900da161c26785050a160b941758035006607740e88e0d02da1234127826f1025123617582b508621654604865b0886123459f453780da2b1c0368b7b0a6e13f467645379116142c28285950d92161c53c85ab1ec631dc12882a50542016c36d81dd09661db479885370892405253cc50b0a0a1654491ca650da73dec127913d02760a2a0e8c59503a2161c2d58f6318ee094408486d3096615fc15283b714f20a82445c1d30cbb19742854813a3d6250232ec43100da2d921b0c2870a6616dc11a805906c24682275c4eb172d18d634584ee89db09dc089827104a6288410e84ec8c4b0a3c5cd865d19422e2465a41e58c6a332a0e3c1c703de1fc40d28dd32412072613d828f1736197467a8cef111640ea0e3c1c70df241e406b8ef9063200fc4b98e211d41071e5ce828f039209ec0f2803f034a071c31285d9243907966ff8df70a1e37f20e4c4df007e07245ea88131ab107262ec85dd0c4a187c0e481e512452e7633086630c3a17740f28d608e5734e4395828e903f360c6ca850f1b351cae33185dd0cc218740d1918d20ed07960d18bb1019e1cac647850f190901b603681e509df266413b41e58d1601b60f2806d103e142a276d20305b23c447f14275849e161c81381011e650796036827503ca142c0e984cd0a1212a42c38b69195a090c1378109017602f46d184ed14ca190480a44ed8b3a0a2c27c813b1e1a409a0f2c89b0a16) (ReplayFast.packedGroup 6 0x9542858efb0af6142c267910506763e348b043fb86d20fea1fac4ed0a150e962c3826f0f0a042457242378016392411b42ff85fe104a014c4f5027600a21b4cc910406352211bc23716d10bfe09d8408846f002c724800b047e08dc2cf821d219a172c27d86d2846f08dc063800b02ae0aa40f98b2706d20c1417f81091df6141a1b4c00b046e031c1548b2704a20da411b83a507e715541c943a58016055c11b80c705522c9c0f9805b04a245e41c5810906fa422439e844b1306141a1bec59b096613e211bc157048203240ca823706a7250413b4237846e09040ab80c907b2002c0cc819106a60df211bc24102ae03241ec800b0332064411b837da35211c42ab8ec2846f002c11f81570482032486791e70ae209c402d859b03fa15b40ca906b07be09840cc81911a6a042458a837d0a9e08dc55b80b383a201ec09b820304f619bc0e380b31912033c1bb87fc846f2354014c1d100f604dc13d823700510df629185550a350da606384850e7a0a82038d21900e10d4e86a8d5f044d0be624f849d09064592160c48309023c220ebc1d7192108962c881e904490a4e4388918851f13841fa41b183620fd213ac5a70962087a112c329058508266a88c91062a353c001820902ea36c210fcfbf097a00da109c227206e1fba104cdc3062a3712103c03305d507be1ea85b509a1002e00581ef0d1609da005c10f001507ce10e8a21055107be005810f1959002e1ec800a83cf09440f2c2a1054a1cf20ebcd47040235220e4cba31fd5026e04d8cdc826f2ca418f813683372b6423a8ae282af31dc78841378622329a089cd390da100e68588ac6801718d400540199abe3fac283400b8016006409b827104ee09540898523007104de2918cad00b6042401cc55500ed006600c827704e2094c10e8a21022609542bd800b0552299405f8529006e00e428f409b86323a82036c1ff19cd00e6294833b23450036006851a8033161c00580190136142401c825103ae31dc0e7806d1fc503d61b9819a8137006427e8136803300e4128800b0b4e14342c382610a16141426984b10b2a2c9c2bf805b1d1e2dac15282a10546452432281691f1a1eb477e8019086a1db41db80b10a42256412191710196026c46580f50eea2a2a07ac0f50406055c76a87251db9055e846815714ce1e6c76c41579cb63b446c48ec106a2363207ac0f51d623adc3798ebc81eb423407a8a670f363aca07aceab1c0a38ec756409ba18a01ec0e8809b0eea322433781c701ea055c46b41c79a120c446884157a2e2423407a815703ce06920abca11142903d65948d031c76341203bc51b0a3a023410f406d8b4e0afc7f582c11a9900e600585a7007201b42858509057e073c61e8db280db27bc09b40398016169c01c850b0a120afc0e781d3187a299201cc00b0b4e161c2d18cad026e09bc25884fd0afe248c00cc4b10a5246c437882c10a3d005e02e82ea801718d4005821d04e209548f58149001609dc1388255043a15dc03685571d8647ac0898241047e02a4510825303ee15547888fe30032161c1308433092a117431982131a6a3f948988077052e235427d830d0072081c07a8201194633fc67c8cb7190e33ec1a8801681eb1be473f8e8709aa2b0201cd1711a6a079401c820504fe08246fa8e6f07d62a8a03bcd3501ea0acc1729171097601dc0e3820702ae41e46808c87016607220e3c1c71231055e1038201063239fa03bd1711a6a079426f803f00ee00e67268ea91af23a6c1bc8239034900a613d86248017002c7bd827304aa204a005c06d0aae0064084800b042604ec6d982a323dd002e005806d047e016c10b826f021207cc2aa80190b0e00a409d8db3051200e44fe905d204e0404060838d1a4a235424e8f2913862acc21a8cf305f2080c7738ed30f363b8201cc06d047e00a409d8db305120654005805b042e04240f9889b0aaa00640ab849f093a1dfc22e88d516ae124c1b8803905261dd45484039807207bc2718ce482af08fc02d821704de07cc44d85550aae161c4e1879710d23b0c03e857909f2141c77d8705235901f602d8f310afe349425681dc805309bc036823f0542002c02d821703e6226c2aa855700320524014843313fa1dfc82e8ec311aa117403e81570eea2a3c4a28a4110862a2410881531969055e10181571cbe03541b9827480fb0d4c01cc2251ca6393c72b8d591c960abc06691c2805309bc036823f0542002c02d821703e6226c2aa855700320524219877f005200e446a807d051e0d862d4845d1d850a3e69a8b9306920dc401a828f03ba07a427d8ac11496253c4258aa1151a4244555407d80fa3b0c22e8b9306e20a4e1018275019a034c6ae4275873a1a747f88dd5231a362201cc74f1d86125422e8b9306e200e466d8ce90472338a01ccd35044a394470d8def1caa395c6ac8e4b01ca0fac0668fc8805301b400c814908661dfc8b88d350aaa155c11f905d1d86125422e839300723c24153829709f600a446a836101661dd4500829304ea0e921b0c1570406397470e8df11cbe3984646801682af034c5d8861d0c463fc43508dd502ae0e72014c029044a0d4e0f78775151d00a67288e1b1bde39547278d590052394a112c0d3176218747f88dd500f201046bd40398f3a1e3c3c187510e2e1e1c3c8400b80da08fc02d82170212)) (q (ReplayFast.packedGroup 6 0xbac00b8b5e808b01143a8c0cf181d1d2605390e322251c16382918a8e6711bc83e8189020e365a395c307071a3ff237cc6f91a491c962968f508e3315ac854470b821a2d7a382c5271ea209041528dc10a4e316461991948e0711bc05381890a6a113c79346fd88de029c0c491f51e0e15948f98c4f1b2d1be601a90c28de7064c7fe451b8a26146c7c145658b4e14d42338fb70b6e1594379465d8ce225a20f5c33d03d615e432e46f3a11e08f462c465b84a20a8432d82a5006605a2378d0231e711b6e12489fe8da70b441e3454b885a152a368c1bd04511b2621a8f0e8d4b0b34596466f83fe235a1b6c5a706d9030e25180c28cc70a3490045118066475225ac4b50a21083e2d4838d212e16bc0cc820e8cbb1fcc3dd87ac836339ec77b81b08cb707ac84783428c87161432146458a5244cc152915b0019190e2d385290f3118fe6af85068c773e747be46359ba245d46b5462b884e1262312c13122d231a42138f428c37160c2d48f15075617ec4928de88bfb04cc407436da34a04a471f836c8a7b108c29e45ef8752108c6a045df87420f122edc5790ae63d922e5c3a905b644741b6c2e305b60db22c8c6910ed60e4a2a5d127193217ec15a8ba08a7b0ea46258dc90262431c79282db03dd016e1d5845f00b514de23689628a37471c628451388d23fda26ac13109aa109c4cc81488a2309644fa44ef8a8a1422243c59f07521ce47b2848689db19e45b444e19f9e117c26fc3a90846167c0988d7489ab109c89d405b8f82016a25ec14b086604c40a044b78a4a169c2c18ca4891b1174777448581fe190c87e447f837635c204cc0d1013111268fe8059184d111e569809312c9104e2d3841284ab14c412a44138a4a12ac12a440985963d7a0dbcc35036e414a10bc529042d0fd610883f48587469477d8128816302c4057801f0585101e2118c6684df206446f8093113906ce13781b287eb144c79c43a580ae1fea061c59103d2030c7664383864e0afa1bec1531c65006e903801a86a725b40498ad886772c3c1688aec84ab095426842ff95fe2c6c17a8a9a83430684288402980522be20eec1dd16e10be66a78dbf00050b162618e1109462dda161c0bb02cd09d601b878501d21032137d1fd00aa309a12ac70b1dd5094e619851a846f08dc6e040c5806e0d0406242378af2447a084c52702110876337831f20ed07ce5648a9106522ab20d8c47f0191043e11381b1021d079e7d2909a83bb2a04108898683a72c748cf8a5e80fb12dc03e41b1896e2fca0d0c1a103622c5a0e5c57b0afa27f4162830a83630b2c1678af283430b341678ad282b7169c31541578b52472a087d037044e1472084c5a7174d02d62d08e8e80fb0cec0e2405b93d21152014c2d1163d002e31a80291c5e00a402d823f0016074c7ae405b805224b4014805b0b0e01f413b84cd0282056c826407d821e00a2038c58d03d20b0a02dc0290f6a016c137825303ba015c12a825100e1002e0058e490a1501c6830802880b73d74014c00b00523eec038857704e202d403e80710aee09c42d780290016016c44d87070f9a267c08482a7179a126a084c80118be453c42880690b4e1c6c06781750a96068445a86190706115a05ac1d3228901f6038857704e216a42b585a70aea002c05a8f4523ce259a038c0710052002c21390cc80e301c40ab82410052002c21381490e92186a038c00b00523eec03881cb0052002c03e8427029501f603881570052002c2c3826f048602ec0d88deb084e04240a4849d080e01f20d8c6c9084e0be48444071805206c4138800b1f76142c8248fcd084e01c48f281f28363288453240b3883e1fe2014c00b1c9202cc014800b03ce08fc02dc57704e21f3444d871b00b6133c383914f02ea16bc2d685a71076011c2aa836f116a0d5438c88590a7a08e437e405b8aee09c4139805b0361079e05980290aee09c413985a90aea002c28581d307b204c408485cb054e0524763899f091e31bc1818efa816700a42bb827104e6002c0f387330b5215ac2d38575016a3d1417f83890165079e0058e49005215dc13881cb0b5629920e5c1d30a1502d642b8f8d016900a60058e49005208740f381d3039608dc005859f049e17f42c383d91812287482f824f0b0e1eac2f74217987609d20f3c00b0052087482f8029001617f410e8b6909f606c631d85de805300a411b81570362089c10b827704e6226c0f3421783622da411f823700520f64455835300b6089c10b836686a72da411f88ab036200a41138157046e09c40f3c07106cd06c65b481570052002c1828f09032a0d4c5b4823f02ae00a400583051e1206542cd82370b0e22ac0f3805b04de0fd40ee81b10291079e0058303060a055c296827100e2357c522402982ae2da40058029164e09cc2be85711fca02ce8f38f0880532da411b815706fa10242b6852d1fbe002c12083a500b6226c0fe83df04c2141c0e78fe305b21554882833303ce3c24879819503322adc69a80b3005110265b482370a5a3f7c0ab837d047e002c1d2850707eb09bc2c38deb021201f21d2c00b144209dc138857d0ae20bfc8f38fe5091d079e0f3870318b10df600583f5081209cc138805b1f1a0e94018855506f91026005859b0af6155490b43f5801608dc1fa840904e6016c1d281cf0a15102611b83f50016) (ReplayFast.packedGroup 6 0x9fe295916683a300345988b43074e443c5b4804916ba151443b89e7054629f40a9843b0d8e19b480b41358762167c29585830b52117c0e89015090e1ce421285db07b63dfa087c59f0262176c087851f026a0cfc78441478a7a108c0a342038a56105409884fb1e4a1444850814483af12ac2958f8b217a0d0c15380bd04a507462d485fb0c36172a0dbc203064906d61088eca801b003427f84fd09c500360da800d0a02076a006c1b503b6133c26684c91afa2f8c7c58f790b320a8c7e58e49082a160463a800d036e267c12180db148a0d1482e81d1241641841dd8d2483a33e2c1858be30372059c712890906d220ac69c877510a506de028813d22a906d67bc85990b0201240db8501036a39247e582a30482155c2aa920b088607440eb8faf04fe18b409f906084ff09fc48141d783f218fc010874d0b5e02b40c441d19c923cb46dc870b00023c64307882f10d506d62cc81b70a023de40248e491f960a8c2ef82e5054e1554784906b036a04fc09e8d170516421433741b58092240c2cc886f09e63ebc0b381d71f46197c18581b50696074437845df836e140402485991f963de41518e490b020a9c1208f0910de177c2d484610c71177e0248903088605ac2ef9003027e345c0ffcd4703fe35222efc049120609fc279c1f9050a00840188c92836f3de420a85990b0201240db82a71c923f2c15185050e4a267c2a6830d0922090c89680db0b4a13cc2d4920b2082132c07e89090bbe0d2c0e88ab48bbf42041cf85de8edb0b2c0dd8f128bbf279458683c316c229ec5b286a30b12484a279c5051212177c0fc87710c7e2aec27945dfa43601b22d2c46f0a622dba1a5c1ff040606d2117c46f0b49081640781ff040a32fa0dbcf790b3216042828e491f9635f4151899f0a9a1244121912d01b60d2c2d48725036e176c0a0881b1f4642842da8531068a08ba0dbce490b323f2c7bc82a31afa267c2c085050a9a44b412180db06961c94141813b02560a140db85df00c11c9625587248697124418685990b0201240b587850bb605043b68fa312120d2c3dd912309a216b431f806d0cbe45ac0da87c183fe07423ddc53106d642842d78e8e8f0b04ec142890903ae3e84036476d8b0216642ed87258a4a0032378ce2b129909fe8de806d902609fc036463f8c7e07e2337c66f1a8e21ba31fc93f2101177e16389e5161a2ad45b08b2f14f62d9425382490f8914de16c82e11e15138e5ad80498016012221cc3291b4101262ef84bb0092022c00e802b01121d143bc91b3037e10e473d87291a8e19e408e44398bbe1fa4024418fa2ea052a024c18f0bbe01241d7c23f13ed063e2ef80491266063c45781bd135a19e44e384d5133a274219bd0e5098901260c785df009208fc33c891b163e06fc56584d5133a2ce2024c18f0bbe21fc19b84bb03b60a8c13c817108d20a9c7f087fd093609047848c4908fa0e341c48c510a360124316852d0e4a1db43a38ca50e32141c01984f91f060a143c2433789aa0ebc21c8d5f10fe0a8c33c833709c614da19bcf390db20cdc31f86f10f76297a378c4a5097e1bc4412463f90ca1f0442f4537950a220c59b91dd163910e625d850688072a144418b371eb62d4a1d7c87f05462a1c48d898d110a19e458f80ff1296194436a8fc5059e2b2a19bc66d0caa192442689531592100c527418f8bbe279c42585df0c7e0a9c11f82a304823c240c7887f12fe2c3c4858a7d168e2d9c2918c330a3a0c9c19f83371686286419d8aed1f8a26dc36790e5082a3d9c07e84392276224a0c7c241054608fc23681110a6e063c0c3852d075e239c439463f9096177c11f82a312fe21dc53e86f116ce12ec31f4859963603fc44043af83220eba425c5df16d1211e07f88ee904b259407f88248bbf1f242ef48438aae3292419c1bf037a24822efc00b0bbe08fc724909912122c3459789e5156a208e0df899c903f0bd4851909d0d511eb64e5899d137d1eae1d489251f691ad64528827037a24a22efc5990b023de420a8e491f96002c41182a3103e1eac27f855724161ad43d684a30fd6162436786d70d5620cc54e89a30bbe291a419c2cf133a41ec59046b594b62c2457d89bf15262c0412484a31dfe1ad23d5ce490f55208e40f82a31ef2002c2cc8fcb1c9210543d584ff104620ae4238a9d1346291c8ee8a929047208c16784c50dae1aac16790a30792474c43048238976076c42e8a5b16122bec4df895d10aa128c17a86f10db212fc58586490a46043c723817904551eae00587aa903f002c25d89768f571eac586481b8b32160401881f91a61204e13f8cd6901f390c1018cbc901b208c746466f85ca203417c866f1a911ad61d386b48ffb11a44fb898d150e070412487fb129603f456a8187011e05341158c0705311fee328864b0c0a3f9c11591df202d1fe612d9118885710ac7bc47f39ffe1b4a3f8c45d08fa126a378c1c10de11f1620b8c248f830e8420b87c48f77267453447ab92fa2cbc4f287ab15691eb655889e1165625e43d5c1c113391e760a98a4e8f332b6417a8af48acf0cdc28e418fa2ce11b408881870a6e18b40a082a3031d07d612c81f51ed106c62348c5116de159c0d847918c5a3c64029836e8f1f04c486688e302891e1e316836e8f0b2fb45c38c0110362f5a3c1c0c70a9d04b609681408edb))) (q (q (ReplayFast.packedGroup 6 0x474060854f0112022c3bc87bf18f236dc3944137817e3c5426f4135805e00ac00e802d20723d62006c00b001904b642f82ff03a6111c6c240a595b2105c54840218ada176a006c00d025a14cc010858302ae0a9c11e82a304f202940b881b1194a35940b3862d045a1c6c86f8755033e4174346861d050a3ef43dc40a5801a008409682a70a66160c0ab82a302d6071c05284a90b3a08f409b823f0cf21f2411081f9026a41a40ea868b045a080c102812b050a00dc18084f921c204ec0ff42058952160c0a08fa3214203bc838914f0e3620ec5c287068407151c7f541f98a66133c5ca8234814b04dc1b8823d047e119c05284f71e32126c62f871b0242083c27881a310a2186403484570f99071e11f87c90a1104b6010800d047e1392010c12d0042071c37a40218042071c277812c838f39240e3800d03eb08fc5b441d78b0608ba0e3c00d025a160c01084fd0a023de420a83ad054e3bd40b38061961a2bac90d8b61165e2ad42c4806082cf14d4053846f16dd049e11f850482270be41888d508043003411f800d025a071c0b38113024e059c01081c7025a003427e853303ae41a4345813109fa07d47d184bc83eb075425484d307be160c01b8f7f01be38fc0578f73069240d427488510e2a3d3c2e782fa83af3dd427e86290979049e093802082cf00840e3800d025a049c0fa8131024e059c15181270952427c27e853320d2075c1d983031f4638d43128f190979075e29984a9213e160c785821f0b5e08b41b741678952427c269859f07be160c13c82d90a6e00dc5f88217043e0ed415391f91e3a215c11e914f0e2a03245928371060a1824428868505620bf2093ce490a11044e55d81348043008409684fd16d1008628481c700423e8c09684ad006a00342998583022607e409384cf0d160a8c01982a702ce075c89f8bf9057a116c238905d177d075e011803503ae16a46a180e683af12242388bbf10d63d3c8b54127804614cc8d14113801a04b42998021095a0b642688137045a0ccc1b340218a120c2c0e3800d025a166409381d7004207540898f750405044e29981f9046a18b44848ab50f82044a101c2a3003e00840fc82a702ce0164029890907f621d20ebc2e70405049e2cc800d025a0294093811d0062075a052c53303aa029411a41278b3200347858127040704d401b81d783f23eba093c1270912133c31481d70e2621ac4e9874683af131c26785990b06206c12a41d18b3e3c2c2fe8036838f42645b44147838e0c6418f8ef0826f0a9c80441358a6612bc0e684d0825b138c11f800c824f16a42309046815f167c3fc406f958a105c58d406185ea1022006c2030b06003413c81d100c205c4234874b054e0a8c20a8ffd024e1514216899f048644b424980db0b52482c82081890b4a01bc29280fd021a11340578a99124a0a040ec891b040a067c30e86610522263458f8acb150e1db457c412788f6120462880db019102be5fc8c79028d018600684d5001a080c05784a903a2160c27d8679025a075c03085b50b5e41a47c58be30d161b3489780e797fa0502030c00d0406074405784fb0cf204b40eb899f1afa09e424f849b082a44b40308fa302760c1c565821d026e246c12180cb0346450430e80e71f7a19840938291131a2c7c09a888480c313ec6be849320d60a8c0a0868300c23e2c18381ff959608244424061895216742c18061096a0a0c82941d789f60a8c7ba862902961054163891b13ee263458f8a87110a06ec8ed412d801a080c05784fb0cf20744298812d20d2226c3c4412d89f6267c29884671afa12a42c182d905c20c1c0eb8f1d0259075e2ce91c111563a3c5ec8f26825b16740a082850b6e407c27c40af801a1354145800d040614ac0968679035a0a9c78481d1054602bc3668f751f461fc426881290616155439b882d027204ec1c984f508e62a9c42689ad149e3d6c55640af85160034101852b069604b433c81ad054e3c2405782a303a20d1422e816b03ae180c78c862706d2008c094830b0aaa20b413f828903fe219442f841710990a266aa885f109a35cc42d41d78cf20a9c22e85af1e12160c0a58141092a04ac14482830e5a075c41683f283af160c0eb8412835b14ac89c81ad03f10d1624d8bf9093e14ac33c80af05463c241c4839108fa0da40b5834486d3180c09e86271a2e1cdc26843458a56160c1a2910b03f241742db43458fde133c63a827f07f6213442d8d390ee909fe44e8819122a246413f88710eae3522096c203051614ac006846721760d14801834b200207841c4812d1e110d2e14580bb017a3c221a2d0bb0a56160c3bf8f2705b20e245e4863285170744284427f9032024c46f4203840601240e889ed130e24440dd82a31502142c6af8b7103ba2f82101c50703a31f2400641b58a4a14620c7cac5166a2c6c56b8af4828f2b2c4c68b3916f22a1c5bd82f5036904d60dd8792821f400c0c7400d801a01245ae858316d214ac4bf89e70a8a21dc0e8827f16c6051c485813503762c3c10182a301fe29f484386510ca61b8c355810f07862d9c2ac853b1e6909fe006804909f62d720a3c00d168601245ae854510ee25fc4f3890b054606ec0a38b0f040603fc44b8f2b210d07460068b6900922d742a2887712fe279c59881d1121606ec13f8b0f13861e4c12482a314f9) (ReplayFast.packedGroup 6 0x27c40c78380845701bc5a7816b1476002c4f88109110226241158a8302a60a740e68666845726240848881001627c40b58a3b0b56012457a8093122a20740dd86510c0a08aa107c52b16f1071e213904300de2d3c9068af5038e2a0c08488810b06002c4f8816b147640542328b1b07462454146848505962b120e3c98902122204049800b13e205ac51d8153038e119458d8c05039a184a0e3c109110205ac51d862b08e62dd433c8b1a831f0a3448a40b5800602d4850406f8cf226242468b3502d628ec00589f1048e04244408b1b00de0df43c9410986d22d8c23489890ffe063c0e3864b1fce083c084852715aa3d4404f90c104a6147c8cb8de0841f26245bb834b06ce2a0a0e3c16b1476091c0e3418f96c61d2c1078299166a0b7458d8b6d15ea05ac51d8989082a435c3568655031d0a66130820f16da25bc4c48b6305320ecc32886d5058a2bd44c4820f16da09844b78b6305320b7458d83b3070611a41778b78876705ac0c78a3a8707194432986d50d56130c2ac86d323060f0216ecfe116c50a6616391ab2125083e4c4820f16c612dc5bb898908d2199c1b38a830b56260c5bc420f82d628ec0e6c64f031f207448a416b85462a0c0b5876113e200343ff82a716f208fc7848241131224540dd820f1fd22ddc0a685231866159c2898b6282d70a8c541888102d6002c4f88249039a192c7f386530532054c5a7814d0d562d8c87b8679031d07360d5898905462a0c00589f1049200344b08914835708fc5bc416b82d606ac3a08b62835727c40d58b6d039a05ac1518a83001a0b745a78553029a3fa216ec2a31506003444082d982a63fa20e6c1bf122906ae0b585a705462a0c00687ff0b0612ac00589f103560e0459a8f7305b204a403e81cc85b300343ff82c705ba0b6458d885917e246d45a7438191020e0416382dd163601bc1c24381910204a45d481b9169e404c0a983a70c963d9c0d8c383087d06ae0b58881122a00341518a83131227c480e864b1ece06ec03e84ab0a4e1ffc15f81ab064e2d3c0a981b1087e2c6c1cf83a708d60f6c62e8b3517c612e21bec1bb122905ae5bc82a716ee22041518a83001a08fc4c48211048230fc620863908c22d3c0b5837c86d3002c4f841c7922a06ec132881d001a071a1b3c2490d2d042623485a70e8201244f88b6d0212029c2b281890dfa2a0c0a6800d122a06fc7f441098e82169c0248b6d12de01f40848b1b08d2056c5628017059e076c60d434b92622f4c5b643458b0613442d6857e8667133c17243019fe2375217ec83901fe287a17dcb0515c60b2c55642f981fe0cda164c3e105910b8614689d085930c4c6a986810d7a106a14bc44f20ad0a4604282c8851710d424442898a4e4002143c825126509e613c8990850b475c0ec427f90fe095213cc255127221fc4994255922224e44c3423d9db63c9c7a141fb84aa07ec01185f50b52169c0198035047a417212ac03503ed08f67a28fc31e9d07ee10e80230bea169c2d5823d052e13fc0fd8a0b141214ec2aa88b483f7008c2fa803503f61d3c2d382551572233c560800b22fa269a12ac5ab0b4e07a4468853b21ba000211ec5a90b5614045568545109a1e742b98207229d08be4af9018843b2b2c01ccab5007210c44f7850480732ffc1178a0d0072293400589ab09fa2b0c11e8f770ada234c13e86590c9a43e47cc901d037203f44a8821d029508be1178a0c8073283401c822f801626ac14688d2807308bc506800b135600e44a884fd1586234c0dd81e903fa39aa11ec431156908be7248ab50862413a01cc4fd047a3e344698039045e15242a684ab211d08be50684fd045e3aa211eca0d09fa2b0c01c823d0a9207f44d488d2847b14cc2558e13025218f40d58448845f07a456140398a723fac01c4217842e002c4d04217954e2a9410b8501153d087e2518f9f2025085e10b88c9154e2a9410f8aa1047e252476686d90caa366454e87c91405087e553915f153908763148286842f2324006828d1405083e0dd91ae83ab00340ea42098aaa3faa0eaca0f11aa0a344d641cd83aa073401b42078a561a2c31484d0840b017c02c8234840720cc44641ff99f633fc21b8cb683f32d3c51681e91201074e1ff86fa838f074c0e38545147d074e0e9846f0a6a029c0c490bb032631442b28c4c83a7074c38190ba83a716a402481c7947228fc51b8705146e2f4c8c541b181fe054c4a590ab17cd01262c18048833f0ea449e82c7080211ac8338b5d121603f468f89e7037e131436c86550cc609b40b3c00d146d05462738e16826b0dcc1a786ee817330747b083eb070246ec8364061803e081a024c5311e0100be1c885fe801b002c0068049005e13ec27e880a805f01242c1800d0116030405f80b7011a00bc00e802d204201840988e4909aa00842b78137026a425c5dc80b9047e07646964061801a01248d282a3011200740168061047e14040ec81511cf63d4c3d8878d0ef220143a287290ece024c10881bb1ad10546024800d0a021fa2030c00d0092469403087c91cf619e40b3406196d20034024808d01123de484c84151d8e14cc30384cf06ce05441d6806082a302dc060801d1e3202fc81080890056022c08e81510e6a0fec38b4151811203040178151011608243914049801a01243fb85991f721f620b3c02b003a)) (q (ReplayFast.packedGroup 6 0x3a3c2ca89c32421074e159822706160c248638ba51d460f7c1b88ea722b210dc3008f971fae0cba0cbc0e91c0603bc07682b3185e30c437d8f370dee0dc41c6830b1d463a9c1ef843708f245620acc00b238105566178c310b6d047602d805d16fe0acc1738531185e30c407581551e0604720aac08b05663d5c77d82708223016c02e8b7f05660b9c2988c2f18623c0a02dc15900b60524085c00511c5016e0ac8ea500b60c8c09c8cdc80b7056402d8ea1032e044409c815519ba042c4fe4197872a17ec7a041559d463a9c6168aa9216e0caa085c1591d4a0c8c1de83df08321a24726861d1761016e085805b07520564752831705e2103c2cb8ab68217016c1ef81591d4a0c5c1de841902721af40aa8cdc80b705647528317000a30bc618821707c20f947538e03022a042c0888197182a1e5c24485fb08be0eac6638db51562124402d838907223aa429d8ab3043a11140f5828882b3074c1a6842302b1074e1e88e9f02d20ef4211813f19ba01048c685d90cea1d8c1698ea1055e0b720b4c31f027e33720acc3d11d3e0ef40b48ea1027e27f466e8ea3063e01048c6834f055e05620b4c3d11d3e0ef40028311055a044409f873b19ba35e4020918d06aa056682a85d881f73c6466e40f7863617c46ea40d9a3661be2004c0d10011032e1aa856080131c3404b4005819639340d180051d4e083c6ee8622800b083c72681d31d3e036466e80410f6600142af81591af2393407b8e2d02e6375c02a800901da074c74f80d906ce33748c685d70ce20a3c05b843518563a8c15d8f57238a1ac42fd40f783a63a7c06c8cdd231a175c338828f001202ec07b8169184603ea0acc1d31d3e036466e918d0bae19c41478e4d001202ec0ba81591c5a3a8c07b8169086a30aa06cc28f03a6393400480bb01b235e410c817502f238b46eb80f70c6205a4027811d027e17ea147c0dd02e2074c74f8e4d041e0a0e66e80410f6508660e98e9f1c9a032c06c8d791f522f720e9c34b00e6074c10c814882b305e40ac42199c9a01cc3d48ea101b60c020e9c00501e6002207dc43503a500161ef80fb1d3e037466e918d0bae3d8460e8bbd1d4210140028e0283a730ac75140fb81f63a9406e8cdd03a6393207dc0fb082a00242b8857d016e014c10c840f056626bc7858f8e8433393406c8d7900a60f7c004820f016e0a0c2028ea10272375c0bc804317023a8c15a89af1f1d03ee1ef8cdd1c9a086470184051d42055430f80fa843339340658a5d000b39341ef820f019640f4002877a83a70fdc1ce8ea0801300241b4403b86e63a8a004ce4d0012337401d8381041e46242ec85dd0bc2179430f86a11a4638b40e98e9f051e0d341a88218851f083c06580bb17f6025c1cb8dd706e60a3a0e9c00919ba00ec10791890bc21a842ec85e5070202ec1aa8bdd026a2fec14e41598532375a004c381041e032c05d80d91af239340048e9f06aa05640b8817902ea375c71682990e7a3a8c21a83730cba30aa0acc0d91af2002474f8e4d17ba17a430f872e801300247508381017a30bc61882b303a60c1a004c0d91af239341c18ea50702032c1ed8e9f00120d341a88ea3056a455c14b84351c5a05d430587e502b2375c07283f280130dd472680d91af20e0c7528381041e44dc34e869b1fb23e5c2f28bfb1bae0f0400482f707f70f941f9c1391c050f0606c8d791c9a2fec6eb80cb0176025c1e0817102ea10d439e8e2c87b7393406c8d7906aa44dc34e8fd90cee302c3f08e030272375a1c1c0dd07020e0c75080db1c9a0c066bc8cdd06ea083c06583010c3a1a741d98e9f072e348c1a683511c5a086610c8ea28783032c05d8bfb012e385414e43b386ea0d541cb439d87be0fe41c2c8151c050d9e06c8cdd1d42083c065804100f21784350837506cd0e0e1c080bd185e30c41fb84eb17f10e0675380db1af20d2c726820f0dda1a74180c20f06010df60049188845708ac726436981b635e21b3c20f01960e7216ec9fd1d45083e1078ea506460d2a14ecdd7051f0a64751420f85ba02f414784e701ba083a147c2dd019602f46178c311d520a7474f8b9f05662e6414783df07fa380c06d8d791c9a0da46eb805d06cd0da60bc85c513690d9e05d80b7135e3c2c154429d86f2032c18f8cdd01b235e47268355159e0a721a5c0dd19b90b7606e809a858b04f4701429d97f604fc6eb429982e205d471680eb20e5094e6118e2c84572fec6eb420f99ba026c18f8b9f1d3d07361ba80d5072e1a747ec8ff117a1071e3109012835707045a341a795fe29a41c289d080ff003441b40658ae6427c2d485a70b56063c2998221035608d46b1807f0c5241743e688570e8e04845f78665034e0dcc00087150a1e08e40328720835716bc29984cf06de226c0c7c46f0b06029c29990e682d70a3487e406f835601ba062c165018901be5b1806f0a0d042626180b58d562a5a037c00b13e20424440898902d6160c0e3820f04562ddc2d384ab00de4054024846515ea1f1c42c8093016901be1158b770956083c0378b4f038e2cd41d38109110205ac51d800b13e226245418153031e2bd43e3809304a6213c239843b039a1b02129cb4f11022a0c0a983a713e22c6c42c8c050006184c30890f321421a9c7b380e9112e10ec1f18d36831f04241158b77038e2cd40b58a3b0016) (q (ReplayFast.packedGroup 6 0x108c6cf40cd856a0f7c0138dd7019a02541fe8e03136a180479e85e50bba375466e80531c9a108c7718bfa819b033466e842301bd03360678e4d004e375c0bc80cc81d30d6c5ca8c971b3d037e6cf8d79019e0ad4750837507be009c6eb805305ce0d3406f8ea51c9a2fec41f913681bf009c6eb813d1c9a380c5fd80f70bc5033e15a83df1d42009c6eb831701363a940298d0708460b9c6bc8e4d027a0d345fd8e030bce3ef44da4095800a0254067811c812b001475380950c4e037a04ac2b513fa0254787843508960f7c0138dd706ee03a46948e0281d3009c1fe812318ca014c173409593fa0f7c002834d06b635e404a8e030c4e048a04ac0271bae26d430085e50129037e66e80cf13fa0f7c0138dd7007a38b4074834d06b6048c6bc80d11c0605dc06f809681d3089c4fe8f0f21ee1f6c17284fd0de9033e8bb83231d4902e620289fc8117354c33e8bba80e70f841f582c51d49015600280550c4e015415989fd1d4601cc183838d19ba0354791869b0bca02e40458d788173009c115409597f63932045c2b300b242ec1734073869a0d4417380591af1016e0138dd70326393471681730339015674f8e4d00aa337401d82dc80ab27f474f8ea3069e0dcc06b80271bae31846bc8dbd02e2067483a8622807746347f68134804f009c7168e4d00763a7c0768073002e001402d80d700aa35e40238175181d01564c9873a804f009c076849d002d009e04580271d4200141c6804183260322013c03b1d3e03b47528073002e0c4c01383bd08ca0f5407780411c060f948a686b71ec2307405c8b8b22b23a9c1298ea28083009c01d80ed0bf60ef474f8ea5062601cc00290b71c9a38b409c8cdd0082034c03c85d90bba19d430f87631a460d3402a402780e6005c0028c3101f6033c6bc81e1004e380c07491132389009e0768ea500763a7c18983e5042e03b475283e5023e033c6bc82f100763a7c00b841108f6120c01380951c5903ee00280730e7635e4067c0ed1d4a00ec74f831300e60dd402d80d102220e5c66e869d02723f646058e02807703b400b813b019e3a8407d803b1d460d6424e40fb819e3a8407683171d49033e00b813b08ce0f4c1599122807701cc002813b212a35e40768ea506f60ac401d8cdd0272380c1f28e4d05ee033c7d9403b86f601cc002813b212a35e46ea85e10d42035401d80fb072d04ee076849f002d04763138cdc807701cc002873b01da3a9406a8323007503b60398017185e30c408e813b02d23a7c02e83d1056605645bf912301da119c2988d27234e12a47df4169823a04fc66e811106ee0dcc75391771d4504ee00b800500e61cec23381e1023a04ec20f83d113e504ee00b800500e61cec23381e1023a04fc66e813b1d3e0854088837722ee3a9a09dc073023a056407581971c59047600b813f19ba30c4750809b06ea03540888e9f07a204741a681cd072e134c34e8ff11baa45746bc8e6b06c6119c2678bbf0a0d04760888e9f01aa01cc0028b95224635e415a8dd51d4617841a891d8822301cc02d918d1fda1bba039c1711c9a01cc74f80d7033a18747f8918d023a3372039c01708d201cc66e813f093d01ce0888d791c9a005c0b880d7033a18747f88005185e30c4039915d1cd608cc652403b869a0d6c01d839680e701cc09d80168223005c0b881111d3e047466e8e4d027603360668f1b1ba904ee234849f1ffa1ea404d412399ba0c8c04d83fd1d49047600b813f0e95044608880cf1c990446023817106aa025c2f4861f033a3932085cdd5019a17aa07dc3511af103de7b08c1d05ee005409140e584361a7a06fcb7d22b1025682d8bbc80b700141a6835500ab1cec6bc40179c9a002c04a805b01ee04ec70180e50852001409f8cdd002e3a7c0208063082a03f46188169231a085c2eb85d9183a19d407d805503c21cec8e28cc3069a037c7168fc10106164c0858ea306ba411a085c671055e0cb461582d505a616fc25283a3112e09347d340fb9d3e46342f086a101a635e41d98ea113fa0e6475140f7812a005c74f816902e204fc14140e5956e025400b81691d3d025600b8e9f1d4a042c66e8321156e005c74f8005012a33c44718489086a33748c685d70ce230ac75183891f4a124204acea719e23a9400b8e9f05923a844fe8ea3012a3374190916b086a1e6a04ac0171d3e04e470183e3063a085a00bc00500ba044475080f7002e3a9404a8ea707c203ea04ac01700b603dc75289c302223a8418b821707f63de40f34017812a0d3402d80f71c9a04ec701813f19ba034c21981111d42026c1ba881507d63a9c0728017056a110c75184350cba3852072c4330073140401c4095827e337402d80f71c9a034c09d8e03086610540888ea100d2017416380fd185e30c489182ab056a3a8c043837b013620541f583ed07d22a4c1e486a31ece0ccc2d18e6b012a00fc8ae82450bae17647d88f610ce206a437385c3094e039421d833081ef044475083df01ee04fc66e813b070a393207bc3df02223a84752811d19ba03dc1a68e4d06ea0c6c89b869d1fb23fc41be82f681ef0444750831b00b6001489182b51d4603dc5c58d790d022e5430f8e4d02e21cba08ec05d000a3c6207dc217063603ea088c05d00b630bc6188b7f05660b9c1a6811d1c5a04440ac80ed01d2380c0e984a91f7e) (ReplayFast.packedGroup 6 0xb04104800b0a5613ec037808b0b0603146528473012a0664064c52b0482160c2db8495054636cc78c8207003e15ec32040c5841211cc2d581990a0213ec784806f0a8a002c2408095011502e61468a3c812b14ec201408b8a7622b2032c5010a8a42ec23382090a56160c04a81570b6e1c642ba85730aee01941a285c901150256233852b0b0616dc03280948157019427b409da1be0e4c2c88d2109a1026e25684d0812f160c3474095899e224402b88a88123247444f8889038222e2039c4610a5a025403985a91d86024419c888700b6405203cc279182d01ce296846106d608fc04a807300f102562968461067a08dc2a98701038a147406281630af230cc229809d0479022e296836b00f3036c800407382c244a402dc56905410156006800b1329013643282f51099012e07f886e808733c478c801f009e47ac0a2403d807a2c1c6148b0e807b12ec587803d09fe2c3201ec03d024e2572020c1fd000900f65868b0f007a2394110800b137e010450d800d054613fc52d8b09203a3e7442a4041807a2c1c472800b137e06f440e86510daa13fc3f58b08807b14045874027914606f449340158a6608d2007c9e7233a242a004c49f16d1001672680971af200140318042800b001406b80091d46021c00a800f13b100560208e9f0096380c02a8015024a013475440159d42009c04d83170029009e0048ea305623fc47ec80d7004e375c8a5803d2062337202ac0d717e9012e06b804d1d5229740138dd701c2010474f804b0009013611c8e9a809726d483683df222e3a82020c0971af20024751803b008500f60398004802b04f4752400580123a8c1b980051d4a009c6eb801519ba00f48df4015812e0102002cea7002a001404b809b008318b46bc4005804e375c753804119ba00f406980791fe2005475080971af2066404480091d460dec034800501920e4475482911d3501060768040808718b466e404180123a8c0218e9f0096010434d80d70731012e74f80091d460054750837b004e375c06b834f00760e5c66e869b0d3e179430f8bfb1af23e246de404180123a8c7cb80408087005475080091d46009c6eb83df07f22e2c02d8e0280830a2c6154015804e0fdc3d4838d060e0af400a91f100a900561fb838d060e008c01380051e3215440a04009804e375c7268015001235e200ac01506be0d740aa40159c9a010474f80d7002a0e1c1c48ea11d4e010c188819d02e21c4466e80e50dd900560208e9f002a009c6eb804b009a0f7c1fb83f91d42380c1ba83111872016e79f89b4809b012c00a8027185e013466e8711222a016c24a818717d2113c5ab405b809a3374388804b004e15040c384630332122a026c0411d3e46342ee861f0096393406b808d000a016c064404b9c9a035c0d180438c32010c02580411d3e18747f8918d19ba3f6475380731779012e4fe8ea080870f7c0208e9f002a3d8460e8bbd01be3a82020c0271bae010405c8d7880830164002835b0156239c15a8c3105ce053c0bf4015804e032c6bc8095009a00540208e9f06b6010a020c0d1019635e404a804d008238b475280271bae0014055835b1d3e0c741df841d004e375c07186b90ba203a45dd4015819635e404a804d00963a9c75280271bae001475083e1002a02ac1a6835b1d3e2ef433987e0802b012c7538ea51d420f840138dd7008238b407180cb1af205c40458e9f019e005410b409580960254753404b819a032c6bc804b014e009c6eb8ea506b63a7c1df831d07ba01047168845004e375c074c1731c99012e0138dd7019635e4066835b1d3e0f741a680411c5a038c002804b01a202a2025c0271bae3a941df804b063a013402b8cdd1cd646342ec86750ba20b5c08281c1111d03360138dd7019a3a7c1c480411c5a032c6bc8ea501d2008c026834319ba10d41908fab1c9903a60668e9f019635e400280ab01a305c472680271bae3a940208e2d01c61752066c0cb1af2001461788e706b22fa489a4041811a00140668ea707120102066cea5019a393406b819d0c461a840688e9f002a1bb2068c0d7033a188c350831d0dd903360658d79012a3a941bb80271bae05c4388834d06b63a7c1df831d019a0e5c34e86890839033606b8e4c8197009c6eb80b98012393204bc0271bae00260bc8008812b3a940138dd719ba00f41bb91be80870ad48328f0e802b0c5c04a8ea0801303440138dd70086025c75280091d3e0c741df8bdd0196179c00a820c8013025c75280271bae010c00280b91d460d441b980090646047205cc0cd0566025c75280271bae010c04a80b91d4e0ddc00491bf069a3374787805320c902e60668097004e02e40a240cd812e3a947508e4d01a23a245c1869e812f03440138dd7008603a407783df01f63a8407b8e9f019a04f47518e0306a226d45be809681ef0dd407b40fb81a2009c6eb804307fa380c06f80e10c0217942e88bdd012e040c74f834d077a014c5e740ef81a2009c6eb804301de3a844fe8ea306a20dcc567809681df009c6eb804306ea03bc74f80f786aa0c4400440ef81d203b6002862681d303440138dd7008633742fc8e9f01d2375408585e106a21a8475180cd13fa31b475040e999ba17e474f80d1013602541598ea3061e37b41a88ace81bf009c6eb83df07fa26d470140cf819e001401380e8819f))))) (q (q (q (ReplayFast.packedGroup 6 0x32c48440d184c20752067c563100216b42d7874d050a08b40c88b6e819b02040d240cb92363dbc39f8817123639243e48fb9086227bc47988bb0ada244c33c88ed07423db4233845d11ba23fc881847516ea090c4608645122e1a6436140c991aa032421888ca8193002c45088d51ef222c4123858d1c9227bc10b88cf11a6140406288cb047e080c3e783a10cf2231a063c001156d0316062800d140e002c4d2828d119903160628a490192253400589a50546281c86580c514922afc55e800b134a192c32b82a3140e091c2c684ff15721d6c46640c5818a002c4d240c5957a098455f8581018e031406481db1832210c55740c9847e2af2063c849157e0314809864b0492031c5038657157a13fc55c827d1199031e5578f79082a10ac7dd8a950f26085a062cabd119a06ec11f894c8187388c51b40bd93ce02e64f288a7134603144f085891c92272c28089df017a02e47e589b30ad619ea05ec03d059e272c856881e8173128c7fd86cf0d96018c4f1803d2132263a052c9e5018e278405289e71256148c28089df1346229c2518ecd0d9e1b2c05e80c30a3214e405c8e491395030e4f3850113be25dc4d1856d018502f606389e7044e14040ed8977017a268c4f08e491cfe0bd44e540c793ce031627f89e4818739247e587ac814b02944f240bd801a263c4f3892b114e13fc4f08e491396268c17a80c3017902964f380a509fe2782052c9e7014a02f628089de8173163c85240a5897622b4495853b014a263c151804112ee0fd2052c8ad1256229c76687dd1bf5027612481c12026192c7f3869680f700340074071801a0a3451f404194fa29ec2808a7d00e216040208f1e80e329d4038859900f5025616681bf20de198a038c8bf0016265c53e84ff00e229da03dc0411eed01c64fd8e8b051a1f52020ce4914c610542178a47007a01c40208a770d52163c17a88bf00f629d42808a7a80f70b3c84e4041882a00f41d083c301fa0102038c00b132e291c01e8071117d010645f8e490082298c2178a47001600f44cb807114ee01ec4fd808b83fa022614681e9000901ee7248a630082291c45f842f007a002c4cb807114ee0bd42c78415001a02242398c0d18223d7c6f182c705960b3c07f807b14aa29d441e8a331e3102261538599001a39245318041148e22fc217803d0016265c0388a7705ea1604044808b1dba11d4535920b208208c42ab89c081170034186830b1a4202f401182bd1e3220dc073408994c6291c53b82f5107a03fc5e58de31bce1a443968475236e072c535407189fa208c53a4041917e3de47bb89ef13f615c453b827303d2265c146804080cb0d4c4324063a14642e47fc404d801a246405c88ac805b111c049918e8003160c29581570001008628085448003013427d850100020194104806f0a8a0084441885b109a217c436802d0596441c37286a701110086280820900ca13ec026806f01160084038806315920bd459b80011b5501c60388b0511de089450f4071812a0bec165832911aa01c45074095813a02540fc8a2d09b21b74326800b02d6277204ac53b094e0ca404a409d8a76129c1498901012b441c6e5809d0dd205dc87540218a0213ec03182f1009a000401089cf05fd008604582090a0213ec026806f00ca025429d84a700422ab40f98dcb02a6316a010c2090a0213ec026806300de022c03280010042002c416800d05e20bd416582a3139e069c1ab831b19f5027619491111be6441a04ac00b001a2d4c5648b1d115a0b2c07f91b505462a12045c00b009a01942808ad315c60e8c27d806f04122bdc29d84a711be16244dd808b142e07a412381f081171404032806309f62a443cc82f10002273a044d07b082a1272031c00100c6127403284fb01120824295842706160c3401a802301960272044c0011b560542031c00100ca08240318371068e03d2031c555009a13ec280800100ca0824295849b035a022c04a80631d660354044876b1d55018e7108063099e1dac7488e65040200fc069874312e5018e0318e6301aa0222031c0d300c6022477690df06920d1c1d28033018e364c8199165123e05d471e40958116019402684fb0a5606b40108209198a344c6868ce121be1dac06b806704760e946818c8b206643fa045c065009a13ec0d680011ffa0084043808b198a344c67080d700ce08ec3068351069e322c68180db1729022e10480650a020a4c0f9804d09f606b401080010116051c75b84cf04023a4a045c065009a13ec0d682090a0207cc149809500021274213808b00dd025675c8201063e3a542678ef2811714041ab84750a762d4a044d18d063e0bca026c001109d00b6441816f10d9008634586290002127409f8277027a109c03286791ffa13ec280806f041214ac86f862d0b061344250857b1a42008469780dd005a007c78c402da1a604b40b6802d191a075408982cb21d20134778402d91be26ec4ad8a17033602548bf4001847e00b4045806504122d5c29585830112140427d854520d62fe400081990b6e26e424a80a5001a03248f940a59dca364476f8ee906a2029417f4089805a082485f84fb0f0500b6160820900ca2d5c2808545047e022400e802d001607643e987b1100a1d143bc872908fe1d9a045c08b09f6140410480c48197002c82540c58ffe14ec402408b8a02) (ReplayFast.packedGroup 6 0x3a2c3c988348123162c1658ad71ebe1aa42dd86870dc206dc26e404f808610c4146800d047e28d2007c26100e20a34006800f047e24ea007c00d04c2003c146800d147e06ec13080011472013c50f81d5059e10f4872899d05fa2b3404840af885e010a027c3d9001a19e4007402581b2010c071828d13ce036402180250122038c14681d501de271c20b80af016620c42c983a7001a03b407e88970d461abc23a83f1023e052402791031e3103be33c80ee8167038c06c828d0165009606c804301c60a34012883101671d2c05e4025804a03644c980ee804b038c06c8043012e0a340ea80b3138e0b2c0b880ef004a0b941d78081021e076c13c8d6c816702cc077c10301c70364021800d001e036424e80d90086038c04884810906010c00687811e12003451f4025959a000410e849d09061204012814b029236b42028679238213d2012c0dd0049038e06c8105093a038c08280d901f60f7c006874b008620e407681e7009e03ba082c0d90086059a07dc043001a003c021800d0002087420b8679143d038e06c8043001a038c50f867901b2010c03d40e381b2010c02a800d147206fc4ce81d481b3003420a80d91c9210bc21880fb020a28bc05e803d140a288c0df82cf2146038c35488350daa13042ad8792820b0364218810281f7036421880fb02070a3405e40fb81b21404218800d1469036603d80d901a20a34006842d084e287c04880fb104628e207dc00100e103664f38427012210b40ea89c701b200044fb40d98a1627b411f8279133902be06c828d001602bc072c043086202f206fc12f055103660068a2d001a010c2188a26818327545148b45011223e205bc847115d02c648080af801a28b414689dc812f00344dd88df051a285a038c07113ed024606f82e111e901c6038891a810f11a40c486f318a102160538ad481073b346af806e810326ec41880931265016e0dd80ca80b3016402d807d8862010a02dc059015e01f402d880300b22fac37586e90cda025c048878b0f7a16ac4dc407d80b202bc3a1805b10062fac375864900fa1d94297880880fb020404286d080b7016c291880880b7016c3b2805900fa1ddc3a185a70102021476184650f7a02443238229101206f400087f480fb098428a805b0eca02c42d3807d0e4e01640418087010216dc0ab84650fa21afc3de40b1810202142c385b10b0a160c3bb87bd0fea0244323876e80b701f439380590102021432185290f7a024433580970f16159405881570b0e016c5d6877702ca471407f8bc681631ebc3938083010e02043e88be70d8e185c60287770cb606cc25084ab03721fd41688828812f020c042829a812301f439380590106021c04086150d8a30145f3877706c21f4203ec07d047e202203ec09110061d9403e8059012e02be3fa80011011025e04080850ea502463a1876500b212dc3fa8469037a20240428fd305de076c609407d80161dda02cc0590fce1f2c72487c3074e020c043800b087e02e4363866d0ebe0104151877d00fa39243e1407d8b1a010c20a8083010e0e9c23a84410d821a9c359842f07de1e5401e82f52146025a02cc08301021f9c2c0804300b2002c05c8e49085e1f0c3ca803d0a2a442490584610e3a1e8c602875915ad016605787e3001608fc28085810a46482c02184ff0b460244230833d00fa3b6c7a6828900b202ec17583b908424732048c523241602c483581db0b52020c0438081010a352c6c08d871ad21a0c22880911a7a40fc13d8d768163148c9058083010202140068d81016238ca057c00b010e021405c80410fbe1d7c33486e30a2e2fac04bc11b09fa1f5a029c0e5017900ae04680c11c310076159870e802300ac04b801d1b92108c62587a7071a014c18180110b52425c4c9875c80233724181859f0752161479891b30022371c2f74053989637241c685851f9e0c242d785c08057014c0158423130a0ea463383d5022a16d48d14053805637242118131012e2f148a18fad05663b2401b8053028500ae2118131075214d49078bdb05be181c04b801d0b3e0ea41e8840f23920acc1c690c705d200ac2d48993212d00ae1d48585005636d204bc01d012e30dc09884231e49025e2b9908b00bf0034019cf1d106d0076724857b003a00cc84591ab1b92108c02f84fb054e138202fc50906063c2c05b878e8067261400e825b049e15dc2cf83a90b0a108c907840707aa03642da8b8e803b135400e825904b604dc7c08036803b0964699805f00b20074697842116d10076011801d07520f5c2da82050bdd00ae04b8133015e00cc00f80310056167c80d8275071a3fca04bc25b006200ac01983b5003e00343b4813f0b0620dc04b81d081ef18ec6cc40f5837e06ec4ab40e9837e0b4413486510ca61b54084402781d2009c4e640e9837e03a2036c4171afd005e03680171d0a080467f40ef8abe3c62076c145029632e4076404399e23de46d980dd008503b63168d5481d306ec4b540e780022dea072d0190081038e0718cf11eee288c2ca8a3101ca28d4035803d133a2812072c04101c6128c3f584bf0d9e03f42c483c5073e33c40e18a23074200f2071ca05085e10a401e899d144503862da853e81bf003451240d78946198c0df8f9e816b03fc0df826d0bee02d432940d388de061c83e862d2192466c2148cb88197)) (q (ReplayFast.packedGroup 6 0x18c00380c080c702e404c8063015e00f2031c063013a030605c88f680c702e40318a26813b027401c82cb077a0d34005809900c6031417280c7047e13fc0ed81fd01821ad473e40c781722d02062c0b90132018c27e81fd000a07a459e40b981323dbc05c409d813202e47b7809d018a2b6c04c80b900c6034c3998a6502fa458a062c00b0132140402180b900c608fc27f81fd03b6030435a8adb01a63cb409f8746813b00fc05c87a515b5018e05c80990162018c15182a7018a075c6288e970139031604c80630a022d02031c0c509a602e404c80b1001600e42828f2d00c627544d882cd1ff21b5c35580c7137a3d2c72489c8818f00e4005806313aa031404c80b90162134c2828f2d13623fe436c8655054600342158d1d01f5018e04c80b90162031426985051e5a0a8c0638a6d14a6018c52c842b0081018e04c82a3018a00e40318e4914c1031e04c80b90162031426985051e5a010c20a800d0072031c56e80d12026194c35580d71606392459140d7813210ac59d40d191f203142698505037608fc4b840c7813202e405880c509a61414796800d0072031c46c82cd165a08fc41340c7818a00340df821e818b02e404c80b10546002c00680c5018e36e47968b511692276c5388f550195031e04c80c50546002c006803901a213fc5a289d714de23ec0638ade81a30314151800b001a00e45a489db14e2032c57080c7837e1a92062c0990a0213f45a640b180fe47fc78e409d81b6146a04cc00b0162027404c8b4b001627740df8900813b00fc04e800b13ba031c5718099169602e401c82cd16aa0314539824903162d4c6b28b42818b00fc2d5809d017241145a1409d968625d40688a7316aa00fc05c84690016277404c8b4b01ae027406240d7801602c2068cb55007e02e404c80d1169503261668038813302645aa40c796aa032401f80c714e6035c516824b16aa14b405c846f05de3c145a984a5047e25d40f686670d7600e400589dd0382125c8058b0481af2d5406b823f12e9035e01f80b908de2d541778b530a5a16dc00680c714e6084462040c7807e02e48538931169502e6063800b01ae02f406b80af007202e4021841505460034433803d168201042808f171675035e3e480b8818f031c11f8b54819302645a540c796aa25d400589dd017200341518a73168600045a581c12026194436a80c7013a2d4a063c001169625d40418900817302e45aa80c9018e02e406b8b4b017221b4582823f12ea0704089c0a505f1037616891e30da5035e06480c7017228b45a580d7169624045a1864322fa2d4a06bc0b9145a002c4ba81c10162240487c86510daa3cec0418b52819302e45aa80b90131031e00589dd0173010c21880af1c9200e400580b910ce289c01e8b21048e03fc03686ad0caa099c00388f6818b0bbc5a9409980022d0a047c31f007101e61918038807f00fc2c185810b0e142c11f81db01ae160c2c381db0b020374314862d018a023a01fc079007e16cc2c185810b0a16c42c3850b047e076c0638d2705ca023e04782791755023e047858112b500fe04780390b0616042c2858702222e44172834d0a1608fc2aa81db18d6307c0648379007e0262088c3190071023e2c185870442076c04785830b02161408880dd0c5218b406281a117650446110808f0192160c2c0858701af09e45c340c9807201e42d985830b0a16c40638319063e2ed45d98d2705c9031e01c85830b02161c18c831f0646031c13c8c1e818f036c03c85b30b0216142d889fd230a0d9463180ad20d610cc011872a811f16cc03c85b1011e160c2c280c705ca349c06480390c520c645c68223170d031e063808f0b6616c41b785830b0216140d040c9983e088c62340c79836088c621407980f216040039199121503162d985b10f210296167803880f3464c2c18587047e076c2c080788073031c03e80c7007213fc55a40399562031c01c800b018e010c08980c508620292062c0c502260444064820321b2035c36c86552026031c021843100820a8c5024113847e0872045c4d30115044600380c8821727f428f84b11a41031e063821c8213194436a8082818f031c08440d1a1de454420a9042818f031c068800d047e254c06281c10216293c809809d0ca22b2436a80830191042e15180d1847e254c06281c1141e091c06890f90ca21b540648ecd00de357c2e68ac88213002c4d6410584ba0a82081cb73110a2b9c3c940fb92ee03be05e9013008103b6902843281c72cac03e806e81b30b6c04d40ab88ce02aa059c53121d9016602c891e81230164306405585a206fc00380e90ab6157426190b90da5013e7b3815303610096485800780aa013c0058007004a11747b689f680ab013c00589e5000f002c0278055000e0394283400780aa001c007c23f03b5001e27f81d500aa013c4f68779004a08fc499800f0a8636bc0038327067e025c16683e70dae1a54880883102ba3c22007c04f001e08fc499805504f207544f680250b5222b479c86cf1fce07b44cd8073012e0b34048867908ba155c172879e8123013c4f340558016013c00080bc801f015403e800e80ab003c027800b0171003e0078054809f003c130802500860a340068e49015e10c401e804f126e28d40dd828d001a281451185a90086105427f8a3120fe024450980731e5a) (ReplayFast.packedGroup 6 0x65c06241938332069c0d64187810e07d2001c6cd030e000a0b2c17f03160312081c00b00be062c543824b0206246c239849903aa10540dd87931671040e3db8b3913ee059c1d086db150e0f0c08186a30e123f9c2de81ed0a7205920c3c885131a024c57c41739286024c52b415d814a0cda056cf2f0099017e33c807d00be057407f80ad163d0576005807d015a27da02fc05f00fa02b4442412d833618aa056c67900be002c03e80ad016f02dc40c40ad8016000403e823f03b619e413c80ad000e047417281a11cf902b609680ad00be20042b580fd1f722f0c442412d80160004056805f100215ac33c80fd1f7208fc0398bc3025a0a1a056c56b015a0004005862d1f7208fc0ed82790e8d04b62d3804d0b5621040d58830815b18b402f88010d1a15ac38d81731f72221202fc469093603f402f8469030e2b547b784690c5a036c2d3900509e21f3442b850f0099017e07e8ffd08d2061c0c98e7b1e1202b42d58f85003e017c7f240ad88d2061c3a58415032639ec784819d048200040438ad5023a02b400f81b1025a10c403940db818a036c118824280bb01cc0df83af04f100b6000890a80470624280806f095614ac000815d047e15140d1801f0046084c02e80d3031e027485087c7005a206413780b7000500b63e384ab003e42840e481dd025201444f3802d03be2b4c50b885b03d203fc64a81d11bb5077e03f8b0e805b28dc0f48dd9005a35ea0eec4cf03ba436c4bf41dd946e07a46e78d67005b0a1c016887680bb008c00f862f00ba0b0a0d1c4ab047e0afc0d481a70a56002c069818f03462edc696415d8b3e05720ebc9bb00020324039408380e624cc04188ae83ab0ebc4998831217626ec4fb800100e6126c24e818b08ca10544e3919120f61aa436a869322020c9c19488ad1b5e01bc76688ae80730c9401c41d3862200e20e8c315007101d603a8038839b0c8401c41cb85ea00e20e2c43508e1070e21a8492837b10d41dd41b7886a123a0d9c435069106c621a8f8282db10d40b6406388aa018a0d6c45900c506a619e8062834f0d0403141a58672018a0d1c44b00c5067623e8062833711ec031416182c2018a0ccc3b700c5065e2318062831f117c031418b88ba018a0c4c3b100c505fe2d4806281df0034077417d801a22f2074c00701d105e60038f5482ef001c10540b388d602ca0b7c59b0be505ae003896082d3124474c848e805b0884016403f807e3f3a0b2cfeb0099025e4dd80971f31044e4bb8fc681cf239c8304095a1ca444426186ad0ab643d2026c04d047e2dea026c113012a05945b3804d00c6152c073411396ce4784073c98b001622b407380730382059444181131639013600588ad1316039c03981c1012a2a14026816505b2220a026c00b009905965b3800b115a262c0738073038202545428469029e1fec809409580160252073c0e716cd02565b380e716f6246403988ad16ce16ac08e8af7007202541518a3c814745cc051416397a624c4039415d8b56095c060413388ce04ca0acc00113cd055e43180ff15f9055623380d2820301a4080413598e6018a090c46f0265033e09a8062814f114c031407f859600e2034c23f019e16a403185a702e20554053815702b21c6c3e6807f0d1a21ac36f8437068e42d45158371024222d4034823900b10566067862d02a9055e06781550c5a078c807814082ab16b411a40cf8b5e15dc3da822d019e062203fc5ab00fe47ca043c0871ede4512043c0391fc211a429984f7031e0eb40698087014218b402f81fb05ce3c347a784270e55053e0a7800700e61d2c20a812d1235053e006918a80e705745ae814f00e63f8458b407396ba053c23480731502055c0ac815500c609241d181650ba62dcc0a6811b030e07740b1416596ba053c0aa846908e618ac58c414f82ae01cc540887d02ca2c5c0b4806302a605740a7416996ba05a42468b3282d3057443e815702ca2c5c07f807315024494036c6530d5601b401c4157801627b2039c07302ae094449681e5164d055e4f6815902ae2dca0b3c4170071059633c8b5c80e72d7433c815916e605740398b1702aa21f42468b330072002c0d08255082e1bfc4f6415b8a5a03120aacb5d02b216a40aa8a8102b62dca0b1c0fd045d055649689ed02b2058c4c38a391222207432986ab02aa2dca0b1c15908d2058c069812f0b4e07740068c4082b704740ad41638b5a2dcc08e815b05462a020aec007122102163a4808482b7056c05d81910a25056e1208987052a1fdc289851b029a3ff423e8e7514724034333864f0016244440e89ec82b308fc5b94157854628e413085ab130e2d7408e891104fe2bcc40e86510ca6181435581550f4221f20aac5ab023a2bcc7f08b1700722b5c5668b32829f03fc62b414b8a6a119c06241499daa3b4421b8e36828f0704136403f807e1eaa0a1c03f0b4904ee01f8be8827300fc3964137807e3cda09ac03f241504ce01f815a825f00fc652412d807e4542093c03f17f9049601f8d24824700fc2f6411f807e27aa08ec03f0c65046e01f82ee822b00fc8bd4101807e3e4a07dc03f1d1d035e01f892e81a700fc80a40d1807e0402063c03f1e61031601f85b6818300fc2bf40b9807e1e9204ec46100c5026627a8038810b00fc2348535010a3e4c053916323f61d340ef823480c7))) (q (q (ReplayFast.packedGroup 6 0x1b651f8885131a2c7c096810280c714c40aa8a8701562634233805f2032192c7f3806d1672013c04b8189033601347338062809f3f9c1d18153009e0662036c05f00da4062011c011001627dc2338b1f00e6008c03c888500f62a1c0aa811f0a4e2b9c02680a5104101ee59c807313ee01c41d0805f2032194c35580a5078d01e603989f7010a01ec0a78121131a2b9c543805b838e0132011c073001627dc233805f163e008c543805b1ffa053c0cd80a52369016e00589f7163e119c0118a87049201cc442805b02fe066c0a580a501462b9c20a839a80b72c7c2338023150e002c1d1805b08e618aa02dc88513ee017c03883348023002c0488b6900be2c7c57c89f70022021c299888500e205941d1807f00f2121405340118022156c2ac898d13ee2da402f8b1f15f2246c0b586530d5601fc1e34011931a27dc02d89f70022092412380a796262a1a008caf9163e26344fb809116d2017c135864b0ca63d9c30a80a71672000c0088a870746201c1e288850b7212dc05640a78742162c2e3409196d201cc02f8af9163e246c02a800b13ed00766d783270352054c5f386c10d76007201cc073014a3d2435486e10d0e162c03784a303963d7c26d84d7007211dc11d80d50121028e0c48063014e1a0c205409783520afa04ac0f9037902361e18f2b00a5020e041800d000e02dc0634083a0260234136407b8246058a03cc07f236901ae0518187023101260a4808f03fd00ce0ff81111dba38e421b8ed8806300c467b81111d9d00c60e9808f19f100a611f85088047000c09d804d0b5613dc039805f0296035c004862b033600a41d18da88007000c03580a3023216d461040038006008c018852d02a900c60018023000201cc151803304c2002402f80110092285c56980970746194432586d521f600c4037404980be000403980090092259402a889c8093017c0398009038201241238a1f05a20252024c0730382017c004803f04d6217c32886050f4100fe168826b21ca194c35580dc804700fc00485ab00660a8c0018261161e008c4c1807304f2461c0244023807e00240e280228093031c32886530daa1aac06e8aec80470024587803f00660a8c0018a37048e25fc43b890b15da03fc40e80e90ca201cc37084fb00de008c06184d9009900fe01980090b560a8c0018a3702b602748c3826110ee00f403d83a31f32315424286510c6e02944bf890b039a01cc0dd817709f6030a001c2a3147e2da42c68009163e00441d18033048e221484182610b56000c02680711f32121432585c7094a01cc024807f15f1000e0048b1f16d200441d182a3147e00cc0998af9048e221458f908304c201c4065848501d20b1c03981290f8e000a019c00b0b5600244998831138e27dc4f3800100be047400889bb03ae444435486d50d2644041948083009900c627d807304f2007605284c48023062c0964009803a002400883d903b50046018803307b200240398679007e19e4019823f07b20024039801100f202fc04d80bd0c52483a05fc679017d01e633c842300f202fe0038033121501e67418079199d02f60198aec813728dc06480bd01ee25fa01fc9e716d2070411f897e803b00240199144801300cc004803f001600440048f9509f607f4211823f00660074267897f146e242c03781e913ce06ec40e86510c6e05dc03c8e72803b101c004c009003a133c7ea40098012026c211801d0a560ea406c84fb0e32446a004c03308460074004409b803a02fc7ea84cb01a500c601984ec803b00441d485b507a60f3c00e81ef013615ec25780311e223b22018c9c50bdd0076236818f003a00c40758465006607d200ec01d017f004406f401d802200cc1e78f25022e0f4c2da84d108d6063c23285af075214242cd8c4502de103407d81250d920c1407880bf0039045e1e985b509a2063c236823f022e03ac018c031035e0a948a9411787a616d4268846d08d608fc0dc818f08ca03f407581cf13ce25fc5768877018e024c329861502f6054c02040eb822e43c2063c26d04d6001c12388bc807f3e545b440338842010a00ec1b7031e05a2008cc4b1b920e3426a80111faa063c15381b68023108c00e84d5189637241c6898505461fb409891cf05c60b6c0a2801115de0f4c01980bf02d1004600e800b0b3e00441d485a706da031c0ec401d8016392400881db007e00740c7846d0b3e0ea415191b902da1a0c20680eb079a101a01fc01d08d60044236803f1fba45d4203403f803a11b42328877003a11940b98073007e07044f34173802225fa01fc01d08d600440c7803f054600340b98d6a807f00340a98e28803b426400e4033801a00cc01f401d871e3f542118dc9003a264c0cf4199a30201320c9c199014d028e017852500d5023642080ff14bd01ae03585ab025e2da2035c545005f00bc05c802f00e606740518261054628dc046806b067601ec07b40a3805e24b44f3408d96d200be56680a3011a11a408d82a50546140c25881930ae209740fb8ffd005e070a0c9c0a308d2046c28184b1011a0a941508ffd03863f441c8852080ef01dc28f81058716451a046c161054205840828469032615f412f81ad011a23f401b40a380e6061c051419d830e26340ce84690b5604bc0c3852b0236028c039419d830e25fa015c5ab025e37940158118832f) (ReplayFast.packedGroup 6 0x3d400c803b1d01005e00080090026270400b807d1c92090c00f802100360b947638f911f1e057c08c84b3004a05440188027800e032a012c02513fa1482012c0010b2a434408a81f70afa0a8401a809502c100860048504803f00244e0801f000200246be8013048613f44cf8b9f0042006c7a38ec700fa005c61a8d9d004a04648e881b4804b002453240218002004c00d8f471576438c004800d0546418433f9029025e033c7248c0d036200ca00fc00109fa00244cf801f001a00c4724830c803f04a4000800900fa04645324019999e33040228c86802300c400882270091005e000801f1c9204340a09061054647aa009c001020201f405c870b1c9211bc004800b133e090c6be8ec7178247dc04f8107028606c40ed80130a0a124425a8037034a064a009c001020200246be807d01720aa2004c001001211bc79680b10e160062008cc110061002600480011c9201f42ab8011000e23c2008c001047e392403e8501019e002c0ed801b05ca0a2c01488d7004e3a1401e8895105d002611f8001001614040ed83df00360b9427f807d0482155c2aa80130b5600ac151811918b207f40cb810b06e20a2c008800711ae005c23a8008802f000400e8043027e04f46d3826310190046000807d0016001401880110052019c316823b03a6362c0668e5c802700042ab807d001614040ed80430b460f7c00d82e509fe004c00680b1054e065c01080251f5e06c40118031005204e446b80f3002d00a60ed89771cf9009600682811a2e04e4018401787be0a2c7d781b10046050423a8016804718b47b840218002003412084ff00860c3473a8031027e3962009c00100fa0f7c280801b05ca13fc02181fd05523f940ca830d0042001c018862d027e004a010c01b0016076c17288d7022622da00ec0010016039200cc5ad03f63c7400c401b815e000200cc00122122efc7f291f3202205fc5e486de80233b5c0e98ede8013002468481d31a21002604781111de1000e000859501a206f409b4001800619e45b48001003a000c00484fb10f6357c02680731216279c0bc804080132bb40048073003a08fc13c80110192131436c8655054603ba008c01d047e0024039890b000e026c576400989f600060148507003a000c0048023000200640088f8b0616242c003801b07a204fc018401b803a141c001801100123e2c185868b099e0262008c507004600040018009002203b47ed40118046141c0018545001214ac06c830b0032000403791751662072c00e897f1216279c0dd80111add00660018507004614ac00c817f031e031200cc0030012141c01180010516224c295801901b20c2c5d7802100de006c7ee890b000e000c0048edd1b1e072c032401b8006141c01180010a56006406c8baf004204a40d9906b0059006600e80230a0e000c295800100de00240dc8f8b17c6133c264830b026a006c2d3801910f60a8c06980770b42014404c89e7000600244498589082a0f2c0608245004a099432586af1662072c6dd40198036000c00485070046133c09a801d1f160c2c5f180210a5605b485e801908d631c43c3857d0166015c054802f001a00c2017c0bb2111006608280188037000c28380230002133c09a801d1f16008400d81b312aa00b6026800300120a2c449801108722bb2011c4ed000500761ec8002802325fc43b809315d9000e0058011047e00740ed8023002208fc0168003005e00041518a37011613ec0374023803a002c008823f00721b34000802d0372020c325897f161e242c6e68877000e008c85e8041009e06a43e38d0f15d9008e4bf804d0046377a01cc01d0016004411f854503b500b6008800b02b20044005800f003b002c00e89e7003a00b4008823f007206ec4bf4039805a001c0088c19007200fc237815a807f004401c852d003a00b4003800b047e2c3c43b8dcd1ba222ac6b5803f1c8a05d471481910e3d00fe00180d3013a224c1458e848073007401680070016004411f803912fe2c3c57688771b9a024c31a403980220084008801d15da2c3c035802d000e08fc039805505a203f473e82410e62039a00ec02d00160044000805d007e0074566805b003a00b4005801100020174003823f084e264c08780811ad5007601f802d000e002c008800100ba306402f8dd100e6018c4e8806d009a148c0978fa3106200748c882ed1cf90076008852300161dcc000805d00e60d340aa899b02ce007401c406d807e002c016801100020174003805f00c627441d0823f00e614343f989bb0a5a05547f78e7880c7002c008800100ba016e000807300be057201fc02d00160044000800700be08fc03989c712ca051c32886d5007e3cec026403f800201cc11f896500be001c0848146805b004401f802d1216004411f800b04f201cc0178003118623bc457805f014a3c4a01fc02f11de002c008823f082a00b4485805f115e000c461824900e609e401f88df1326242a017c00b115e004411f88ef11ea242c000805f04f200bc0b38062805f000411f889d08d200bc0a7811b00b6230a031c3a1115e20641e187930d5a091c32a817d04d9008e108804080232da4008805f001627dc01180ab0a6226340aa8a8700c612dc026821100e208ba031c53102aa2a1c055898d001627dc233805f163e2214031800d00da013c3518b59112d)) (q (ReplayFast.packedGroup 4 0x44163869100c239fc8e08dd10012072c43c86ff1621004600080150006010c00b813f0022374200cc00100fa002c4bb4017802e39f2007c013001614140078001000e00740df80190026392473e86911cfe04443148cce8033000402180c9014a005400b813f0c5a04f47228dd11ad62fdc6fc4017811e333a00ac0130a0a002c00740138002000c00e801b09fe13f4065800700fa00f443a8b5b014a02d2008c05f003a006c025803c8013000400e801b1c92055a002c05f0006007400d88110079000e00480270012032c009800300360ccc0008e490026000c1d2868b02e200c44fe903502a200140338c8d002201d40478e5b1da23b5c1bf823b00b100466608cf7190e011c3a84003800200640048013002e01a400d8e49002a08c405080db019e06040c18141032a03cc150801f000604ac1544003800203cc00d804323d6003401880030021007e7a382e705720adc09391ea802b005c00f80fd002a002400b8087003a08d48b680cb029a001c62b8040802b000400b8019003e041c7248009002601a400d8235002a45b41728161053e032c00380310006141200fc18d01c2061200cc001002e010c09f862d004603840c6401780123e1c000801b0026007c1728009138205c400e800b1c9201f400b800d006200a44fe88d7191a) (q (ReplayFast.packedGroup 3 0x392403e88f10002001c001801b00fa004c00e8043082a2414002803d07420f0c35190fb1206140406540078002000c00d807d008610540058007000a00f445b83a1001a0a8c04640078002000c03e8e4911e1000e0008003001e0024280807d1469000e00080110006001c00d807d1c92004c00e8043082a0224071803d1d3a3e62008c00f002607f2007c0030012000428082a3000e006c03e8e4900861054005803d00a6194c35583c307422cba001c00f00120004280807d0005003e00080090a02006c03e801d01fe2c32001c00310e90026000800f000e39240098003003a010c20a800b0036141400a823f0032) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32282 : (runProg 6 (evenMask 217) (s32282,get4 s32282 0) p32282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h15 h40 h63 h64 h76 h80 h84 h85 h92 h94 h96 h100 h104 h116 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u95 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96) u128 128)
  have u87 := (R u95 (R u88 (R u71 Z1163 71) 88) 95)
  have u24 := (R u88 Z1182 88)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s32282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4711 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R Z5443 u100 100),Z973,Z973⟩,⟨Z2230,(R Z6294 u80 80),Z2230,Z2230⟩,⟨Z3424,(R Z7215 u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5049 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 Z1378 95),(R Z5575 u60 60),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2432,Z6717,Z2432,Z2432⟩,⟨Z3647,(R Z7525 u92 92),Z3647,Z3647⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5170 u60 60) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1803,(R Z5761 u48 48),Z1803,Z1803⟩,⟨(R u116 Z2703 116),(R Z6847 u92 92),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3861⟩,⟨⟨Z687,Z5298,Z687,Z687⟩,⟨(R u7 Z1995 7),Z5964,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6972 u85 85) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4364 u60 60)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4932,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5473,Z1076,Z1076⟩,⟨Z2271,Z6376,Z2271,Z2271⟩,⟨Z3473,(R Z7300 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z290,(R (R Z5076 u84 84) u100 100),Z290,Z290⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5675 u100 100),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2507,(R Z6752 u85 85),Z2507,Z2507⟩,⟨Z3696,(R Z7590 u92 92),Z3696,Z3696⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5196 u100 100),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1833,(R Z5789 u48 48),Z1833,Z1833⟩,⟨(R Z2771 u85 85),(R Z6886 u80 80),(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z4108⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R Z5354 u100 100),(R (R (R Z782 u15 15) u32 32) u48 48),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u57 Z2086 57),Z6030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u127 127),Z7024,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4506 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4977 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5521 u100 100),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2321 u61 61),(R (R Z6456 u85 85) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3527,Z7396,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5112 u56 56) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1703 65),(R Z5698 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6783 u80 80) u92 92),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3737,(R (R Z7644 u85 85) u92 92),Z3737,Z3737⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5229,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1914,(R (R Z5820 u48 48) u56 56),Z1914,Z1914⟩,⟨(R Z2848 u56 56),Z6909,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4182 u60 60) u84 84)⟩,⟨⟨Z882,Z5376,Z882,Z882⟩,⟨(R (R Z2157 u46 46) u58 58),Z6108,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,(R (R Z7072 u80 80) u92 92),Z3318,Z3318⟩,(R Z4594 u48 48)⟩⟩,⟨⟨⟨Z87,(R Z5022 u48 48),Z87,Z87⟩,⟨Z1288,Z5551,Z1288,Z1288⟩,⟨(R u126 Z2382 126),Z6602,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3583,(R (R Z7450 u80 80) u92 92),Z3583,Z3583⟩⟩,⟨⟨(R u1 Z389 1),(R Z5148 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1757,(R Z5729 u56 56),Z1757,Z1757⟩,⟨(R u116 Z2642 116),Z6811,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3789,(R Z7755 u92 92),Z3789,Z3789⟩⟩,⟨⟨Z635,Z5272,Z635,Z635⟩,⟨Z1968,(R (R Z5844 u48 48) u56 56),Z1968,Z1968⟩,⟨(R u121 Z2949 121),(R Z6939 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4243 u56 56)⟩,⟨⟨Z915,(R Z5398 u48 48),Z915,Z915⟩,⟨Z2194,Z6208,Z2194,Z2194⟩,⟨Z3359,(R Z7112 u85 85),Z3359,Z3359⟩,(R (R Z4662 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4723 u56 56) u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z993 u24 24) u52 52),(R Z5449 u100 100),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z2236,(R Z6324 u80 80),Z2236,Z2236⟩,⟨Z3430,Z7226,Z3430,Z3430⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5058 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 Z1386 95),(R Z5655 u100 100),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R Z2448 u127 127),Z6723,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3661,Z7539,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5175 u48 48) u56 56) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1814 u100 100),(R Z5769 u48 48),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6860,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3880⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5305 u60 60),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u71 Z2018 71),Z5976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6993 u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4414 u60 60)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4945 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5482,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u76 Z2278 76),Z6398,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3493,(R Z7310 u92 92),Z3493,Z3493⟩⟩,⟨⟨Z294,(R Z5082 u84 84),Z294,Z294⟩,⟨(R (R u95 (R Z1605 u87 87) 95) u127 127),(R (R Z5680 u48 48) u100 100),(R (R u95 (R Z1605 u87 87) 95) u127 127),(R (R u95 (R Z1605 u87 87) 95) u127 127)⟩,⟨(R u121 Z2535 121),Z6758,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,(R Z7596 u92 92),Z3712,Z3712⟩⟩,⟨⟨(R Z519 u15 15),Z5200,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1879,(R Z5796 u48 48),Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R Z6891 u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u1 Z821 1),(R Z5359 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u121 Z2112 121),(R Z6044 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7047,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4539⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4996 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1242 57),(R Z5526 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2328,(R Z6468 u85 85),Z2328,Z2328⟩,⟨Z3534,(R Z7405 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5129 u84 84) u100 100),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1720,(R (R Z5703 u60 60) u100 100),Z1720,Z1720⟩,⟨(R u116 Z2590 116),(R Z6792 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3756,(R Z7666 u85 85),Z3756,Z3756⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5249 u100 100),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1922,(R Z5825 u56 56),Z1922,Z1922⟩,⟨(R (R Z2873 u87 87) u127 127),Z6919,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4190⟩,⟨⟨Z890,Z5382,Z890,Z890⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6124 u85 85),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R Z7078 u80 80),Z3322,Z3322⟩,(R Z4622 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5031,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1312 u58 58),(R Z5557 u60 60),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u126 Z2390 126),Z6644,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3594,(R Z7489 u85 85),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z415 65),(R Z5152 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1761 u100 100),(R Z5734 u48 48),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2646 116),Z6817,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3808,(R Z7765 u92 92),Z3808,Z3808⟩⟩,⟨⟨Z647,(R Z5278 u48 48),Z647,Z647⟩,⟨(R Z1973 u104 104),(R (R (R Z5850 u48 48) u56 56) u60 60),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2953 121),(R Z6947 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4286 u48 48)⟩,⟨⟨Z926,Z5403,Z926,Z926⟩,⟨Z2204,Z6232,Z2204,Z2204⟩,⟨Z3376,Z7145,Z3376,Z3376⟩,(R (R Z4668 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4914 u48 48) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,Z5454,Z1032,Z1032⟩,⟨Z2240,(R Z6348 u80 80),Z2240,Z2240⟩,⟨Z3451,(R Z7251 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z262,(R Z5064 u84 84),Z262,Z262⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R Z5661 u60 60) u100 100),(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R Z2452 u127 127),Z6732,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3674,Z7546,Z3674,Z3674⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5181 u60 60) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u40 Z1819 40),Z5774,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6866,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5321,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u71 Z2023 71),(R Z5990 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7000 u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4950 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1118 88),(R Z5489 u48 48),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u76 Z2287 76),(R Z6412 u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3505,Z7326,Z3505,Z3505⟩⟩,⟨⟨Z298,(R (R Z5090 u84 84) u100 100),Z298,Z298⟩,⟨(R u1 Z1672 1),(R (R Z5688 u48 48) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6765,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3718,Z7609,Z3718,Z3718⟩⟩,⟨⟨(R u76 Z529 76),Z5204,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1897,(R (R Z5800 u48 48) u60 60),Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z6897,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5365,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2121 121),(R Z6064 u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),Z7060,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5004,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1268 121),Z5532,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2339,(R Z6484 u85 85),Z2339,Z2339⟩,⟨Z3568,(R Z7416 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z5134 u84 84) u100 100),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1729,Z5713,Z1729,Z1729⟩,⟨Z2611,Z6798,Z2611,Z2611⟩,⟨Z3776,(R Z7742 u92 92),Z3776,Z3776⟩⟩,⟨⟨Z606,(R (R Z5255 u56 56) u100 100),Z606,Z606⟩,⟨(R u40 Z1928 40),(R Z5832 u56 56),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 Z2905 116),Z6925,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4208 u100 100)⟩,⟨⟨Z907,(R Z5388 u60 60),Z907,Z907⟩,⟨Z2177,Z6168,Z2177,Z2177⟩,⟨Z3333,(R Z7085 u92 92),Z3333,Z3333⟩,(R Z4643 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5037 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5563 u56 56),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2396,Z6664,Z2396,Z2396⟩,⟨Z3620,Z7495,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5158 u48 48) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1765,Z5739,Z1765,Z1765⟩,⟨Z2655,(R Z6823 u85 85),Z2655,Z2655⟩,⟨Z3830,Z7800,Z3830,Z3830⟩⟩,⟨⟨Z652,Z5286,Z652,Z652⟩,⟨Z1977,(R Z5858 u60 60),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6953,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4303 u56 56)⟩,⟨⟨Z942,(R Z5410 u60 60),Z942,Z942⟩,⟨Z2212,Z6244,Z2212,Z2212⟩,⟨Z3384,(R (R Z7192 u80 80) u92 92),Z3384,Z3384⟩,(R Z4684 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4919 u60 60) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z5464,Z1046,Z1046⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6364 u92 92),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3469,(R Z7293 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z270,(R Z5069 u84 84),Z270,Z270⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5668 u100 100),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6742,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3689,Z7556,Z3689,Z3689⟩⟩,⟨⟨Z484,(R (R Z5188 u60 60) u84 84),Z484,Z484⟩,⟨(R u40 Z1825 40),Z5779,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2766,Z6880,Z2766,Z2766⟩,Z4077⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5336,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R (R u40 Z2053 40) u56 56),Z6008,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u121 Z3048 121),Z7013,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z4964 u60 60),Z35,Z35⟩,⟨(R u7 Z1145 7),(R Z5497 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6436,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,(R Z7355 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z319 71),(R Z5096 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1695 65),(R Z5693 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6773,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3726,Z7617,Z3726,Z3726⟩⟩,⟨⟨(R u76 Z574 76),Z5216,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1902,(R (R Z5814 u56 56) u60 60),Z1902,Z1902⟩,⟨Z2825,(R Z6902 u80 80),Z2825,Z2825⟩,(R Z4171 u84 84)⟩,⟨⟨Z864,Z5369,Z864,Z864⟩,⟨(R u121 Z2128 121),Z6078,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u63 Z3217 63) 64),Z7065,(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩,(R Z4580 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5008,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),Z5543,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2346,(R Z6548 u92 92),Z2346,Z2346⟩,⟨Z3574,(R (R Z7428 u80 80) u85 85),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z361 71),(R Z5140 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1744,(R Z5723 u60 60),Z1744,Z1744⟩,⟨(R Z2635 u52 52),Z6805,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3783,(R Z7748 u92 92),Z3783,Z3783⟩⟩,⟨⟨(R Z621 u15 15),Z5263,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1955,(R Z5839 u48 48),Z1955,Z1955⟩,⟨(R u57 Z2945 57),(R Z6933 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4230⟩,⟨⟨(R Z911 u84 84),Z5393,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2186,Z6180,Z2186,Z2186⟩,⟨Z3352,Z7099,Z3352,Z3352⟩,(R Z4652 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5042,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1341,(R Z5568 u48 48),Z1341,Z1341⟩,⟨(R (R Z2423 u15 15) u48 48),Z6713,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3641,(R (R Z7502 u85 85) u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z431 65),(R Z5166 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1788,(R (R Z5750 u56 56) u60 60),Z1788,Z1788⟩,⟨Z2665,(R Z6841 u92 92),Z2665,Z2665⟩,⟨Z3839,Z7822,Z3839,Z3839⟩⟩,⟨⟨Z663,(R Z5293 u48 48),Z663,Z663⟩,⟨(R u40 (R u7 Z1987 7) 40),(R (R Z5866 u56 56) u60 60),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2961 121),(R Z6961 u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4308 u60 60)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5419 u100 100),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2222,Z6268,Z2222,Z2222⟩,⟨Z3390,(R Z7205 u92 92),Z3390,Z3390⟩,Z4695⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4715 u60 60),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,(R Z5445 u100 100),Z978,Z978⟩,⟨Z2232,(R Z6300 u80 80),Z2232,Z2232⟩,⟨Z3425,(R Z7217 u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5052 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 Z1379 95),(R Z5579 u60 60),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2434,Z6718,Z2434,Z2434⟩,⟨Z3649,(R Z7527 u92 92),Z3649,Z3649⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5172 u48 48) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1805,Z5762,Z1805,Z1805⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6856,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3866⟩,⟨⟨Z696,Z5299,Z696,Z696⟩,⟨(R u7 Z1996 7),Z5968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6974 u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4376 u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4933,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5474 u48 48),Z1082,Z1082⟩,⟨(R u76 Z2272 76),Z6380,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3475,(R Z7301 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z291,(R Z5079 u84 84),Z291,Z291⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z5676 u100 100),(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u57 Z2509 57),(R Z6754 u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R Z7591 u92 92),Z3707,Z3707⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5197,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u40 Z1836 40),Z5790,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2800 126),Z6887,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4112 u56 56)⟩,⟨⟨(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R Z5356 u48 48) u100 100),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48),(R (R (R (R Z783 u12 12) u15 15) u32 32) u48 48)⟩,⟨(R u57 Z2089 57),Z6032,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3105 116),Z7026,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4527 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4991 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u87 87) 88),(R Z5522 u100 100),(R u88 (R (R Z1231 u84 84) u87 87) 88),(R u88 (R (R Z1231 u84 84) u87 87) 88)⟩,⟨Z2323,(R Z6462 u85 85),Z2323,Z2323⟩,⟨Z3530,(R Z7398 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5113 u60 60) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1704 65),(R (R Z5699 u56 56) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6785 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,(R (R Z7646 u85 85) u92 92),Z3738,Z3738⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5233 u60 60),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1919,(R (R Z5821 u48 48) u60 60),Z1919,Z1919⟩,⟨Z2852,Z6911,Z2852,Z2852⟩,(R (R Z4183 u60 60) u84 84)⟩,⟨⟨Z885,Z5377,Z885,Z885⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6112 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,(R Z7074 u80 80),Z3319,Z3319⟩,(R Z4595 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5023,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1302,(R Z5552 u48 48),Z1302,Z1302⟩,⟨(R u126 Z2384 126),Z6614,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3585,(R Z7461 u80 80),Z3585,Z3585⟩⟩,⟨⟨(R u1 Z392 1),(R Z5149 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1758,(R Z5730 u60 60),Z1758,Z1758⟩,⟨(R u116 Z2643 116),Z6812,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3801,(R Z7756 u92 92),Z3801,Z3801⟩⟩,⟨⟨Z641,Z5273,Z641,Z641⟩,⟨Z1969,(R (R Z5845 u48 48) u60 60),Z1969,Z1969⟩,⟨(R u121 Z2950 121),(R Z6940 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4246 u60 60)⟩,⟨⟨(R Z916 u84 84),(R Z5399 u48 48),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2196,Z6210,Z2196,Z2196⟩,⟨Z3372,(R Z7130 u92 92),Z3372,Z3372⟩,(R (R Z4663 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4724 u56 56) u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z994 u52 52),(R Z5450 u100 100),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2237,(R Z6326 u80 80),Z2237,Z2237⟩,⟨Z3441,(R (R Z7228 u85 85) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5059 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1391 u92 92),(R (R Z5656 u48 48) u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2449,Z6724,Z2449,Z2449⟩,⟨Z3663,Z7540,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5176 u48 48) u60 60) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1815 u100 100),(R Z5770 u48 48),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6862,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3881⟩,⟨⟨(R Z703 u94 94),(R Z5308 u60 60),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2019 71),Z5980,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6994 u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4415 u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4946,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5484,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2280,Z6400,Z2280,Z2280⟩,⟨Z3498,Z7314,Z3498,Z3498⟩⟩,⟨⟨Z295,(R Z5083 u84 84),Z295,Z295⟩,⟨Z1659,(R Z5682 u100 100),Z1659,Z1659⟩,⟨(R u121 Z2538 121),Z6761,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3713,Z7605,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z522 76),(R Z5201 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1893,(R Z5797 u48 48),Z1893,Z1893⟩,⟨(R u126 Z2809 126),Z6893,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5360 u56 56) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2115 121),Z6046,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7054,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4543 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4997 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1248 57),(R Z5527 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2330,(R Z6470 u85 85),Z2330,Z2330⟩,⟨Z3563,(R (R Z7411 u80 80) u85 85),Z3563,Z3563⟩⟩,⟨⟨Z334,(R (R (R Z5131 u48 48) u84 84) u100 100),Z334,Z334⟩,⟨Z1723,(R (R (R Z5705 u56 56) u60 60) u100 100),Z1723,Z1723⟩,⟨(R u116 Z2598 116),Z6793,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3757,(R Z7672 u85 85),Z3757,Z3757⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R (R Z5251 u48 48) u100 100),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1923,(R Z5826 u60 60),Z1923,Z1923⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z6920 u85 85),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z4191⟩,⟨⟨Z895,(R Z5383 u48 48),Z895,Z895⟩,⟨Z2163,(R Z6132 u92 92),Z2163,Z2163⟩,⟨Z3324,(R Z7079 u80 80),Z3324,Z3324⟩,(R Z4623 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5032,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5559 u48 48),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z6650,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3595,(R Z7491 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z418 65),(R Z5153 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1762 u100 100),(R (R Z5735 u48 48) u56 56),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2647 116),(R (R Z6819 u85 85) u92 92),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3809,(R Z7767 u92 92),Z3809,Z3809⟩⟩,⟨⟨Z649,Z5279,Z649,Z649⟩,⟨(R Z1974 u104 104),Z5853,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6949 u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4291⟩,⟨⟨Z938,Z5404,Z938,Z938⟩,⟨Z2207,(R Z6236 u80 80),Z2207,Z2207⟩,⟨Z3378,Z7149,Z3378,Z3378⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4915 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1038,(R Z5457 u48 48),Z1038,Z1038⟩,⟨Z2241,(R Z6354 u85 85),Z2241,Z2241⟩,⟨Z3454,Z7265,Z3454,Z3454⟩⟩,⟨⟨Z267,(R Z5065 u84 84),Z267,Z267⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R Z5665 u48 48) u100 100),(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,⟨(R Z2453 u127 127),(R Z6733 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3675,Z7549,Z3675,Z3675⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5184 u56 56) u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1820,Z5775,Z1820,Z1820⟩,⟨(R (R Z2741 u54 54) u61 61),Z6868,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4056⟩,⟨⟨(R u71 Z746 71),Z5323,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2024 u104 104),(R Z5992 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3034 57),Z7009,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4486 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4955,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z5490 u48 48),Z1121,Z1121⟩,⟨(R Z2289 u100 100),Z6424,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3506,(R (R Z7333 u85 85) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z305 7),(R Z5092 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u65 Z1689 65),(R (R Z5689 u48 48) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6766,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,Z7612,Z3719,Z3719⟩⟩,⟨⟨Z535,(R Z5206 u60 60),Z535,Z535⟩,⟨Z1898,(R Z5805 u60 60),Z1898,Z1898⟩,⟨(R u126 Z2816 126),Z6898,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4127 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5366 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2123 121),Z6070,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z7061,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4562 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5005 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1270 121),Z5534,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2342,(R Z6492 u85 85),Z2342,Z2342⟩,⟨Z3569,(R Z7417 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5135 u56 56) u84 84) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1734,(R Z5715 u60 60),Z1734,Z1734⟩,⟨Z2613,Z6799,Z2613,Z2613⟩,⟨Z3778,(R Z7744 u92 92),Z3778,Z3778⟩⟩,⟨⟨Z609,(R (R Z5256 u60 60) u100 100),Z609,Z609⟩,⟨Z1931,(R Z5833 u60 60),Z1931,Z1931⟩,⟨(R u88 Z2908 88),Z6926,(R u88 Z2908 88),(R u88 Z2908 88)⟩,Z4211⟩,⟨⟨Z908,(R Z5390 u48 48),Z908,Z908⟩,⟨Z2180,Z6172,Z2180,Z2180⟩,⟨Z3337,Z7089,Z3337,Z3337⟩,(R Z4644 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z5038 u48 48),Z141,Z141⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5564 u60 60),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨Z3632,Z7497,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5162 u56 56) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1771,(R Z5741 u60 60),Z1771,Z1771⟩,⟨Z2657,(R Z6825 u85 85),Z2657,Z2657⟩,⟨Z3833,Z7802,Z3833,Z3833⟩⟩,⟨⟨Z653,Z5288,Z653,Z653⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z5860 u56 56) u60 60),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2958 121),Z6956,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4305 u60 60)⟩,⟨⟨Z943,(R Z5412 u56 56),Z943,Z943⟩,⟨Z2216,(R Z6248 u85 85),Z2216,Z2216⟩,⟨Z3385,(R Z7196 u80 80),Z3385,Z3385⟩,(R Z4686 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4921,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1047,(R Z5466 u48 48),Z1047,Z1047⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z6370,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3470,(R Z7294 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z271,(R (R Z5070 u56 56) u84 84),Z271,Z271⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5670 u60 60) u100 100),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6749 u80 80),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3690,(R (R Z7568 u85 85) u92 92),Z3690,Z3690⟩⟩,⟨⟨Z485,(R (R (R Z5190 u56 56) u60 60) u84 84),Z485,Z485⟩,⟨Z1827,(R Z5781 u60 60),Z1827,Z1827⟩,⟨(R Z2767 u85 85),Z6882,(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z4092⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5338 u60 60),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R (R (R u40 Z2054 40) u48 48) u56 56),Z6016,(R (R (R u40 Z2054 40) u48 48) u56 56),(R (R (R u40 Z2054 40) u48 48) u56 56)⟩,⟨(R u121 Z3058 121),Z7015,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4499 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4971,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z5501 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6440,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,(R Z7356 u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5099 u56 56) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1698 65),(R Z5694 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6778,Z2560,Z2560⟩,⟨Z3727,Z7619,Z3727,Z3727⟩⟩,⟨⟨(R u76 Z576 76),(R Z5220 u60 60),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1903,(R Z5817 u48 48),Z1903,Z1903⟩,⟨(R u63 Z2836 63),Z6903,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4172 u84 84)⟩,⟨⟨Z875,(R Z5371 u60 60),Z875,Z875⟩,⟨Z2131,Z6080,Z2131,Z2131⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7067,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩,(R Z4582 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5010 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1277 121),(R Z5544 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2347,(R Z6556 u92 92),Z2347,Z2347⟩,⟨Z3575,(R (R Z7445 u80 80) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5142 u84 84),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1746,(R Z5725 u48 48),Z1746,Z1746⟩,⟨(R Z2637 u52 52),(R Z6806 u85 85),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3784,(R Z7750 u92 92),Z3784,Z3784⟩⟩,⟨⟨(R Z625 u15 15),(R Z5266 u60 60),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1957,(R (R Z5840 u48 48) u56 56),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R (R Z6934 u80 80) u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4232⟩,⟨⟨(R Z912 u84 84),(R Z5394 u56 56),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2187,(R Z6188 u85 85),Z2187,Z2187⟩,⟨Z3353,Z7100,Z3353,Z3353⟩,(R Z4654 u48 48)⟩⟩,⟨⟨⟨Z164,Z5043,Z164,Z164⟩,⟨Z1349,(R (R Z5569 u48 48) u56 56),Z1349,Z1349⟩,⟨Z2428,Z6714,Z2428,Z2428⟩,⟨Z3642,(R Z7506 u85 85),Z3642,Z3642⟩⟩,⟨⟨Z436,(R Z5167 u84 84),Z436,Z436⟩,⟨Z1790,(R Z5754 u48 48),Z1790,Z1790⟩,⟨(R u116 Z2693 116),(R Z6842 u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3840⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5294 u48 48),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1990 7),(R (R Z5869 u56 56) u60 60),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6963,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4342 u48 48)⟩,⟨⟨(R Z967 u84 84),(R Z5424 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2223,Z6272,Z2223,Z2223⟩,⟨Z3413,Z7207,Z3413,Z3413⟩,(R Z4699 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4716 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,(R (R Z5447 u48 48) u100 100),Z984,Z984⟩,⟨Z2233,(R (R Z6304 u80 80) u85 85),Z2233,Z2233⟩,⟨Z3427,Z7219,Z3427,Z3427⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5054 u56 56) u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 Z1384 95),(R Z5582 u60 60),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2438,(R Z6719 u85 85),Z2438,Z2438⟩,⟨Z3651,(R Z7528 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5173 u48 48) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1808,(R Z5766 u60 60),Z1808,Z1808⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6857,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3868⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5300 u56 56),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u7 Z1997 7),(R Z5972 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6975 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4396 u48 48)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4935 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5479 u60 60),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2274,Z6390,Z2274,Z2274⟩,⟨Z3489,(R Z7303 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z292,(R Z5080 u84 84),Z292,Z292⟩,⟨(R u96 (R u95 Z1582 95) 96),(R (R Z5677 u56 56) u100 100),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u57 Z2512 57),Z6756,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,(R Z7593 u92 92),Z3708,Z3708⟩⟩,⟨⟨(R Z517 u12 12),Z5198,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1842 u52 52),Z5792,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2803 126),Z6888,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4114 u60 60)⟩,⟨⟨(R u1 Z814 1),(R Z5357 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2093 57),Z6036,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7031,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4992 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z5524 u100 100),Z1235,Z1235⟩,⟨Z2325,(R Z6464 u85 85),Z2325,Z2325⟩,⟨Z3531,(R (R Z7401 u80 80) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5127 u84 84) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1706,(R (R Z5700 u60 60) u100 100),Z1706,Z1706⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6786 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3739,(R (R Z7649 u85 85) u92 92),Z3739,Z3739⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5247 u100 100),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1920,Z5823,Z1920,Z1920⟩,⟨Z2854,(R Z6917 u80 80),Z2854,Z2854⟩,(R (R Z4184 u60 60) u84 84)⟩,⟨⟨Z887,Z5378,Z887,Z887⟩,⟨(R Z2160 u58 58),Z6120,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3320,(R Z7075 u80 80),Z3320,Z3320⟩,Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5027 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5553,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z6620,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3589,(R Z7468 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5150 u48 48) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1759 u100 100),(R Z5732 u48 48),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2644 116),Z6814,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3805,(R Z7758 u92 92),Z3805,Z3805⟩⟩,⟨⟨Z644,(R Z5275 u60 60),Z644,Z644⟩,⟨(R Z1971 u104 104),(R (R Z5847 u48 48) u56 56),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2951 121),(R Z6942 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4247 u60 60)⟩,⟨⟨Z917,(R (R Z5400 u48 48) u56 56),Z917,Z917⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨Z3373,(R Z7131 u92 92),Z3373,Z3373⟩,(R (R Z4666 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4904 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,(R (R Z5451 u56 56) u100 100),Z1025,Z1025⟩,⟨Z2238,(R Z6328 u80 80),Z2238,Z2238⟩,⟨Z3443,(R Z7232 u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5061 u84 84) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1396,(R Z5658 u100 100),Z1396,Z1396⟩,⟨(R Z2450 u127 127),Z6725,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3670,Z7543,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z477 76),(R Z5179 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1816 u100 100),(R (R Z5771 u48 48) u56 56),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2719,Z6863,Z2719,Z2719⟩,Z3883⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5310 u56 56) u60 60),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u71 Z2021 71),(R Z5982 u85 85),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6995 u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4416 u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4947,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1114 88),(R Z5486 u60 60),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u76 Z2281 76),(R Z6404 u85 85),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3501,(R Z7322 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z296,(R Z5084 u84 84),Z296,Z296⟩,⟨(R u1 Z1663 1),(R (R Z5685 u60 60) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6763,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,Z7606,Z3715,Z3715⟩⟩,⟨⟨(R u76 Z525 76),Z5202,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1894,(R Z5798 u48 48),Z1894,Z1894⟩,⟨(R u126 Z2812 126),Z6894,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R Z5361 u60 60) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2117 121),(R Z6054 u85 85),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z7055,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4546 u60 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5000 u60 60) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1250 57),(R (R Z5529 u56 56) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2334,(R Z6472 u85 85),Z2334,Z2334⟩,⟨Z3564,(R (R Z7413 u80 80) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5132 u84 84) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1724,(R Z5710 u48 48),Z1724,Z1724⟩,⟨(R u116 Z2599 116),(R Z6794 u85 85),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3763,(R Z7674 u85 85),Z3763,Z3763⟩⟩,⟨⟨Z599,(R Z5252 u100 100),Z599,Z599⟩,⟨Z1924,(R Z5829 u56 56),Z1924,Z1924⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6922 u92 92),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4192⟩,⟨⟨Z897,Z5384,Z897,Z897⟩,⟨Z2173,Z6148,Z2173,Z2173⟩,⟨Z3326,(R Z7081 u80 80),Z3326,Z3326⟩,(R Z4624 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5034 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5560,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z6652,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3596,Z7493,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5154 u56 56) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1763,(R (R Z5736 u48 48) u60 60),Z1763,Z1763⟩,⟨(R u116 Z2648 116),(R Z6821 u85 85),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3823,Z7797,Z3823,Z3823⟩⟩,⟨⟨Z650,(R Z5283 u60 60),Z650,Z650⟩,⟨Z1975,(R Z5855 u60 60),Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z6951,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4295⟩,⟨⟨Z940,(R Z5406 u60 60),Z940,Z940⟩,⟨Z2209,Z6238,Z2209,Z2209⟩,⟨Z3380,Z7182,Z3380,Z3380⟩,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4917 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,Z5458,Z1041,Z1041⟩,⟨Z2242,(R Z6356 u85 85),Z2242,Z2242⟩,⟨Z3456,Z7266,Z3456,Z3456⟩⟩,⟨⟨Z268,(R (R Z5066 u48 48) u84 84),Z268,Z268⟩,⟨Z1447,(R Z5666 u100 100),Z1447,Z1447⟩,⟨Z2481,Z6735,Z2481,Z2481⟩,⟨Z3677,Z7551,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5185 u60 60) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1822,(R Z5776 u56 56),Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),Z6870,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4068⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5325 u60 60),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u40 Z2031 40),Z6000,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 Z3046 121),Z7010,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4487 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4959 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5491 u48 48) u56 56),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2295,Z6426,Z2295,Z2295⟩,⟨Z3509,(R Z7337 u85 85),Z3509,Z3509⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5094 u84 84),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u65 Z1692 65),(R (R (R Z5690 u48 48) u56 56) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6767 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7614,Z3722,Z3722⟩⟩,⟨⟨Z538,(R Z5210 u100 100),Z538,Z538⟩,⟨Z1899,(R Z5809 u60 60),Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R u65 Z853 65),Z5367,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z7062,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5006,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1271 121),(R Z5535 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2344,(R Z6544 u92 92),Z2344,Z2344⟩,⟨Z3570,(R Z7420 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z5136 u60 60) u84 84) u100 100),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1735,Z5717,Z1735,Z1735⟩,⟨Z2632,Z6800,Z2632,Z2632⟩,⟨Z3780,(R Z7745 u92 92),Z3780,Z3780⟩⟩,⟨⟨Z618,(R Z5261 u48 48),Z618,Z618⟩,⟨(R u40 Z1937 40),(R (R Z5835 u56 56) u60 60),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u116 (R u88 Z2911 88) 116),Z6928,(R u116 (R u88 Z2911 88) 116),(R u116 (R u88 Z2911 88) 116)⟩,Z4221⟩,⟨⟨Z909,Z5391,Z909,Z909⟩,⟨Z2183,(R Z6176 u80 80),Z2183,Z2183⟩,⟨Z3341,Z7092,Z3341,Z3341⟩,(R Z4650 u48 48)⟩⟩,⟨⟨⟨Z160,(R (R Z5039 u48 48) u56 56),Z160,Z160⟩,⟨(R Z1339 u94 94),(R Z5566 u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2413 63),Z6700,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3633,Z7498,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5163 u60 60) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1773,(R Z5745 u60 60),Z1773,Z1773⟩,⟨Z2658,(R Z6828 u85 85),Z2658,Z2658⟩,⟨Z3835,Z7804,Z3835,Z3835⟩⟩,⟨⟨Z654,(R Z5290 u60 60),Z654,Z654⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5863 u56 56),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2959 121),Z6958,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4306 u60 60)⟩,⟨⟨Z958,(R Z5413 u60 60),Z958,Z958⟩,⟨Z2217,(R Z6256 u92 92),Z2217,Z2217⟩,⟨Z3386,Z7202,Z3386,Z3386⟩,(R Z4687 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4930 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1048,Z5469,Z1048,Z1048⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z6372,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨Z3471,(R (R Z7297 u80 80) u92 92),Z3471,Z3471⟩⟩,⟨⟨Z286,(R (R Z5071 u60 60) u84 84),Z286,Z286⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5673 u48 48) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6750,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3691,(R Z7572 u85 85),Z3691,Z3691⟩⟩,⟨⟨Z491,Z5193,Z491,Z491⟩,⟨(R u40 Z1829 40),(R Z5784 u60 60),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2769 u85 85),Z6884,(R Z2769 u85 85),(R Z2769 u85 85)⟩,(R Z4095 u48 48)⟩,⟨⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R Z5352 u100 100),(R (R (R Z780 u12 12) u15 15) u48 48),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨(R (R (R u40 Z2055 40) u48 48) u56 56),Z6020,(R (R (R u40 Z2055 40) u48 48) u56 56),(R (R (R u40 Z2055 40) u48 48) u56 56)⟩,⟨(R u121 Z3059 121),Z7016,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4972 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 (R u88 Z1222 88) 96),(R Z5504 u60 60),(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6448,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z7370,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5100 u60 60) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1700 65),(R (R Z5695 u56 56) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6779 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3729,Z7620,Z3729,Z3729⟩⟩,⟨⟨(R u76 Z581 76),(R Z5223 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1905,(R Z5818 u48 48),Z1905,Z1905⟩,⟨(R u63 Z2839 63),(R Z6905 u85 85),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4176 u84 84)⟩,⟨⟨Z877,Z5374,Z877,Z877⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z7068 u80 80),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,(R Z4583 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5014 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1279 121),Z5547,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2377 126),(R Z6560 u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3581,(R (R Z7446 u80 80) u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z5145 u56 56) u84 84),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1755,Z5726,Z1755,Z1755⟩,⟨(R Z2638 u52 52),(R Z6808 u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3786,(R Z7751 u92 92),Z3786,Z3786⟩⟩,⟨⟨Z629,(R Z5270 u48 48),Z629,Z629⟩,⟨Z1959,(R (R Z5841 u48 48) u60 60),Z1959,Z1959⟩,⟨(R u57 Z2947 57),(R (R Z6936 u80 80) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4235⟩,⟨⟨(R Z913 u84 84),(R Z5395 u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2188,(R Z6196 u92 92),Z2188,Z2188⟩,⟨Z3355,Z7101,Z3355,Z3355⟩,(R Z4655 u48 48)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5045 u60 60),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1363 u31 31),(R (R Z5570 u48 48) u60 60),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2429,Z6715,Z2429,Z2429⟩,⟨Z3644,(R Z7523 u92 92),Z3644,Z3644⟩⟩,⟨⟨Z440,(R Z5168 u84 84),Z440,Z440⟩,⟨Z1791,Z5755,Z1791,Z1791⟩,⟨(R u116 Z2694 116),(R Z6844 u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3841⟩,⟨⟨Z683,(R (R Z5295 u48 48) u56 56),Z683,Z683⟩,⟨(R u7 Z1992 7),Z5956,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6965,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4343 u48 48)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5427,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2224,Z6284,Z2224,Z2224⟩,⟨Z3415,Z7209,Z3415,Z3415⟩,(R Z4703 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4722 u56 56) u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z5448 u100 100),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2234,(R (R Z6312 u80 80) u92 92),Z2234,Z2234⟩,⟨Z3428,Z7221,Z3428,Z3428⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5057 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 Z1385 95),(R (R Z5584 u56 56) u60 60),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2440,(R Z6721 u92 92),Z2440,Z2440⟩,⟨Z3656,(R Z7530 u92 92),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5174 u48 48) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1813 u100 100),(R Z5768 u48 48),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6859,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3875⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5301 u60 60),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u71 Z2016 71),Z5974,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6976 u85 85),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4942,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5481 u48 48),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u76 Z2275 76),Z6392,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3491,Z7307,Z3491,Z3491⟩⟩,⟨⟨Z293,(R (R Z5081 u48 48) u84 84),Z293,Z293⟩,⟨(R u96 (R u95 Z1585 95) 96),(R (R Z5678 u60 60) u100 100),(R u96 (R u95 Z1585 95) 96),(R u96 (R u95 Z1585 95) 96)⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7594 u92 92),Z3710,Z3710⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5199,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1871,(R Z5794 u60 60),Z1871,Z1871⟩,⟨(R u126 Z2806 126),(R Z6889 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4115 u60 60)⟩,⟨⟨(R u1 Z817 1),(R Z5358 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2095 57),Z6040,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7045,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4995 u48 48) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),(R (R Z5525 u48 48) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2326,(R Z6466 u85 85),Z2326,Z2326⟩,⟨Z3533,(R Z7404 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5128 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1712,(R (R Z5702 u56 56) u100 100),Z1712,Z1712⟩,⟨(R u116 Z2589 116),(R Z6787 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3741,(R Z7661 u85 85),Z3741,Z3741⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5248 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1921,Z5824,Z1921,Z1921⟩,⟨Z2863,Z6918,Z2863,Z2863⟩,Z4189⟩,⟨⟨Z888,(R Z5380 u60 60),Z888,Z888⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6122 u85 85),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R Z7076 u80 80),Z3321,Z3321⟩,(R Z4614 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5029 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5555,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z6632,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3593,(R Z7483 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z401 1),(R Z5151 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1760 u100 100),(R Z5733 u48 48),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2645 116),Z6815,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3806,(R Z7763 u92 92),Z3806,Z3806⟩⟩,⟨⟨Z646,Z5277,Z646,Z646⟩,⟨(R Z1972 u104 104),(R (R Z5848 u48 48) u60 60),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2952 121),Z6946,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4248 u60 60)⟩,⟨⟨Z922,(R (R Z5401 u48 48) u60 60),Z922,Z922⟩,⟨Z2200,Z6224,Z2200,Z2200⟩,⟨Z3375,(R Z7134 u92 92),Z3375,Z3375⟩,(R (R Z4667 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4905 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1027,(R (R Z5452 u60 60) u100 100),Z1027,Z1027⟩,⟨Z2239,(R Z6340 u80 80),Z2239,Z2239⟩,⟨Z3446,(R Z7249 u92 92),Z3446,Z3446⟩⟩,⟨⟨Z247,(R Z5063 u84 84),Z247,Z247⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5659 u100 100),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R Z2451 u127 127),Z6730,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3671,Z7545,Z3671,Z3671⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5180 u56 56) u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1817,(R (R Z5772 u48 48) u60 60),Z1817,Z1817⟩,⟨Z2735,Z6865,Z2735,Z2735⟩,Z3884⟩,⟨⟨(R u71 Z742 71),(R Z5320 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2022 71),(R Z5984 u85 85),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z6998 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4948,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1115 88),(R Z5488 u48 48),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u76 Z2284 76),(R Z6410 u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3503,Z7324,Z3503,Z3503⟩⟩,⟨⟨Z297,(R (R Z5086 u60 60) u84 84),Z297,Z297⟩,⟨(R u1 Z1666 1),(R (R Z5687 u48 48) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R Z6764 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,Z7608,Z3716,Z3716⟩⟩,⟨⟨(R u76 Z526 76),Z5203,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1895,(R (R Z5799 u48 48) u56 56),Z1895,Z1895⟩,⟨(R u126 Z2813 126),Z6895,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5363,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2119 121),(R Z6056 u85 85),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),(R Z7058 u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4547 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5003,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1265 121),(R (R Z5530 u60 60) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,(R Z6480 u85 85),Z2336,Z2336⟩,⟨Z3566,(R Z7415 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5133 u84 84) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1726,Z5712,Z1726,Z1726⟩,⟨(R u116 Z2602 116),(R Z6796 u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3775,(R Z7741 u92 92),Z3775,Z3775⟩⟩,⟨⟨Z605,(R Z5253 u100 100),Z605,Z605⟩,⟨(R u40 Z1925 40),(R Z5830 u60 60),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6924,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,Z4200⟩,⟨⟨Z899,Z5386,Z899,Z899⟩,⟨Z2175,Z6160,Z2175,Z2175⟩,⟨Z3328,Z7082,Z3328,Z3328⟩,Z4631⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5036 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1322,Z5561,Z1322,Z1322⟩,⟨(R u126 Z2394 126),Z6662,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,Z7494,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5155 u60 60) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1764 u100 100),Z5738,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2649 116),(R Z6822 u85 85),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3824,Z7799,Z3824,Z3824⟩⟩,⟨⟨Z651,(R Z5285 u48 48),Z651,Z651⟩,⟨(R Z1976 u104 104),(R Z5857 u56 56),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2956 121),Z6952,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4299⟩,⟨⟨Z941,Z5408,Z941,Z941⟩,⟨Z2210,Z6240,Z2210,Z2210⟩,⟨Z3382,(R Z7189 u80 80),Z3382,Z3382⟩,(R Z4683 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4918 u56 56) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R Z5462 u60 60),Z1044,Z1044⟩,⟨Z2244,(R Z6362 u92 92),Z2244,Z2244⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩,⟨⟨Z269,(R Z5067 u84 84),Z269,Z269⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5667 u100 100),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6738 u92 92),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3679,Z7554,Z3679,Z3679⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5187 u56 56) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u40 Z1823 40),(R Z5777 u60 60),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2745 u61 61),Z6873,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5333 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u40 Z2052 40) u48 48),Z6004,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u121 Z3047 121),Z7012,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4488 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4962,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R (R Z5492 u48 48) u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,⟨Z3512,(R Z7354 u92 92),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5095 u48 48) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5691 u48 48) u60 60) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),(R Z6769 u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3725,Z7615,Z3725,Z3725⟩⟩,⟨⟨Z545,(R Z5215 u48 48),Z545,Z545⟩,⟨Z1900,(R Z5812 u60 60),Z1900,Z1900⟩,⟨Z2821,Z6901,Z2821,Z2821⟩,(R (R Z4162 u48 48) u84 84)⟩,⟨⟨(R Z859 u85 85),Z5368,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u121 Z2126 121),Z6076,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7064,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4579 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5007,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1274 121),(R Z5540 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2345,(R Z6546 u92 92),Z2345,Z2345⟩,⟨Z3572,(R Z7422 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5138 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1738,Z5719,Z1738,Z1738⟩,⟨(R Z2634 u52 52),Z6803,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3782,(R Z7747 u92 92),Z3782,Z3782⟩⟩,⟨⟨(R Z620 u15 15),Z5262,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5838 u48 48),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 (R u88 Z2917 88) 116),(R Z6932 u80 80),(R u116 (R u88 Z2917 88) 116),(R u116 (R u88 Z2917 88) 116)⟩,Z4224⟩,⟨⟨Z910,Z5392,Z910,Z910⟩,⟨Z2185,Z6178,Z2185,Z2185⟩,⟨Z3351,(R Z7097 u92 92),Z3351,Z3351⟩,(R Z4651 u48 48)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5040 u48 48) u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5567 u48 48),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 Z2418 63),Z6708,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3635,Z7500,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5165 u48 48) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1787,(R Z5748 u60 60),Z1787,Z1787⟩,⟨Z2659,(R Z6840 u92 92),Z2659,Z2659⟩,⟨Z3837,Z7820,Z3837,Z3837⟩⟩,⟨⟨Z657,(R Z5292 u48 48),Z657,Z657⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5864 u60 60),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2960 121),(R Z6959 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4307 u60 60)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5415 u56 56) u60 60),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2220,Z6264,Z2220,Z2220⟩,⟨Z3388,(R Z7203 u85 85),Z3388,Z3388⟩,(R Z4688 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4931,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,(R Z5471 u60 60),Z1049,Z1049⟩,⟨Z2269,Z6374,Z2269,Z2269⟩,⟨Z3472,(R Z7299 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z288,(R Z5073 u84 84),Z288,Z288⟩,⟨(R u95 Z1485 95),(R Z5674 u100 100),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6751,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3692,(R Z7589 u92 92),Z3692,Z3692⟩⟩,⟨⟨Z493,Z5194,Z493,Z493⟩,⟨(R u40 Z1831 40),(R (R Z5786 u56 56) u60 60),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2770 u85 85),Z6885,(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z4103⟩,⟨⟨(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48),(R Z5353 u100 100),(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48),(R (R (R (R Z781 u12 12) u15 15) u32 32) u48 48)⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z7023,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4503 u56 56) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4975,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 (R u88 Z1223 88) 96),(R (R Z5506 u56 56) u60 60),(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6454 u85 85) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3524,Z7392,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5108 u48 48) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1701 65),(R (R Z5696 u60 60) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6780 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3733,Z7627,Z3733,Z3733⟩⟩,⟨⟨(R u76 Z587 76),Z5227,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1911,(R Z5819 u48 48),Z1911,Z1911⟩,⟨(R u63 Z2840 63),(R Z6907 u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4180 u56 56) u84 84)⟩,⟨⟨Z879,(R Z5375 u48 48),Z879,Z879⟩,⟨Z2151,Z6100,Z2151,Z2151⟩,⟨Z3317,(R Z7069 u80 80),Z3317,Z3317⟩,(R Z4584 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5019 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1280 121),(R Z5549 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2380 126),(R Z6568 u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3582,(R (R Z7447 u80 80) u92 92),Z3582,Z3582⟩⟩,⟨⟨Z387,(R (R Z5146 u60 60) u84 84),Z387,Z387⟩,⟨Z1756,Z5727,Z1756,Z1756⟩,⟨(R u116 Z2640 116),Z6810,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3787,(R Z7753 u92 92),Z3787,Z3787⟩⟩,⟨⟨Z631,Z5271,Z631,Z631⟩,⟨Z1960,(R Z5843 u48 48),Z1960,Z1960⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6938 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4239⟩,⟨⟨(R Z914 u84 84),(R Z5397 u48 48),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨Z3357,(R (R Z7108 u85 85) u92 92),Z3357,Z3357⟩,(R Z4659 u48 48)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5047,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1364 u31 31),Z5572,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2431,(R Z6716 u80 80),Z2431,Z2431⟩,⟨Z3645,(R Z7524 u92 92),Z3645,Z3645⟩⟩,⟨⟨Z459,(R (R Z5169 u56 56) u84 84),Z459,Z459⟩,⟨Z1802,(R Z5759 u60 60),Z1802,Z1802⟩,⟨(R u116 Z2697 116),(R Z6845 u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3854⟩,⟨⟨Z685,(R (R Z5296 u48 48) u60 60),Z685,Z685⟩,⟨(R u7 Z1993 7),Z5960,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z6970,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4362 u60 60)⟩,⟨⟨Z972,(R Z5428 u56 56),Z972,Z972⟩,⟨Z2226,Z6292,Z2226,Z2226⟩,⟨Z3422,Z7214,Z3422,Z3422⟩,(R Z4704 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32282 ok32282)
