import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s29558 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900803497418096664) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 819749693805658152) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 9150539929242110165056) (lf 13624729795) (lf 13624729795)) (node (lf 7449927751) (lf 7674539165976971395084) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 105557411659787) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786663433) (lf 981901273039798312) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 1026937271729553492) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 7010483406417541988374) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 1026926277485690944) (lf 14026940557) (lf 14026940557)) (node (lf 12886352044) (lf 1008900882987483180) (lf 12886352044) (lf 12886352044)) (node (lf 5436448841) (lf 134702523875376) (lf 5436448841) (lf 5436448841)) (node (lf 3326217) (lf 6494001601647080685604) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929289) (lf 136348502573176) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816351084699) (lf 8043735279319965663286) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 7305649318299359805448) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277119) (lf 7674737355146901635140) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138823) (lf 9328558120) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 119852807651368) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8486421118188385828936) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 6272640659568023879692) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 837769590141796363) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 1117018059967332392) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 1117015861346893920) (lf 13893214411) (lf 13893214411)) (node (lf 2007253) (lf 101165136805910) (lf 2007253) (lf 2007253))) (node (node (lf 10403111059) (lf 1117002666804314123) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 1116998268757737524) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229187940496) (lf 1103503967784779846) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211543) (lf 7674701308757696561188) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 7084324427007554584600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1116992771602710582) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382577569822) (lf 7010555456314998652936) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162443))) (node (node (node (lf 1409392645) (lf 125353386082344) (lf 1409392645) (lf 1409392645)) (node (lf 55528357437477) (lf 864793387331960872) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167501956) (lf 8486529204579442917448) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 991273) (lf 7453340366678639755276) (lf 991273) (lf 991273))) (node (node (lf 385041) (lf 1116992772475125814) (lf 385041) (lf 385041)) (node (lf 103915728511141) (lf 9150404810258172526636) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 1103496267042521096) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200477940) (lf 8191120065332397817882) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 14295408773) (lf 1026937272601968724) (lf 14295408773) (lf 14295408773)) (node (lf 100617327796375) (lf 1008926169741606964) (lf 100617327796375) (lf 100617327796375)) (node (lf 134154714497172) (lf 7453115184498247565320) (lf 134154714497172) (lf 134154714497172)) (node (lf 3227943) (lf 828759099868315690) (lf 3227943) (lf 3227943))) (node (node (lf 87971266199692) (lf 8043600154838469885976) (lf 87971266199692) (lf 87971266199692)) (node (lf 175926223028256) (lf 8043735281518988918842) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510288929) (lf 8781532959386884407304) (lf 6510288929) (lf 6510288929)) (lf 3457381))) (node (node (node (lf 1105927) (lf 954857688062918700) (lf 1105927) (lf 1105927)) (node (lf 56628540153895) (lf 105561572507688) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 9150593979034708475980) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941677) (lf 7305649324896429572116) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 1116994970222805003) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 8043699245025388494892) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 1103490770423824406) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884026638398) (lf 7305658338692754096160) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12282224791) (lf 1026943867054456843) (lf 12282224791) (lf 12282224791)) (node (lf 1116998273120780440) (lf 7379562420672666271798) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287332425) (lf 7305604282303086018568) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309873) (lf 8191291214212866113584) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 8486403077401597247512) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695665) (lf 7527172407557188288576) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892579) (lf 7010429357724455305228) (lf 1892579) (lf 1892579)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 1008889888475185176) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 954857684640038952) (lf 15100813471) (lf 15100813471)) (node (lf 8338874188302428700867) (lf 9150566950839874437184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 6125039685380314759180) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 900799099506311300) (lf 116553870114827) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288670245) (lf 1117009263874179112) (lf 3288670245) (lf 3288670245)) (node (lf 110514274869385) (lf 8486511200076538052698) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007267) (lf 6272631657866327261206) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 1116998268757737483) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1116987274044571692) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 134701986283568) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260685) (lf 747687704002871332) (lf 3260685) (lf 3260685))) (node (node (lf 101715631349909) (lf 837753097467265048) (lf 101715631349909) (lf 101715631349909)) (node (lf 846779546229620890) (lf 954863185017077814) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120410617757850) (lf 6494001586253917896712) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408193) (lf 909835982286176326) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 105557411561483) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 136347495333928) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 8412670170690432434248) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913040425) (lf 7305676342096147333132) (lf 6913040425) (lf 6913040425))) (node (node (lf 9887797121270329483274) (lf 900819990360948790) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26941055131661) (lf 136347898544168) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198019) (lf 1117019159881777254) (lf 13893198019) (lf 13893198019)) (node (lf 8523800679) (lf 7674737329858134196246) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 981896878281670732) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1035937872303685684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916739) (lf 134704133767248) (lf 14295916739) (lf 14295916739)) (node (lf 3326231) (lf 7453250308979743342630) (lf 3326231) (lf 3326231))) (node (node (lf 14698111123) (lf 9150359763266782461976) (lf 14698111123) (lf 14698111123)) (node (lf 106115691405495) (lf 8412580091001303466042) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321423) (lf 882806691161735176) (lf 15101321423) (lf 15101321423)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 126450682626059) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 981886979388424232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1035937873914544200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906463915) (lf 8781587004781436207116) (lf 15906463915) (lf 15906463915))) (node (node (lf 385055) (lf 864793392365174842) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 8412553061706957799468) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1103478675124649996) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105589) (lf 909828290133966874) (lf 2105589) (lf 2105589))) (node (node (lf 84022336846697872777953286) (lf 1117009263874179083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 1117015860944044084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005335) (lf 6493920521460625080328) (lf 14967005335) (lf 14967005335)) (node (lf 3162411) (lf 101166478983210) (lf 3162411) (lf 3162411))) (node (node (lf 103364831641740) (lf 7379535382582227583000) (lf 103364831641740) (lf 103364831641740)) (node (lf 106115691421873) (lf 954865384040333370) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490593) (lf 8191246156226359771144) (lf 141302345490593) (lf 141302345490593)) (lf 3539313))) (node (node (node (lf 581639) (lf 1026915282100977708) (lf 581639) (lf 581639)) (node (lf 88859811120682653817520134) (lf 1008916274136809512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 9150621000632472748108) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 8191120062033862934548) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 102263910547514) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 8265096202707324796972) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 1103490771094913056) (lf 7449862223) (lf 7449862223)) (node (lf 141303889002688) (lf 7305703374689027883040) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 13745439023113) (lf 1117015860944044043) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 7527172402059630149686) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 6125039683181291503624) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473717) (lf 909831590682116158) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 9150503878454858579992) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933595545760) (lf 8412616123096857378880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859747) (lf 7674512144379207122956) (lf 1859747) (lf 1859747)) (lf 9060024331)))) (node (node (node (node (lf 548883) (lf 1035911486239457304) (lf 548883) (lf 548883)) (node (lf 15100813465) (lf 1116987273641295912) (lf 15100813465) (lf 15100813465)) (node (lf 55530505183301) (lf 8486529200181396406336) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 7453205258689818394636) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 125351036878859) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 1035947767908483112) (lf 32438747504683) (lf 32438747504683)) (node (lf 936859236700815496) (lf 9150612001129799385178) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023635) (lf 6272640665065582018582) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 954873081225707592) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 1026920777309929524) (lf 12550856883) (lf 12550856883)) (node (lf 114912724066449) (lf 134703463465030) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244303) (lf 765702102512386084) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635278484) (lf 954846689523728408) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1548475) (lf 9150566945342316298294) (lf 1548475) (lf 1548475)) (node (lf 745549) (lf 7305658325498614562824) (lf 745549) (lf 745549)) (node (lf 3547567) (lf 999913472794493008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 112155286634507) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 900819985864507432) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 8412697192288196706376) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121016361) (lf 8191120057635816423436) (lf 8121016361) (lf 8121016361))) (node (node (lf 13758505101) (lf 981884780365135883) (lf 13758505101) (lf 13758505101)) (node (lf 1351106279510458404) (lf 1008900880973856812) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1679437) (lf 1103469878763061256) (lf 1679437) (lf 1679437)) (node (lf 2040055) (lf 999881586957287446) (lf 2040055) (lf 2040055))) (node (node (lf 46732801155093) (lf 1035940073541779532) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 1008918473160097844) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 5903588682303826657288) (lf 1728659) (lf 1728659)) (node (lf 3178785) (lf 891813892429758502) (lf 3178785) (lf 3178785))) (node (node (lf 10805797013) (lf 981868287690702872) (lf 10805797013) (lf 10805797013)) (node (lf 864796144299327646) (lf 8486403096093294919738) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1008928926708908190) (lf 7305766411889671651336) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 8456044555) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642914) (lf 102263037575208) (lf 125355869642914) (lf 125355869642914)) (node (lf 13893181639) (lf 8412670172889455689804) (lf 13893181639) (lf 13893181639)) (node (lf 15235375275) (lf 6493929535256949604372) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187979) (lf 981886979388424203) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 8043645201829859950636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 1103496267310956556) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007229) (lf 8781587012478017601562) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856606773254) (lf 1026940568519524363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 125352782102580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716375) (lf 6051207670890045292552) (lf 16577716375) (lf 16577716375)) (node (lf 3309867) (lf 7453340386469849055280) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 7379562404179991855128) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 8412724206189379584058) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668512) (lf 5534689831825006821388) (lf 140752589668512) (lf 140752589668512)) (lf 3424633))) (node (node (node (lf 1630343) (lf 1116987274648551468) (lf 1630343) (lf 1630343)) (node (lf 100066766635142) (lf 109959619084328) (lf 100066766635142) (lf 100066766635142)) (node (lf 4899528713) (lf 8486484175180238897236) (lf 4899528713) (lf 4899528713)) (node (lf 13503584176538181550126) (lf 855765298966937620) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473609) (lf 954868683179196480) (lf 3288473609) (lf 3288473609)) (node (lf 3288703017) (lf 954857687458938924) (lf 3288703017) (lf 3288703017)) (node (lf 16040730831) (lf 134702523777060) (lf 16040730831) (lf 16040730831)) (node (lf 3318163) (lf 891813892027105312) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 1035953267949748324) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814563866) (lf 8412616117599299239990) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769369) (lf 7010483398720960593928) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408183) (lf 999907981276201030) (lf 3408183) (lf 3408183))) (node (node (lf 14966579351) (lf 8265123213309972791320) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 6051207673089068548108) (lf 125909316706469) (lf 125909316706469)) (lf 83572212170776)))) (node (node (node (node (lf 1138821) (lf 94560953106439) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 105557411659816) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853827) (lf 7822338331533634011208) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 6272631652368769122316) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 136347495333899) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 1035951066443415592) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175202411205714526218) (lf 8486529217773582450784) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1728691) (lf 792716003695263766) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1026930675532202056) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1116994970222805044) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 134702925807678) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178773) (lf 7453277329477995986980) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1035911484024356888) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1008906380545622070) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 7305676339897124077576) (lf 1826911) (lf 1826911)) (lf 3227975))) (node (node (node (lf 872488965) (lf 119852807553035) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1026920777309929512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7822338331541218279556) (lf 8412724213885960978504) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121000009) (lf 8191147079233580695564) (lf 8121000009) (lf 8121000009))) (node (node (lf 13758734477) (lf 1008906381418037302) (lf 13758734477) (lf 13758734477)) (node (lf 97318390292645) (lf 7822239236948668891180) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1103486371437723656) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023607) (lf 6494019610548032061466) (lf 2023607) (lf 2023607))) (node (node (lf 14295408787) (lf 981901276328181844) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 1008922871206674484) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 6493884492663606050824) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178789) (lf 8781505954281794551846) (lf 3178789) (lf 3178789))) (node (node (lf 12684845197) (lf 1116976278525083672) (lf 12684845197) (lf 12684845197)) (node (lf 105015844192414) (lf 8265060181606887161914) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510338081) (lf 7305793433487435923464) (lf 6510338081) (lf 6510338081)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 819749693805658123) (lf 13221601413) (lf 13221601413)) (node (lf 125355869642884) (lf 1008911876090232872) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503843527) (lf 8265123241897275113548) (lf 15503843527) (lf 15503843527)) (node (lf 129757540335786) (lf 7305631310497920057364) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1302667) (lf 1026922978950807610) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 8412616112101741101100) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1103489670777962516) (lf 5436465223) (lf 5436465223)) (node (lf 69826438225983) (lf 6493992592248802672672) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671562903) (lf 1117012562409111563) (lf 10671562903) (lf 10671562903)) (node (lf 136901614297241) (lf 7822257256844736544822) (lf 136901614297241) (lf 136901614297241)) (node (lf 135254830104726) (lf 828744803935240200) (lf 135254830104726) (lf 135254830104726)) (node (lf 3457325) (lf 7674737344151785357360) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 7822320290746845429784) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171377) (lf 9150611983537613340730) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 6124985642184786214924) (lf 15504023779) (lf 15504023779)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 100064618266676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 1026932871938015272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286981) (lf 8486511196778003169364) (lf 5973286981) (lf 5973286981)) (node (lf 909361) (lf 8191246162823429537812) (lf 909361) (lf 909361))) (node (node (lf 5436219409) (lf 981890281211904064) (lf 5436219409) (lf 5436219409)) (node (lf 4362477585) (lf 9150566939844758159404) (lf 4362477585) (lf 4362477585)) (node (lf 14966972615) (lf 1103496268921569316) (lf 14966972615) (lf 14966972615)) (node (lf 3211529) (lf 7305793446681575456800) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233353) (lf 125352782102539) (lf 48930482233353) (lf 48930482233353)) (node (lf 105016045559963) (lf 7822338321638029361206) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 6125057697579801018376) (lf 6376087579) (lf 6376087579)) (node (lf 3440955) (lf 891817185730150462) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293663) (lf 9150593950447406153752) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 8043735284817523802176) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 6272586616372495335436) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 83572212269080))))) (node (node (node (node (node (lf 155653) (lf 918817895927611416) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 837764092583575592) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 954868682575216704) (lf 14161600707) (lf 14161600707)) (node (lf 7449927719) (lf 693631314334793740) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187435657) (lf 109960223064116) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670247) (lf 1008922871206674472) (lf 3288670247) (lf 3288670247)) (node (lf 5436416009) (lf 9150621005030519259220) (lf 5436416009) (lf 5436416009)) (node (lf 974899) (lf 7305631311597431685142) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 1035933476472012864) (lf 10805715081) (lf 10805715081)) (node (lf 11879678096) (lf 9150611975841031946284) (lf 11879678096) (lf 11879678096)) (node (lf 6510223437) (lf 1103490772168654896) (lf 6510223437) (lf 6510223437)) (node (lf 3178765) (lf 828753601907441700) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349911) (lf 136347898544139) (lf 101715631349911) (lf 101715631349911)) (node (lf 855787295844221098) (lf 8265096208204882935862) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122060489244874) (lf 7453223270889304653832) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309887) (lf 891820484265033796) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204359) (lf 100059182333963) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 123151745187880) (lf 2885984291) (lf 2885984291)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 7305658327697637818380) (lf 843877) (lf 843877))) (node (node (lf 9887652990688889487364) (lf 837769595577647158) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 837764100167843978) (lf 125352782102568) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 120410282221763) (lf 9150621013826612281444) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 7305766419586253045782) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1117002668079775816) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 918844280247222324) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728595) (lf 1103496271471706186) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 855774095059959844) (lf 3227927) (lf 3227927))) (node (node (lf 12550660251) (lf 7379472332187444281368) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 7379562422871689527354) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 7305703361494888349704) (lf 15101321435) (lf 15101321435)) (lf 3195211))) (node (node (node (lf 2483134469) (lf 125351036780555) (lf 2483134469) (lf 2483134469)) (node (lf 55528894308389) (lf 900822184887795752) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 9150611991234194735176) (lf 1630279) (lf 1630279)) (node (lf 598057) (lf 891789697939456012) (lf 598057) (lf 598057))) (node (node (lf 647185) (lf 100064618856502) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 7822257251347178405932) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 134699301928968) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410315284664) (lf 7453277323980437848090) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 954846693886673028) (lf 1035944471588290644) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 1026940568519524404) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 630578720528236552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260711) (lf 792726998811541546) (lf 3260711) (lf 3260711))) (node (node (lf 103364831690900) (lf 9150404799263056248856) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441187619047604256) (lf 8265096210403906191418) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332287299617) (lf 7453376393276635529224) (lf 53332287299617) (lf 53332287299617)) (lf 3285391))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 918844280247222312) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528773) (lf 1008918475173527628) (lf 4899528773) (lf 4899528773)) (node (lf 15906676941) (lf 8781388850795878055956) (lf 15906676941) (lf 15906676941))) (node (node (lf 927828394321723526) (lf 1116994971498381370) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 1103472079396962336) (lf 7449731147) (lf 7449731147)) (node (lf 17249018081) (lf 7231889376796291186720) (lf 17249018081) (lf 17249018081))) (node (node (lf 6715326495144419672198) (lf 1035951068658057312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136351858475160) (lf 7822284278442500816950) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526963769429) (lf 7453178234893030866952) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375413) (lf 999895880608448560) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 9150485864056349065240) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 7822320312737077985344) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 7231790286609372577804) (lf 15504007363) (lf 15504007363)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 1008889885857349643) (lf 286731) (lf 286731)) (node (lf 106113677910169) (lf 981879282806915112) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 6272613637970259607564) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 900803497552822404) (lf 119852807651339) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 2751766537) (lf 116556688949288) (lf 2751766537) (lf 2751766537)) (node (lf 114912455614601) (lf 9150593986731289870426) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007251) (lf 6493992586751244533782) (lf 2007251) (lf 2007251))) (node (node (lf 14027071633) (lf 1116998270033264704) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 900819985864507444) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 1103512762401538096) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293453) (lf 828755800930730020) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 864774695634141208) (lf 101715094446217) (lf 101715094446217)) (node (lf 855786745484361882) (lf 8265123229802647207990) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 828753600028393480) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440961) (lf 936857580050448454) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 109960223064104) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 8456142888) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 9150539933640156676168) (lf 117111478853765) (lf 117111478853765)) (node (lf 991335) (lf 7453250294686092181516) (lf 991335) (lf 991335))) (node (node (lf 9731940485) (lf 918834388870463542) (lf 9731940485) (lf 9731940485)) (node (lf 24741897609229) (lf 819749693805723692) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 1103458883646619656) (lf 14698537163) (lf 14698537163)) (node (lf 8523800631) (lf 891795195497594902) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 1008918476045942860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1117002666804314164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916691) (lf 1103512764549021776) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 828759099599880230) (lf 3195163) (lf 3195163))) (node (node (lf 14698373275) (lf 900803493190074392) (lf 14698373275) (lf 14698373275)) (node (lf 106115691405471) (lf 9150449853951027707962) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 891813890416492552) (lf 15101321375) (lf 15101321375)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 136348502523944) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565667) (lf 1008908577555300392) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 1117002667207360584) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040878283) (lf 1071933684510818316) (lf 16040878283) (lf 16040878283))) (node (node (lf 647199) (lf 918836583665713163) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 9150422824656682041388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697860) (lf 134702523580428) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2105581) (lf 101165405241370) (lf 2105581) (lf 2105581))) (node (node (lf 10256524826167014998022) (lf 1117009265149542484) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925158) (lf 123153758814260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161600663) (lf 828743704423596040) (lf 14161600663) (lf 14161600663)) (node (lf 3195179) (lf 999900283755282474) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 8412553050711841521688) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 8265123232001670463546) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345375905) (lf 909801897425715208) (lf 141302345375905) (lf 141302345375905)) (lf 3252619))) (node (node (node (lf 1122439) (lf 1026915279751708683) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 1026930672914726952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453641) (lf 1117004866230616140) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735143) (lf 855785094202769428) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 900825487919087680) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8412670155297269645356) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 1103492970118201376) (lf 14027448523) (lf 14027448523)) (node (lf 3187075) (lf 7674638256163890004000) (lf 3187075) (lf 3187075))) (node (node (lf 48929945346069) (lf 1117015862219309152) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 7822320307239519846454) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 6272613635771236352008) (lf 66526426865689) (lf 66526426865689)) (node (lf 3506485) (lf 104465953390654) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 8043735262827291246616) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 8486403099391829803072) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 666609716570521612) (lf 1876069) (lf 1876069)) (lf 94567060045835)))) (node (node (node (node (lf 548899) (lf 1035911484024225803) (lf 548899) (lf 548899)) (node (lf 12953329809) (lf 94566456066088) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 9150611986836148224064) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 720652912099065868) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 125353654517812) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1117012562409111592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 1026940570264436826) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1116992771199516724) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 134704134553680) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 828746454143238280) (lf 981868287690604568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 8412724203990356328502) (lf 12953559213) (lf 12953559213)) (node (lf 794709) (lf 7674593206973476683784) (lf 794709) (lf 794709)) (node (lf 3227973) (lf 1071971067906162768) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 112159514787880) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 954863182198259752) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8486484168583169130568) (lf 125907840311429) (lf 125907840311429)) (node (lf 991333) (lf 7305703363693911605260) (lf 991333) (lf 991333))) (node (node (lf 11610988677) (lf 981884783653765174) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458380) (lf 1116987273641361452) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 1103472077786349576) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 6272613645666841002010) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981044251920580612) (lf 1035940071326973963) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091751) (lf 1035940071326974004) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 6051162634893771505672) (lf 14698569923) (lf 14698569923)) (node (lf 3211553) (lf 101166210547750) (lf 3211553) (lf 3211553))) (node (node (lf 10805797005) (lf 1008889885857579032) (lf 10805797005) (lf 10805797005)) (node (lf 105565935583414) (lf 9150485882748046737466) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843297) (lf 855758701897170952) (lf 1843297) (lf 1843297)) (lf 3342681))) (node (node (node (lf 13221568645) (lf 94567060111404) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 900825483422728232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486189767) (lf 8486457149184428113996) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857723248842) (lf 828744804740546580) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187975) (lf 981886982677020730) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 8265006130714777223212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027648652) (lf 1103472078591655956) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941693) (lf 8781650062872800903194) (lf 1941693) (lf 1941693))) (node (node (lf 100615582834835) (lf 1026940571136852058) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1117019159478976564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577519767) (lf 6124994647185017716744) (lf 16577519767) (lf 16577519767)) (node (lf 3375405) (lf 855780692129726512) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 9150449835259330035736) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 8486511182484352008250) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564843680) (lf 5682263784414951669772) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3449251))) (node (node (node (lf 22541129293829) (lf 1116987273641295883) (lf 22541129293829) (lf 22541129293829)) (node (lf 126455045701766) (lf 954875276826345512) (lf 126455045701766) (lf 126455045701766)) (node (lf 48933703852101) (lf 9150566961834990714964) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 7305793440084505690132) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 954868679756480523) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 8265123224305089069100) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 1103486373316771876) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 101165807894560) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 1117018060974129252) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 8486403093894271664182) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426767385) (lf 7231844327605877866504) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424567) (lf 1071965575314260038) (lf 3424567) (lf 3424567))) (node (node (lf 14966841503) (lf 8412697165899917639704) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 8265060184905422045248) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 6124994649384040972300) (lf 130307497435301) (lf 130307497435301)) (lf 774702707851493400)))) (node (node (node (node (lf 1204357) (lf 94567060045864) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 109955995041832) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571876035) (lf 8043699260418551283784) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 828752500785184780) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 136348770959412) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 1117015860944044072) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175256455500821782538) (lf 9150612004428334268512) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1108019663920054450) (lf 855785094336987158) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 900825483422728244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 941365585509941392) (lf 1103492972668338246) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195157) (lf 792723700276658212) (lf 3195157) (lf 3195157))) (node (node (lf 50031738740763) (lf 1116976278524985368) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 8486529194683838267446) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 7453250292487068925960) (lf 69825498701915) (lf 69825498701915)) (lf 3260743))) (node (node (node (lf 1409359877) (lf 119856096297000) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 1035927976698888232) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8486511190180933402696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8120999977) (lf 855785093665898508) (lf 8120999977) (lf 8120999977))) (node (node (lf 7527046280383705464964) (lf 1026920777309929483) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 8043600165833586163756) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082885) (lf 1103489669972656136) (lf 114912724082885) (lf 114912724082885)) (node (lf 2039929) (lf 828755800259641370) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 1008922873824018516) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669479) (lf 1026937269984591924) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544182333624451366932) (lf 828739306377019400) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195173) (lf 7674737338654227218470) (lf 3195173) (lf 3195173))) (node (node (lf 10805747853) (lf 6863008534118911098904) (lf 10805747853) (lf 10805747853)) (node (lf 1581121) (lf 8412634134196832010298) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 7453367386077380771848) (lf 53332690018385) (lf 53332690018385)) (lf 3342687))) (node (node (node (lf 11074183301) (lf 837764092583575563) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1026926274868150312) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 9150566957436944203852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857051963562) (lf 720657310145576980) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695883) (lf 1035930175722176523) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 8486403088396713525292) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1103490770289606676) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640414) (lf 828752502127362080) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12282175639) (lf 1117012563684425818) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184537) (lf 8264979114614571089974) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254024700054) (lf 7010438362724686807048) (lf 135254024700054) (lf 135254024700054)) (node (lf 3178801) (lf 891809489148756016) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 8043681219631762702360) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171361) (lf 1026922978078392378) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876195) (lf 6272559594774731063308) (lf 1876195) (lf 1876195)) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 100059182432267) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 1035940071326973992) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 9150593983432754987092) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449747505) (lf 7674755343157132083220) (lf 7449747505) (lf 7449747505))) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 9731940489) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 8412724198492798189612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040714439) (lf 134701180977188) (lf 16040714439) (lf 16040714439)) (node (lf 3227913) (lf 891800693055733792) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929301) (lf 125353654730852) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 8043699250522946633782) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 6272631650169745866760) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473723) (lf 8781541996272953114686) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293657) (lf 9150611964845915668504) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 8265096213702441074752) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 6493947545257412608012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 837753102634795032))))) (node (node (node (node (node (lf 286725) (lf 954846692946640920) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 864785690750451752) (lf 10805829785) (lf 10805829785)) (node (lf 14161633475) (lf 8265123235300205346880) (lf 14161633475) (lf 14161633475)) (node (lf 6912794663) (lf 8191048000041778364428) (lf 6912794663) (lf 6912794663))) (node (node (lf 684626317392527492) (lf 109960491499572) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2751782921) (lf 1026937269984591912) (lf 2751782921) (lf 2751782921)) (node (lf 5973286921) (lf 1117009264277127252) (lf 5973286921) (lf 5973286921)) (node (lf 811059) (lf 720658409657204758) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 1035933474257109003) (lf 11879456905) (lf 11879456905)) (node (lf 105564995944592) (lf 1026915281496997932) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223433) (lf 1103492971191943216) (lf 6510223433) (lf 6510223433)) (node (lf 3195149) (lf 7231871364596804927524) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 774702701744554008) (lf 101715094462601) (lf 101715094462601)) (node (lf 855787295844221082) (lf 8412670160794827784246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122060489244826) (lf 738665111585325064) (lf 122060489244826) (lf 122060489244826)) (node (lf 3350935) (lf 8191246189211708604484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 102258474024971) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 125351036878888) (lf 2886000675) (lf 2886000675)) (node (lf 125907840344261) (lf 918844283602698312) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121016421) (lf 6494019602851450667020) (lf 8121016421) (lf 8121016421))) (node (node (lf 9887797105876965343236) (lf 864791188308672523) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1417261) (lf 1117019159478976552) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1035953267077333092) (lf 13758980291) (lf 13758980291)) (node (lf 8523817079) (lf 855766398478565398) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161207443) (lf 109960223506504) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 1008916274136809524) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 134703731114058) (lf 1745107) (lf 1745107)) (node (lf 3277079) (lf 891802892078989348) (lf 3277079) (lf 3277079))) (node (node (lf 14698143899) (lf 8043555118842196099096) (lf 14698143899) (lf 14698143899)) (node (lf 96111964126363120197550110) (lf 7822284280641524072506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 792708307113869320) (lf 123710025195727) (lf 123710025195727)) (lf 3244363))) (node (node (node (lf 4630618117) (lf 125353654517800) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 918836583665713192) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 1026930674659786824) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040960227) (lf 936825694213242892) (lf 16040960227) (lf 16040960227))) (node (node (lf 253963) (lf 100064014286859) (lf 253963) (lf 253963)) (node (lf 130304007577765) (lf 8043618180232095678508) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1103463281961631756) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905708437688) (lf 7674638252865355120666) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 1035944469373550603) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1117012562409111604) (lf 135802505322663) (lf 135802505322663)) (node (lf 134154714382484) (lf 6051198663690790535176) (lf 134154714382484) (lf 134154714382484)) (node (lf 3309863) (lf 855785095679164458) (lf 3309863) (lf 3309863))) (node (node (lf 103364831690892) (lf 819738703521300504) (lf 103364831690892) (lf 103364831690892)) (node (lf 175926222913568) (lf 8412670162993851039802) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490641) (lf 7674737322161552801800) (lf 141302345490641) (lf 141302345490641)) (lf 3309935))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 954873077803057192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 8486529206778466173004) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 828753600833699860) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 102263642112058) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 9150503889449974857772) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 1103478676466827296) (lf 6375989319) (lf 6375989319)) (node (lf 17249018049) (lf 7453250305681208459296) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253401) (lf 1035951066443415563) (lf 1253401) (lf 1253401)) (node (lf 1116998273120780440) (lf 8265006136212335362102) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332287332377) (lf 693629115311538184) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391797) (lf 1071953475720118320) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 900803496814116888) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 8043681241621995257920) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 7305577262904345001996) (lf 15504007331) (lf 15504007331)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 1026904286984699928) (lf 548875) (lf 548875)) (node (lf 10805780625) (lf 1008900880973791272) (lf 10805780625) (lf 10805780625)) (node (lf 42336097181763) (lf 8486511185782886891584) (lf 42336097181763) (lf 42336097181763)) (node (lf 127008828350631) (lf 7231844329804901122060) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900803498022609030) (lf 119856096297012) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288670217) (lf 1008926169741606952) (lf 3288670217) (lf 3288670217)) (node (lf 114912455598217) (lf 1008926171754922074) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007219) (lf 828752501456273430) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 105561572507659) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 954863182198259764) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 134702926594110) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162383) (lf 7231889378995314442276) (lf 3162383) (lf 3162383))) (node (node (lf 101715631349897) (lf 900803493189976088) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953559227) (lf 8412697182392592056374) (lf 12953559227) (lf 12953559227)) (node (lf 794715) (lf 7010510420318724866056) (lf 794715) (lf 794715)) (node (lf 3473729) (lf 8191291226307494019142) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 109960491499560) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 837769590141796392) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 954873080621727816) (lf 125907571875973) (lf 125907571875973)) (node (lf 843849) (lf 7674611223571009454092) (lf 843849) (lf 843849))) (node (node (lf 112709673787525) (lf 954863182198259723) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 864785690750517292) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 1103463281693196296) (lf 14698504387) (lf 14698504387)) (node (lf 7986798647) (lf 8191246163922941165590) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1026932874287022156) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 109959619084340) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794259) (lf 5460866824533992112136) (lf 1794259) (lf 1794259)) (node (lf 3244315) (lf 7010555472807673069606) (lf 3244315) (lf 3244315))) (node (node (lf 120409073901723) (lf 918817891967991832) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372703) (lf 8265042167208377647162) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 936849886690279432) (lf 14967070927) (lf 14967070927)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 136347495235595) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 1026922976333217832) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106405347334) (lf 8043735291414593568844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040878251) (lf 8781650055176219508748) (lf 16040878251) (lf 16040878251))) (node (node (lf 647215) (lf 954865381221548043) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 7379562415175108132908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936861435992506508) (lf 1103490769752735756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105533) (lf 7453340374375221149722) (lf 2105533) (lf 2105533))) (node (node (lf 10256632912558071889926) (lf 116556688949259) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 1035953265466703924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716423) (lf 7305577260705321746440) (lf 16577716423) (lf 16577716423)) (node (lf 3244331) (lf 8191210146121038413866) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 9150422813661565763608) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 8412697184591615311930) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668560) (lf 936823495189987336) (lf 140752589668560) (lf 140752589668560)) (lf 3375481))) (node (node (node (lf 1237127) (lf 1026915282369413164) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1035937872303685672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286983) (lf 8265123246295321624660) (lf 5973286983) (lf 5973286983)) (node (lf 8523735119) (lf 891813891221798932) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 918839882200645643) (lf 5435957261) (lf 5435957261)) (node (lf 4362477615) (lf 8486457131592242069548) (lf 4362477615) (lf 4362477615)) (node (lf 14027448519) (lf 134700912541728) (lf 14027448519) (lf 14027448519)) (node (lf 3195139) (lf 8781442900588476366880) (lf 3195139) (lf 3195139))) (node (node (lf 18143619768329) (lf 123153758814219) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814629418) (lf 8043681236124437119030) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769417) (lf 6493974564656153624584) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522869) (lf 936857586492899398) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 8265096191712208519192) (lf 14966579355) (lf 14966579355)) (node (lf 9445602264933327044768) (lf 9150485886046581620800) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778560549) (lf 8191020978444014092300) (lf 6778560549) (lf 6778560549)) (lf 83571943735320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976279532273688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 100059182432296) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 9150620994035402981440) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 8781370831999322030092) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 126450682724363) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 119855223881768) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514207752328) (lf 9150621008329054142554) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859795) (lf 747680007421476886) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1008916274136809483) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 954865381221548084) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 16443179096) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293455) (lf 7010555471708161441828) (lf 3293455) (lf 3293455))) (node (node (lf 828750302635278472) (lf 1008889885857480728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1581245) (lf 8486511180285328752694) (lf 1581245) (lf 1581245)) (node (lf 794701) (lf 747672310840082440) (lf 794701) (lf 794701)) (node (lf 3162439) (lf 8781650092559614853200) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 116557292929064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 981884780365135912) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 9150566955237920948296) (lf 125908377182341) (lf 125908377182341)) (node (lf 827465) (lf 7453277316283856453644) (lf 827465) (lf 827465))) (node (node (lf 13758472325) (lf 1008906381149601846) (lf 13758472325) (lf 13758472325)) (node (lf 1351104630041640972) (lf 94566456131628) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 1103478674856214536) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023655) (lf 7453205266386399789082) (lf 2023655) (lf 2023655))) (node (node (lf 10268876947) (lf 1117004866834595916) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091735) (lf 1117004865827602484) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 6124949611188743929864) (lf 14698569875) (lf 14698569875)) (node (lf 3244321) (lf 1071957877524906022) (lf 3244321) (lf 3244321))) (node (node (lf 12684894363) (lf 1026904284635496472) (lf 12684894363) (lf 12684894363)) (node (lf 105565935583390) (lf 900822188511789114) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510338137) (lf 8191210127429340741640) (lf 6510338137) (lf 6510338137)) (lf 3211615))) (node (node (node (lf 10000375941) (lf 94561490010123) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 954868679756480552) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503794375) (lf 9150539935839179931724) (lf 15503794375) (lf 15503794375)) (node (lf 130857723248810) (lf 7010438369321756573716) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302673) (lf 1008908580441292858) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 8412580083304722071596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 1103478675661520916) (lf 1695823) (lf 1695823)) (node (lf 140753864851644) (lf 6125057710773940551712) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10268893331) (lf 1035947767908483083) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 136347898544180) (lf 106115288719513) (lf 106115288719513)) (node (lf 135254830104774) (lf 6272568599774962565128) (lf 135254830104774) (lf 135254830104774)) (node (lf 3391789) (lf 7305793455477668479024) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 864774699795087384) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 9150593969139103825978) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589553824) (lf 5903624713299868942348) (lf 140752589553824) (lf 140752589553824)) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 1116987274916986924) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 981896874993221672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416069) (lf 981901275455766612) (lf 5436416069) (lf 5436416069)) (node (lf 16040902862) (lf 7674737328758622568468) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288604689) (lf 954868683447631936) (lf 3288604689) (lf 3288604689)) (node (lf 4362477613) (lf 8412697176895033917484) (lf 4362477613) (lf 4362477613)) (node (lf 14966972619) (lf 1103490771363348516) (lf 14966972619) (lf 14966972619)) (node (lf 3383707) (lf 7453340377673756033056) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233365) (lf 1117018059967332363) (lf 48930482233365) (lf 48930482233365)) (node (lf 11584834533905444192282) (lf 9150485880549023481910) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691792317210304249880) (lf 7305631303900850290696) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3359035) (lf 114361558040656) (lf 3359035) (lf 3359035))) (node (node (lf 8191210140627843104918) (lf 8486484142194890063896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 8486421113790339317824) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 6272568601973985820684) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 774702701744422923)))) (node (node (node (node (lf 1335429) (lf 94560953106443) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624741008) (lf 112155286732840) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 117111747289283) (lf 8265060189303468556360) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108012517094375590) (lf 7453223273088327909388) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1400971) (lf 8456142859) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 123153758814248) (lf 11611234467) (lf 11611234467)) (node (lf 12175256455500754599946) (lf 1026943868799320160) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040053) (lf 891813891356016662) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 1035937872303685643) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856932) (lf 1008911876090232884) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322190992) (lf 1103496271203270726) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227925) (lf 855785095276511268) (lf 3227925) (lf 3227925))) (node (node (lf 10404224882845061103626) (lf 83571339755544) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244527) (lf 9150611981338590085174) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393756454942) (lf 765686709349597192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 123154362794024) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275619) (lf 1116992771199516712) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670170696942895236) (lf 9150593976835685220424) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778593321) (lf 891813890684928012) (lf 6778593321) (lf 6778593321))) (node (node (lf 139275) (lf 1116992772206690358) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 8264961094718503436332) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 1103490769484300296) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147481) (lf 7010528444612839030810) (lf 8121147481) (lf 8121147481))) (node (node (lf 14295441557) (lf 1008922874092453972) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841255) (lf 1117009263874179124) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 7231754255613330292744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162407) (lf 891803991590617126) (lf 3162407) (lf 3162407))) (node (node (lf 12684894357) (lf 7084369463003828371480) (lf 12684894357) (lf 12684894357)) (node (lf 35738356162593) (lf 9150503897146556252218) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018337) (lf 7674728314962298044424) (lf 53332690018337) (lf 53332690018337)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 864785690750451723) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 1035933474257109032) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 8412724216084984234060) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 6125057704176870785044) (lf 1941733) (lf 1941733))) (node (node (lf 1302663) (lf 1116994970222804999) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 9150485875051465343020) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1103473178237517846) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640382) (lf 7305649331493499338784) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615985488019) (lf 119855223881739) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897432) (lf 8412553067204515938358) (lf 105565532897432) (lf 105565532897432)) (node (lf 135254830006422) (lf 7305586267904576503816) (lf 135254830006422) (lf 135254830006422)) (node (lf 3244337) (lf 8191246178216592326704) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 8265042148516679974936) (lf 6375596055) (lf 6375596055)) (node (lf 106115557105825) (lf 9150620990736868098106) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 6493920523659648335884) (lf 15369789635) (lf 15369789635)) (lf 3359103))) (node (node (node (lf 79791760605869319544422404) (lf 102258474123275) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 1117004865827602472) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899512329) (lf 1008922873220038740) (lf 4899512329) (lf 4899512329)) (node (lf 663601) (lf 7305604289999667413014) (lf 663601) (lf 663601))) (node (node (lf 10805715085) (lf 1008911878976176192) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 8486511174787770613804) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 1103503965503078436) (lf 16040845519) (lf 16040845519)) (node (lf 3260681) (lf 8781587015776552484896) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 1117019160485757030) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 8265060179407863906358) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522875) (lf 999903577189843006) (lf 3522875) (lf 3522875))) (node (node (lf 10625612834976808763408) (lf 9150620972045170425880) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161584323) (lf 8412670166292385923136) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 828747003226963980) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 837753097467133963))))) (node (node (node (node (node (lf 548869) (lf 981868290979348504) (lf 548869) (lf 548869)) (node (lf 12953329823) (lf 900814488306286632) (lf 12953329823) (lf 12953329823)) (node (lf 15235375299) (lf 8412697187890150195264) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 8781343810401557757964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379382255801213173892) (lf 112155286732811) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 1035944469373550632) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 8412724223781565628506) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023669) (lf 6125057705276382412822) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 1116998269764829248) (lf 14026940553) (lf 14026940553)) (node (lf 12886352016) (lf 9150620983040286703660) (lf 12886352016) (lf 12886352016)) (node (lf 101553310987325458780586000) (lf 1103496269726875696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 7453232293481722200100) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 83566373699608) (lf 88520954912905) (lf 88520954912905)) (node (lf 855787295844155546) (lf 9150539923744552026166) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489179290) (lf 6272640657369000624136) (lf 122060489179290) (lf 122060489179290)) (node (lf 3375425) (lf 936856480538820676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 105562176487464) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 126450682724392) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 8265096218100487585864) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913040457) (lf 828755799320117260) (lf 6913040457) (lf 6913040457))) (node (node (lf 81000834017446539126980612) (lf 900819990092513334) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 126452293746728) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698520779) (lf 1117018060370149476) (lf 14698520779) (lf 14698520779)) (node (lf 8121147447) (lf 882787996242837526) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 981896874993221643) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1026930672914726964) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 1103512764146368586) (lf 14698586323) (lf 14698586323)) (node (lf 3293463) (lf 6494019617145101828134) (lf 3293463) (lf 3293463))) (node (node (lf 12550627475) (lf 8412490000317058220056) (lf 12550627475) (lf 12550627475)) (node (lf 96114251527134608588390430) (lf 8265006138411358617658) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 855785093397463048) (lf 123710025195679) (lf 123710025195679)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 126452897726504) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 954865381221548072) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027628456416746422278) (lf 9150620998433449492552) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15906660523) (lf 8191291194421656813580) (lf 15906660523) (lf 15906660523))) (node (node (lf 385035) (lf 864793387331960843) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 8264979109117012951084) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1103472078054785036) (lf 130306155323533) (lf 130306155323533)) (node (lf 140754200461496) (lf 8191147086930162090010) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 30238650343447) (lf 1117009264881107028) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 1026943867054456884) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005383) (lf 6124985639985762959368) (lf 14967005383) (lf 14967005383)) (node (lf 3326247) (lf 909828291207708714) (lf 3326247) (lf 3326247))) (node (node (lf 103364428988556) (lf 7084387477402337886232) (lf 103364428988556) (lf 103364428988556)) (node (lf 106115691421881) (lf 9150539925943575281722) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025113761) (lf 891787498916200456) (lf 123710025113761) (lf 123710025113761)) (lf 3482023))) (node (node (node (lf 319495) (lf 1008900880973791243) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 981894675969933352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 9150611993433217990732) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 7453250299084138692628) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 102263037575179) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 8043735273822407524396) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 134702523744288) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 8191120068630932701216) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 1117015861950873696) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261784) (lf 9150449851752004452406) (lf 136352328261784) (lf 136352328261784)) (node (lf 66526426865737) (lf 6051252706886319079432) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424565) (lf 891817192172601406) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 8043699234030272217112) (lf 14966595743) (lf 14966595743)) (node (lf 7121298999747529801888) (lf 8265042170506912530496) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859779) (lf 7453151215494289850380) (lf 1859779) (lf 1859779)) (lf 83571943604235)))) (node (node (node (node (lf 286739) (lf 1026904287253135384) (lf 286739) (lf 286739)) (node (lf 12953329817) (lf 1026915279751708712) (lf 12953329817) (lf 12953329817)) (node (lf 46734412161093) (lf 1008911878103760960) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 7305631306099873546252) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1138699) (lf 123154631229492) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1026940568519524392) (lf 1400875) (lf 1400875)) (node (lf 114362699792580) (lf 8486529214475047567450) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023651) (lf 738672808166719510) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 918844284206678088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 1008906378532012084) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 134703329247300) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211535) (lf 7453250307880231714852) (lf 3211535) (lf 3211535))) (node (node (lf 720660063086346376) (lf 918817891967893528) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685107373) (lf 8486484158687564480566) (lf 12685107373) (lf 12685107373)) (node (lf 745557) (lf 7231871349203642138632) (lf 745557) (lf 745557)) (node (lf 3522881) (lf 999907975236354118) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 112159246352424) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 864791188308672552) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 8265123239698251857992) (lf 125908377247941) (lf 125908377247941)) (node (lf 843817) (lf 765688908372852748) (lf 843817) (lf 843817))) (node (node (lf 11611021453) (lf 954863185889493046) (lf 11611021453) (lf 11611021453)) (node (lf 11068262641749675245580) (lf 954857684640104492) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 1103464381204840456) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 936831191771381782) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 1026932871938015243) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 954875276826345524) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 5534653800828964536328) (lf 1728707) (lf 1728707)) (node (lf 3326235) (lf 855785095410728998) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539877081226) (lf 954846689523826712) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 8412616119798322495546) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 101164197281800) (lf 14967070879) (lf 14967070879)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 136348770959400) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 1116994970222805032) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 8265096220299510841420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040681643) (lf 6124994653782087483412) (lf 16040681643) (lf 16040681643))) (node (node (lf 81605370723245044590002182) (lf 954865384912748602) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 7822284272944942678060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 1103492968776024076) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007277) (lf 8191291202118238208026) (lf 2007277) (lf 2007277))) (node (node (lf 10256632915856673923078) (lf 1008926172627337306) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 1117018059967332404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966907031) (lf 666607517547266056) (lf 14966907031) (lf 14966907031)) (node (lf 3260715) (lf 891806190613872682) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 837753102030815256) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 9150566947541339553850) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709957996704) (lf 8781587002582412951560) (lf 123709957996704) (lf 123709957996704)) (lf 3408249))) (node (node (node (lf 1368199) (lf 1035922479140667403) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 1117002666804314152) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 8412697198885266473044) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523735087) (lf 101165002588180) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731785) (lf 918839886428602432) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 9150539918246993887276) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966989007) (lf 1103478676735262756) (lf 14966989007) (lf 14966989007)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619))) (node (node (lf 48930482233367) (lf 1035953265466703883) (lf 48930482233367) (lf 48930482233367)) (node (lf 1414164371814629402) (lf 8265042165009354391606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287234073) (lf 828750301493461000) (lf 53332287234073) (lf 53332287234073)) (node (lf 3359031) (lf 108863999901766) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 9150539907251877609496) (lf 12819095703) (lf 12819095703)) (node (lf 9445602263833815416992) (lf 900825487046672448) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603336999258325028) (lf 8781316788803793485836) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 83565568262155)))) (node (node (node (node (lf 1106053) (lf 1116976279800709144) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 102258474123304) (lf 15101075617) (lf 15101075617)) (node (lf 97926681079912863791333380) (lf 1116998269160849472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 6125057699778824273932) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 614411) (lf 136348502523956) (lf 614411) (lf 614411)) (node (lf 10994520700901422022666) (lf 1026943867054456872) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114362699792520) (lf 1117012562812010586) (lf 114362699792520) (lf 114362699792520)) (node (lf 1859763) (lf 6494019608349008805910) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1008908577555300404) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 1103490773108179006) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326223) (lf 7231916400593078714404) (lf 3326223) (lf 3326223))) (node (node (lf 828750302635262088) (lf 1026904284635398168) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1548461) (lf 9150593966940080570422) (lf 1548461) (lf 1548461)) (node (lf 696397) (lf 6494019600652427411464) (lf 696397) (lf 696397)) (lf 3211591))) (node (node (node (lf 1089541) (lf 116553870016523) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 1008906378532012072) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167502018) (lf 981894678385999944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827433) (lf 792710506137124876) (lf 827433) (lf 827433))) (node (node (lf 112711552835717) (lf 1008906378532012043) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510409228) (lf 7379517379178834346028) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 134702523547656) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 7453223280784909303834) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108257235091) (lf 1117004865827602443) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 981901273039798324) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 6272523563778688778248) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 7305766428382346068006) (lf 3277089) (lf 3277089))) (node (node (lf 10403094669) (lf 1035911484024455192) (lf 10403094669) (lf 10403094669)) (node (lf 105565935550622) (lf 7822338323837052616762) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510338129) (lf 8781505937789120135176) (lf 6510338129) (lf 6510338129)) (lf 3277151))) (node (node (node (lf 11074117765) (lf 94567328546860) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 981890277923356712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 954875279644983372) (lf 15503777987) (lf 15503777987)) (node (lf 130857723052202) (lf 675621313871790100) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695889) (lf 1026922976333217803) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 69826975096895) (lf 6272631663363885400096) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 100615985504407) (lf 1117012563415990362) (lf 100615985504407) (lf 100615985504407)) (node (lf 136902151184567) (lf 7379535399074901999670) (lf 136902151184567) (lf 136902151184567)) (node (lf 122059885166742) (lf 6493929528659879837704) (lf 122059885166742) (lf 122059885166742)) (node (lf 3440941) (lf 882802289893998640) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 7527172385566955733016) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 1008908579568877626) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 94566456066059) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 126456052375686) (lf 1008918473160097832) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535120437257) (lf 8412724220483030745172) (lf 44535120437257) (lf 44535120437257)) (node (lf 909393) (lf 891794095985967124) (lf 909393) (lf 909393))) (node (node (lf 5436088337) (lf 981890277923356683) (lf 5436088337) (lf 5436088337)) (node (lf 4362477609) (lf 8486484153190006341676) (lf 4362477609) (lf 4362477609)) (node (lf 16040714443) (lf 1103492970386636836) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 855771896036704288) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 1117018061242564708) (lf 48929945329673) (lf 48929945329673)) (node (lf 105016045559979) (lf 900819989488533558) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 720650713075810312) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 7674737351848366751806) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 9150566928849641881624) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 6493929530858903093260) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 83571943833624)))) (node (node (node (node (lf 1597573) (lf 3489988619) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 116553870114856) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8412634141893413404744) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720617126) (lf 738667310608580620) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1663115) (lf 837769595309211702) (lf 1663115) (lf 1663115)) (node (lf 12550774955) (lf 1035953265466703912) (lf 12550774955) (lf 12550774955)) (node (lf 120410416455883) (lf 9150621011627589025888) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 936849887629803542) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1117002667811340360) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856916) (lf 1026926274868150324) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008921229322158224) (lf 134703462678598) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162391) (lf 936849888569327652) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 774702702281457688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956091) (lf 9150620988537844842550) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932668928030) (lf 828759097586614280) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 123151745089547) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 100064014286888) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 1008916276150272072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 991305) (lf 909828289194442764) (lf 991305) (lf 991305))) (node (node (lf 253969) (lf 1116992771199516683) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 8412535047308448284716) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 1103492968507588616) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 7674611231267590848538) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108257235077) (lf 1026937269984591883) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 116556688949300) (lf 105015642841239) (lf 105015642841239)) (node (lf 134154714497220) (lf 7305541231908302716936) (lf 134154714497220) (lf 134154714497220)) (node (lf 3211559) (lf 8191246172719034187814) (lf 3211559) (lf 3211559))) (node (node (lf 12684894349) (lf 7379517368183718068248) (lf 12684894349) (lf 12684894349)) (node (lf 175926223028272) (lf 918836587021303866) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332689952801) (lf 882780299661443080) (lf 53332689952801) (lf 53332689952801)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 918828887084204043) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 1116998268757737512) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 8486511192379956658252) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941709) (lf 6493992585651732906004) (lf 1941709) (lf 1941709))) (node (node (lf 1695879) (lf 1116994971229945914) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 7822338316140471222316) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 134702523662358) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563509310) (lf 6494001599448057430048) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12282159251) (lf 1026943869403299936) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 9150422830154240180278) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568218308758) (lf 675614716802023432) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260721) (lf 936845485422542896) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 8412616101106624823320) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 1116994970625966138) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603)) (lf 3383707))) (node (node (node (lf 79791760605869320014209030) (lf 102263909990452) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2751782949) (lf 112158642372648) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 9150611997831264501844) (lf 5973352521) (lf 5973352521)) (node (lf 202317522141232) (lf 828750302432985110) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11879456909) (lf 1026926274868150283) (lf 11879456909) (lf 11879456909)) (node (lf 105564995944592) (lf 9150593961442522431532) (lf 105564995944592) (lf 105564995944592)) (node (lf 1712209) (lf 134701315194918) (lf 1712209) (lf 1712209)) (node (lf 3293449) (lf 1071944679627096096) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 1117019159478976523) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911211163) (lf 9150503894947532996662) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162431) (lf 1071961172301512766) (lf 3162431) (lf 3162431))) (node (node (lf 10625756950164884619280) (lf 1116976278928293912) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235326147) (lf 8486457142587358347328) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455)) (lf 864774695634010123))))))
set_option maxRecDepth 524288 in
private def p29558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38a87fc22704a91c4e22a855a819f033c38987c30f6e167287ec06b00a2022287dc713019d41ce0c29072a0d3135c83450f980a23f2a08ac115033943de0f18558a193043427680e2a0f70434391c4ef01c505f60b1801b20f502160be80848e23018c06780630e221f2c39190c883fb0ef40fe50c9a192052287ac7950ded43ce08b81d520a143c6258851aa1df427410150ed89fa157a811c2df204543ae0bc81fea1d3043487347a38fb21e8a873c09d01c5439603180cf0e1a1f5c37b807b000a096238fd03b0e3d1e66067870d0e221f5c3e586f70f3201e40038446a1c704342ea50e180de038a86dc1d70126436a86fc0d7060543761938744a1b7045c1939050a1b3035c18350c781e2137c86350d589ae018c1fb90d4a1af018c86ac46b0891433e86780cea1a7018c235844ca1a303f407150cf8e221bec03d47178e2e033a2d0c6d90b41433615283028297018c0b6814aa197035418150c9864a09c2863c28d08e21bbe03186eea18b1c34067425984b2099a861c39f1459427e0b6909ea183018c13e803d00ed1d7637d875ca17f05b4077828105b21d12816c063007e11f403c43a78396035436c83a707760c1a3a2c06320ba1ee43a28265001e0014816505d80c61bfc393905ca17b018c0b6814ea1771b641d347818f861e0285cd0570e591d463dc87508f271f2c3c950b784520b4283ac11920e91e7e3c2879ea16b0f3418342bf80ae0afc859c229049d1c3e1b580cf0e1e0672858c0ff05fd41be83781fca093089c82450af80c6039c0518079215b1bec38350ab822e0522149c36b052542a60f583b4a14f025414947658fb61d92852c2ef0789428e1cf83bea1431f843bbc7db0eed427e03180ef039e07f40a4909da0ae1cd284dc0d5060d42663a887b90e150b0e07f82c305fd425e0848306a10b0c341cf9084a12b1f443c55093873e4182848c057038d423e2d884f90ab5423610783e8a11700bc138500385ee0efa3bad0030ee91f463e987d08e2b1c540675089861a0c7a843c30d06dd42161b79083877e1bd637a8774a1030c3418e507f83d60ee283ec30f07460dba83dc1030302021283cc4f101c541de27e85b0a0eb01b40f7833502c5418618690608e931f5c3a4507381f60212838c2250c0e09b23a0c7cb0e8141be39a86fb8f961bea827c0670502413a836c065029541ae0b681fca0a30194828506981f2033a830c31d1ffe0dba3efc7df0ee93f6e0278fdaa09f00ec03b47658eca0c72382c7d90e091d2e04a8067044a418414a873f0e7b1f643a546f180ce4182375c73d0e8a1bac37886f70f3a413a833c711019d1bbe067870d0e221bac37786f70f32413e827807aa0cb1f2c3cc50638e8a1ee43ce5061844a099a82fc3f7089d417603b80030291416e04f905989d6038a82ad055019d414e82980cea0af1f2c39150558e461f2c38850538e263f5c0a45051819e1c44377872302a11d863788760a09f001c224504d8fae1c7a819c0652065412e032803d01de05b4810c077019e408437b504980de0ccc1385029a0521cf2823c1d5029141163eb873ca08701ac042472b8fb21caa3cac7d70f29410606787110dde1e64223503f819e1c3e39587d90e1d40f61e983b4a0771bac81cc73103fd40de39e87d70e6140d606790210e6140ce08b9031819e1c443778723029540be08c81628e4b1c943e18742a05b052403b902b8e3e40a63eb86f6a04f1ccc38dc7d90e354096378874484b31d1406786f10e290946128801d04b1408e11282648eb70bec067875b20431f5c386501f80de089c138408b80d6022a80ec06f044e09ca80dc01f0066093a7dbc0531f6d06be04d81aea0331a84211853e9fff3ffc3ba50178d421b0a80ac23104661a6a360c69d0d81404e0ad834ea0231f6c3b2500f8f160efa1abc6b30d3a1b941ab86c2a01b1a9435f500b9fa600d237ac6f50f0d40262c98aeaa00f1aac36f500583f60f02801c6f50f0e0f02800c3c106561e1c3b7c7df0edd1d9e3508525027a1502379c76707821bcc3c547dd8fba3ffe3ef87628813115c2044ffd86160c7a7fdc1270d35094e02d82529ff3085c2ea4ff78de61dcc1954ff58fa61d9a7f9c0b1042a07127f8c6891f55148632f84a70995145e28b80d70a413fbe34f853e9fdb006c01884389fd708ac11483889fd3153c2a3812a9fcf01ac08280849f7f10047df4fe59fca37342348dc69fcb11fc2368dc49fc70e3c1c44fe18d621b123bfc7d70efd3f7e1c986d49fbb01c435a845a9fb701ac0818187010d3f663cd8fd78f861c927eac0db01be00d27e9c22b045a1a6a2abc6b50aae01c4279845a9fa31ac43604fcf89fa038a363c6e50d8d3f3635786c49f97040c035818d01093f2634e86c69f8f01ac08280889f8b04241824fc382123f061ef83069f7f027c27984ae8abb157434885568b97172c36a4fbd8b8a1b527ddc5590aae1ad47dc4fb3813e0fec7d94fb989da01c424383f908b53ede0358107091a02227dac06b09da122c22d4fb3897613ac2574fb18d4e15c435f4faf872e1b527d6c68b1f570e5436a4fa9845e0a8a7d3c6990d2207a40f5834c9f4b01740e44fa38c2609e2286c50d0a2a038a7d0c6dd0f9a3e7e3ef87dc9f3b1a9c35f452b8a5214ac01a4f9b861e0e6c1b64279845e09e27ccc2f505613e5e280850518c1) (ReplayFast.packedGroup 6 0x160a8fec6b902b615628fdc1ab0b0947e62ef8034a3ef1a7c88a51f58b1a25542c9894523e7149c29f51eda3da0c7a8f8c1410a8547be2ef85dd006947b634186bea3d7149c2c151e98356479e2968584a3cb165c4a251cb812602541c791caa3c70e3c36a51e1871e21ba84ad0950781477e10a820901c5477609e8540a3b7024404a8395072e241443791d985ea0aca8ebc64110914756214853ea3a70a7c32a51d1856a08fc42451cf8722236a8e6c29f0705472e46d91c9912a471e186837286eb0c3c1d18374a0ff0dfc83f51c580ce1e74832902520ce002c13350d1813243428e1c01b049d470614691bf87ee11c48dec449237743d403d51b983ce042c39147d980ca1f647ec8150a36f1a7c12a51b5807e03c4146847d00f546ce2f08652a36300fc23284491eaf43d403c4f559eae3d6c23d8f549eaf11942378f56a35f16b48d6c52d0b0546ae33384d0a353035c2f08674a2c7028c8b181fea34f05fc0b1502f877a074481751a583b60c9c0a451a38a5a168c2c14197832e058a3a8c2df044a1d42022c0ed008a12e4053515b8cba456a8d0c1e307a608728cfc10d0605467605c81c4a33700f403d51138bd2444a8ccc6090c1e1a6a8cbc79f088d1c3e04a82e10e1d4656238860500fa40a68148266a1570c9c855872504c9464e1e6918a87bb0f941ee86d4a32313b422d518f8a4a14fa89ac2c72269463611090c1205209928c5c10d060d462603681ef01c5461e1e682fea30b0f6436a518380f242b4052518183e2058a8bfc65f0cb145f60829144a2f70f341d851798bb617d28a2c04f228945c61da83b7072245c28bbc1851fcd44060369100a2eb12c4052517387aa1b520cec36b03ae06728b8c311071145be1d580e2a2db07cc83d516b83e63f3a8b4c67522cf178432c51658a4a40628b1c7050e65458627e8674a2bf0c94135515d868e0cfc34d515b8bb619628acc72504d5455e186836ca2ab0c941d85153863a40443c483bea2a30f4436a511fa23e1bda8a7c32506bd452e3d087170dee1e7c8a5514d8dfa1cdc0ff514b80f6001c223509d8b7a07fc84e906ca293099c8a3c7470f3e112a7f5cfeb049d40e63d09038a28b062c8215143a0da42e40cf50c5a18a1c628a0c025049d44fe7e98256a27b13ec1fc845aa2770144821513987e6112289bc3cf06b944d626380baa2671984166513183de44be08c8162a25b13ec07142cf8082028a165c2cf0da60b2a895c24f045a1962894cfd720d9449e32f86d4a24b15840ff5123a09a411a890c36907760ec288fd04d0295447608084c50175443e33082d0a2071c1c86dd05720d91d4614a87510e16028a86bc78f078113261ff83fd0d350b2602b82c9099202ea864c0772056411a863c0770dee4316826906ca17f1dbc3b141878206061c0279042a15f042c28c50718e863f5c0a8506382da411a1a8c6b906a50d261a4869306a1417e83184488e2301bc388425980ce0962825c097218d1bae03486ea9fc3073c82545578aae1562149c0950525168627485a09fa30b9486d47db80d241c23ecc4e120bd1f5e04890ae8fa71a747f047cb839e443a3e3c0712191052e0e7814a8f8b073c85f47c389b2435a3a5c2df0e951f0602d824e80f7018c03d407780c601da03ec06300f901e6031807880ff018c03f419d81260672132c06704c9029e04880a6852f025414b4295812a0a520cfc093033d068604981a0889701a4225444980d21122051c0910145126604b8498888f01a4223444f80d2113a226c069089909a6033826884db019c136426780ce099a135c06704d505460328150829b01940a6414f80ca053a0a4c0650291126e04b849a814b024405240a9812202a214cc0950531127604b849c8f7f1a747e8408580da02123dec18322051dce3e987728f771f4c3df47558fb61d5238ec7cb0e391e863eb90c48f231f5c3d0478f8f221e3a3bec7910ef91db63c8876c8f631ef43d847b98f8e1f023c2c7850f751ece3c287b28f5f1e143d747b78f721f1239dc7c30f6d1cde3e18736802b1f6400a46ed8fb21cea00ac6ed002940be0778063205d446e1b581d705c20e92811c0672045411e08b8065208d04560e68114a23303ec0269042a22f1abc36050178d62405a7e6c69d1f991b1e34e86c6895f027c25740bb813202ea2fbc69f0bed3e8e0378fa284e301bc138427580de09d2139c06f04e509de0378276854702741514fa9813a3ea22a0c6a10a81116e038845a82c701b40b1408780d6021a046c06b011917d634f85f48bfb1a7c2fe45f98d3e17e22fdc69f0bf5151635085448a7f1a8429f45438d42150a044c06b01111b1634e86c48d871a74361507582fe41d27e3c0511f8d09e60378278a22b198c36a506f80da078c0c18162a05f41bc03b417b83c601b40bd902e822b024c08a51138bce00d2888c4c50a351d663e38758a09f03c4827418185b603d41de82fa82fb01b40f1818102f941ce026806d20e507f607a81fca157075c03383272155422e2d887838a5a16221f6c7b90f050f9e1f686cd07cd1e9e3c287a69fcf01447f34085809e0212834c023211540ee04880eb055a010c051470d81ea025c83485c320761c32887c11302ce0522886c0ff060d442e1aa8306a21300c421f5107813607b483d5105820a0c1a881c06f03c60ce40b1510183c6)) (q (ReplayFast.packedGroup 6 0x42243b687d522b6203a403c099013622bc49c88ef1c76026404d8395038e04b42c68807111a3c747d849398b2616343c189389e4f19a436e4f1d8f9e40448444971863e1db43ea86be92831a7c482480f8d7e18cc315863f101e25c448c856b11662502495c0990136071a494c3950132026c49548b38a4a1c4e35a8712915f164c45988ae91fb24a447e4ecb850e3c9a4a9d1690cad2086410823f048a2112410c8210482224a495c217038924a61ad83951146085c372869d1d9638ec36a89290b22163432f892a925320ec4a785951252198c31b89529d97026401480190136050c0e348b39c7616344594e3b813e026c485c5270b1123f61ca809901360714107836291f30b44068830691eb137c8df48e38bb21a6a464c01900560952455cff70fc521fe28f84ce8f07027c04d878290af21fc01480d902c6051404c809b1216238c46488f510ae1b3445548f5805203640b1809901360ec4477c395041e071242bc857072a4232464c09901361b4c455c8c90389215e3b38ecb10ae0e5c4558f1d1a1a1b52455c099013608440e248579d961d9c04f88ab10ae23d42b1856711fa23ac10891a30baa143c47c859111dd215e353830f0132027404d839b11d23d1471d832b03ee1dc43b981c120221e2c09683bf063e0aa442b48ab8ece027c45785630ace22e445482112346175428788b30b2222aa78ecf1d0ac623d41cd88ae9e3b23f41cd88b89d97027404d8ecb1e920dac7b548e98d4e0c3c1cd900091c700a406c8163121621fc47186d30d9a0e5c1ca83b111d1242e04c809b030605fc0e048e9813e026400c809d1f922304485887507363d1471d82ab22563c72471c0990136228c464c17b038d228e04c809b038921fe01480d902c6026404d926b02fe05ec43f88e31f921b340e2487fa4d605ec04c809b038a49ac43f88a30d4e0c2c0968145072a0c7c46487630ede23a4195526b805203640b18767119e026404d81c10422164c46a48e9874223a2934c22f04e5499e8169265a0560522931c059017549865428a730822299292fc6c924bb08d411b869aa4b70e5c917525982120f7c17f525789c60fdc303844ea4ab181c2265253812e13843d0525185ca077c833524f81d603d4698524b80aa492a926c171029d167e2dd859ea49703fc15e80baa4931aa436e5247821249160f280e2a48704240f380e2a4830ae491fc229054544ee081913aa46b01b491a44b5896a12cc6f1523786ca1ac40f29236a47b3d5c223523b9bd605c46e85237843a1b8c91b52398d6248de1ae86c2a46b01c42ae5233821603f46f4522b89b211ac8ddd1bb08993a1e1118e869c430b5c16c8e20a44f016c0a152218c2609d28bac0e70072171c8ba8518a41303cc26b9030a3eb197c32a51e19f66379a8edc37d0765475e08981171ba540c60329030a3a3017c01a51cb8bc61adc34d51c985ae088c1538294a0ab139c3008448909313cc4245019839e41540a74e4583d60dfc1d84e1386fe0a8a701cff50f1525fe1d48311070525be05c81c892cb25945148637169d259632089558c6628924a2c3ef22da1752499c6e50da924762118544888311044b291d712fe236e37187be888311042c6895490df14fc34a85f48883475c4bf88db0d3a21bc36a86e312ca11042ca85931266251444ac527203121be437865d12dd21be330886f11b62474096865f1266165c4a285270a7e225420591c891b7024c04a8391112a236c18683730ef61d648ed491d923a25942c99220923b475c4bf869d0dc6487c36a89450b2e197c499481382021472220d1d712fe204c37184409093100422d444192ca11048fa48139026212443749058cca1b52409c81323ae25fc34e91e490932474220922b025a21244b7918f128a104c8e848499026475c4bf869d246d204e915812d01220254424889510261da43b187590fbe472c437823f0569204e844832311b608fc8f04441a45604b48eb897f0d3a1104919886f0cce204c37186d523960e3c3bc88db24122252409c441246621bc33391d712fe1a747d789650882489c4a2923310de48ac48e91d712fe024c04886e5120a141405c813d102607ec2b78e131c8a380c0f0810b0439489e913891ca4671104915891d24662514913c593244e2592919c40b025a10bc4b791d1912a47260488095048a0ad43ab8ff50f760c8434285ee888348ac8eb897f0122025449984410a7a16542c8896512aa1b8c44a923310de48d48e4875323a147268eb897f0dc61a743ef91c9246f197436a523590de225402e8097012225bc21d824500660fec12b8589036e3872919d1d712fe1a74918c39723cb198436a4441a3ca24ca21bc437003e1102915d215128a48ac2c98964a45f040405d522d80b213041fd8438a457247490a9227128948a60fb85d0a44f165c49992270cc618d44b75227a3ae25fc371869d0122025436a839723920e54437877b120a1d6415982ef1091473e2938542a39347248e75225873e0dc2911c091012a4762910c945243f149c2a0434d8d720d3290ec4290a89486e37385cca4330c2c1d0832aa42f1a542fb85f500be0ff421c52158a4a1502909c1ab2423129c2c4520f885e17ea906c4a72345482e3bc92099fea4222903c6b902b60d32902c29f1fc5480e2ed8652a393024c04a91c8a403085c1f451ff894e) (ReplayFast.packedGroup 6 0x1b541608f5b05b21f1486e83251ef20f1c1db42c180e200941ec82c11e4a00f4038806f1e7a0a1406980770dee1be482286ed060a088415282bb04923d3c31386f185be1bc2160c2c10f81258e242825691e3037c0698f76904f09f48c6481b85ea23c23f5c75b08ba037c06980711f1e348423d84811f0a3e342e881bd257d1d6e03886e70eb61fac40d85c523163d7240dc071254a3d642408f5a8fd71b9c235846f0fd617149528f5e8fd7258c7c8475b88e201c403787eb0eb63cfc2e28e748fd73dbc7b884810b8a3db23adc7eb0dc61b9c03884850eb6453c3e247eb80e201b47558ead09021714754475b9f1e172477d425780e201ac12b8fe48e1701c40358dab1b5e119c6d6425780e201ac12b8dab08da36ba12bc45d01be034c28d82611a9a48d4385825700e201ac6618cbd08c232ea12bc2570b8a1fac893806b1b0a01bc6ca875b1b4a09ec1ca882705ea0e5c40d47eb80e201ac23684791b711d6e1ec918a84af005c01282570f8246dc1cb8fbc8e17098491a84c308ba4b647de83911b2635341309235096212ec26284c308ba4b643858fbd1b2e04f472783668e17171c2e2908d0eb61c2c0128fdf0f811d6e038806b1f7a0f646d1846d1b491c2e1dd82eb0e160e4c16a470ba5c201ac927807100da018401282a30fd61d6c697870b1b0235446c28d671b06073c69884df20691c2e037806d00d6010c05387090e161cdc3b082fb04f636546b48d531a6305bc0e782029a5f01bc03582d905ae361a3adc06b249e01c4037806d00c234fc6988d331a8234d46978e21039e09ec26f875aa5c301ac01282a505464b7c69982a71a6d4b7e15482ad1af5365e0138017004a10f41cb82a322b534e669c8d7d0556365a96cc027002e1a8434f843ca57f1b547bbc4c30a3539de069830292bf06ac18883848c73009c00b843d0cc610e230fd14d21810986035826108ba01c494c8fe484c311c46c992b912ce117406f80d300e201ac13086391276159c6e38f8308ee187a31cd18f04c3364c95c896704c2257c31c84ff2572259c038806b1276159c73b495f81be034c22e851f1eed18e6217863912bd3dde038806b1ce6371273cc3271eed098622e80df01a6009c00b8519087239d495e86b90d6a098273bce731b8d39d6038806f1e7a4afc79d4e73890612147c54d4da5b201c40358d4d1ce639d42408e769ce701ac03892d91a9a39e422e92cf1cee11ec73985c7004e005c90a85a308724b7c26281c0a5b311c496c52df81be03740698023035e0e4488881c8a5bb236c95c52db8dc61b0296cc46d00d6353a968c79b20ca3f5c833800920d9364e2d992d10a0a117406f80d300e201ac6c9851f1b89364e968845d01be034c28f8d92a5ab17642fb4dcf8d2a1a3c2ad4d938a0a4ae406f806f00d6364c6e6856d25aa25f430386751b9d4b5e17290dca5ab15b42b0894725a71ad495e52d18a0a117406f80d300e211c4242861f8a3e3e2a30dc61f0d1e186a967c45d25314b3682681489cb301c40368e8302d23962965c4a70ca54b2619382e520314b1e33380b909a54b161c883b4a067075481952c381ba008c93e81aea5831d943e748b58a0a22d28dec013000a46f2954c391255124164828254a2a70c2c8a951b187e646c295fc07100de01ac23384811b21250e2c989429ec7037c06e807100da3d8a727c6b12579351e037806d00d6351c6a981771c9d351e037806b02e205ac6a352bd80e201b495dc5250ab53d8e2ad852d0b61258e8c58f6284c322d44b1826110794ae691a80df01ba01c403685b10d6214b42ad52b79b5e05bc6ac5071a0e209b295ac023002e050a959c0dd01a60e5410e52b18cd61b6a957c3a1200e4ab61df92ab8f1e1f9212bc017004a198c333825692df0e5c4b752a98356070a953c2831af94a960698306a5470e341f54869847e090c43452a1850209f4789529f84b2004c227529d80e201bc94dc5d90c394a6606f80d30a3d4a5e00e8270a52b1bf43cd846b088e001c03c5293a056053a375c6eb04cd40060ea81d720014a4634a869904714a3e093811d03854a361c78384a5170b9c13352898a7e050a943c04d01f6021a942c5e10c2d4a0e260928187f612ba2bec57d035d49fe80a8270a4fb0e4436a527b8af60682203c52f080e1a6a93cc0d301a20fec02e8034a4ef15fc7df527585be09b2939c05d092e10ea938c1db02a1127e24f91aea287075408b8167228549be07d8088a4db10d402d85faa4d7173491a850ca37f0e5c0e281c9023606ba4bfc38d12fd459e036806b2257086c0c7510980de09cc01580e2a11b0e3436a50298a4a3fde35c869a9fbf1b9c7ef4fb1809e022a7a4c6b30d813d1635c85589e3b0794873496b838a070c02a80ba929f129c268494b8bb217d249ec6b90aa924e636584a1099d23f61cb866701720b42477c41b085a00d246ac01b2211234e1d083c0919f027c04e916691731b943df48af8bb2201e22a861c8edb1db4403488f88521252403c80712522352446d02900f5201e2c9858d119e38ec469476d92521db4403888d12d638ec2c6895a911b1db4403896b0b26252a407c2ad1c4d201e47e88070f06203c49e858f129d203e47e8939100f1b9480b476d90ae201c3b647d58a1e17523b6c92911721a9c4948395013e026404e809b038a071c107812d111e))) (q (q (ReplayFast.packedGroup 6 0x34f2024c0c3088a204496991251009010612b8113002a04b422e806d00d603b40df8d77031e073c02084d9088a137c6e6881120da372c96987211a7e20143828dbf081e012440182c9097e350a020c0ed00d6095c096806d037e063c3f38d7700de3654020801500c20c941938db307b601ac12b812d00da063c6e68505101234bc2ea43db839e01bc0358d950226464c6d282d9058703d481840618fce073c035806f1b2a044c22e80d300c21f2c39082c320a603dc07480f51b9a350c6d2840d1b7e0fcc02485391b3a0b1e15e8302858701bc0358d9505b20b946d28d871b6506fe00a871b0dd903b6035801504ae117406e80d302ca059c6bb80ed1b7e117c6e681bf0e3208720dfc217253103b6035825702ce35dc0b28cc300de3654020812d08ba037406982c71b9a03b410e92b307c60f3c6d983270daa1174037806d0c72150445a86910d320d4a076c45d04ae04b4020806b02ce35dc66180ed07c60f6c16186d481db117400a806b04ae04b40b38d77058e373407681bf0587485431c41bf80d6330c16186d481db1364037806b1b2a044c06e8061004a06fc0da83970722350c6b282a3012203b40ea8d9d05be1c3c87991551b65010612b806b00821c2c0b4816b1b5d1c2e00a806d00d635642378ea080831c2c0358379002a01046a68dae8083117406f80d30a3e1ccc258825700d60de422e840d1a7601040368d5902261c646b781cf22060b22399c257025a1174013801710c1103606f80d322210de62388014822b23c496c80df01a6462c28f8fdf060502960ee906c802b045403880a5002a11743ad82c78e324a62052c015022a01c416380a5090a3d6a052c45d06f24b6400a8257022a1ccc038845d01be034c00b80a51ce6103428c925b0b951cce399812d08ba01c47398ce11a7e12140b480f101be034c038806f00c23cf47c482d9209e1bdc37c870522ea206c7c74d3f804e005c25d8fb3243e10e2670c4851c85218690a843890370774929473380e201b42428eaa86f3005408a80710e360de238ec2f507891c6e96787198b8e48d2206c45d00e239cc478862686f30de4240847b1f010de67c184771f150b1e1ef92a4814b39cc2628626802b045412b807106f23bc438c8ee9002a39dc163807119d2364a00ac07100da3a0c089806f1dc204b472c803b08ba018401380171c1e0244073871d0e0e028c05282a50962206c76e90c104421be400a871b081a04cc77c853708711c760388e0f01ce01bc770812d1cb200ec37d828500ed1c6612b811506f201c4096806f1dc20a0472c806b00da063c3f6437986f21c7408a825702e601c4037806d0e663cec7548f5902261c62399c48302291c7608a848306f2045412b807100de01b47b68f3b1d52044c95283bb079a39e484f4719a23e413a1bcc0dd00e201b438c81cf039a074474e8e7d1d461c741e3837907691c7638c81cf00da01c40e98ead19c2095c096845d259e3ef477d81c88e33117406f80d30a3e045412b87190e6a1c7437d817300e201bc03687331d26044c86d473382e604b422e80df01a6413c28d80d300e225bc26283031ea91c7612b812d0392045412b817301de00ec39a86fb0e661c1422e80df01a61c7487880a49037005c8a0471d8da21b4c038806f1c7a388c8278e211c651c662d9811504ae05cc07781fe822b01c403582571b5604546e34539812a089400a42c981d20292161c5c92469045622e82c30a6e009c00b807100d614e46dc8439096218e42b3856100da35740b58113025a0b2469f8041022a1c646b081c703aa0e5c83687210e0a02940758f5c822b01ac0388d3f025a35d40e480e902291c660358071197a06d436a8d4100e201ac6e485c92572259a164c45d004e005c21c863900de01c40358d9100da357465e922d098a370c6e2809709ae364c6d182d901f240c40e781d51aea06cc6b042c380d601c40368d5d02d604b47a787191a7e0b0c6b081b305910b0e0968f4f08ba01ac038806d1aba05ac08981d520da1c8438d87191a7e04b40998049008e36e46c082c30593063c90a88048587034c164806b00e232f40138017037e1b541f182c31b46485440d84390172218238cc06b00e201b46ae81130e3235840ea90c51e7d1c66020806b00e201b46ae811300de364406e8023035e04cc38c871d209a1c1c8d2906d1b6202fc0e7837f014635d46cc82a505523d7692c8da29e9f01c4036921f0aba168c95c893b927615b44a34f3f808204ca08ac06b00e201b46ae81cf022601bc6c880dd00c207fc39a873320ae1cac3e591a5064a36c41e383b106d20de408a8d609e4b1a542a14efb81be034c263851a9ceb01c403786b50c39393e192814e9c430f848c54da9864e1f12160c16d0581365e35a855e814f0ab40534d93a54a0f861f091848f0b1e142ce4d87879a4a926c1c66b074249226a9c6990d26157a6a6c46f08c236a212bc2571a83166491a4d2f81ba1b9c1db4cbb81e20a0416c89638f4240c437b800300ed1fae37386d507b61742385c0710e161d6e3ad846f08d63dd23adcf6f09023db2376c07100d611c47f2462788fa12147c14261844a096212bc25708e20982160d14d00ed098612b80711ce6353413082570fd61d6c22e80dd00e201bc03685c712c63dbc7558f3d1df6347c077816d039e11f41428f8311e2) (ReplayFast.packedGroup 6 0x30b631f8c2c989b313c2ca858d1899238e34f88e2983330642ca8c268ad315a497b53038ac6159c2b589dca60329bc11f8adca5ff163c2c98b8aa5e71aac36e4c8b99164bca2b4c5650ad230f297ecc7d0ada30b297dc30b0d4e0ca25a0c58f16813eee0bd8fba9917164c2c78c8aa5e74bcc63d52f985de0efa602c5930b1e301297bc9f913c615844f7487f8132027c06880db10fd200600a88008043026c01092eca5eb4ba41c152f38b1a31ca973c39125ce0e140f281c2a5e318fc3208a1aa5df18fc59252ed870a0e1c04e92e8a5d7026c04e83869147034406c821d11454ba618b83190069482604b9208a5cf070c0e380fd04394b962ca858d16f5409e17a83be826704cc81381fea5c71a7c18b85df0d354b863729116a5b3084c1f552cf8d723592961d2ad0db94b0611f831c9ef3198c7bc52bf8d3e198c93e4c6d9f220e849564c4f98da1644627476586161b743b287e09ebb3d743ab52b3847e4532958c42f0a7d3dbe2928f6ea54b0bd41229152a51710bc9459299885e4a5633185f4a5171a5429f527b827a151293ac089032949be12282431419496e92d85910b1a318292dcc8b0b2a316a92ac6b70bca1a6a928cc910b1a326a927c24504862842924c0b50862134a91bc697070548ae1888e229f3b0fec02e843a9dbb04b47fe45c1847e2a5a2dac3a11dba17042da83c12556401a76ec3a11f3a3b743e685b91f3e401a901c69d06221acc34d51f99fea45325c0cb810b1a2e0a8e0cae70b1a2ba28dec245234f0e848a9518585d64612731c24322a528161228243140931662c785970b263162646c58f0b263232730ce5d1cc6181c73051a5847e2a12509c243142546862fe85f7086647e28cac3110d6e0d3a8c6c52d127916062c0869a91c71ae44715103a2063e728c2c1f7078945d63348f90a2c7086c2e8514f848a4536185831c9b230e446c842ff821a0bfa8a0c4f701c544d61c6831107520e127bbc3a11eed44961cc83bea23f08ec18e50d7a1ae1f92888c311075e0e0a881c30b258143ce2ec90f18d6a1a6a5aed089063e0c2c5ae50eb813e14ac29f854107f604e401a50db81c20eda862c4bb0b9d430621891f0a1730e4c49950ab8362174248fc015123d3b761d08edca13b041c0445095825a4222827c199238d40d6018801f028540a601781aea03316345fd45118a22038a7ffc69d0dc61b527f2c52f00693e4635583a10db93e3e10280e29f1b04b40cc81c69f133ffc8ab4f8587f617d211bc237045217da7bcc42512953dde3798ffc9ee31aa49584f6f8d6215527aecff506453d6e01a83191eb314c434d4f5580be09527a7cffd1e7f380c1e24f3d803e095279dc1e107d53bee17e82d492671a744994ef9a38e3ffc8404ef1873e2f62774c5111dc3109c2694edda12a3e72758c4331d5f09342fd4ead8cd64922755c0652031220e00a88829d531ac434d4ea78d621ba2488c01512213a8e1d1907d1d3b428436e42c181de0b0274ac4df23813a4e0749162832f07c40cb4e8383a6427273ec28523291036077840c9cf303cc94a4e7380ce494272cc0ef21d5167e26d859e9c8703cc91547d983ba1f6271ec2e52155068633081a0814f04248d040438086029a29cc0670a71189e23886269c67076493d4e238d4240a2710c2110ba1383e273925485270b8414945a183be16823edc2e30fb51f5e01c87d686f307b41bc4dcb820a0c0a6e4c3a1200d370e0f983b69b83040489a4dbb8cba480a2bec1ed0af91b1e026926e86b70d6c3634db18b1a16544934da38c0e1baa6cac1ab0b0d36460d58d8f8b0a1a641c44d87812602548e34d81848a0ad26bac6610cba21aa490c6350c6624826b9c1ab0c713596188834a9ac300bc00d82548f331e64000800d24793576257915a9a9b46f41344d418d2e187269fc5db0cba17da69ec16d25ad34be07886ea99c31a641a74c47879e48da620c3f3089524ee15381808dd746f437548f189fa22d60f985b090c3089493a481b821a04242e7471b8c6a1c6a404c6350c5a18fc65148038d6e176430b47e78fce1fb6315864114d91f9e537862f188d1f2e7f284711ce51d6e35c854f069d1cce38d8c430c8229aa38dc6430c7e2a8238cc4150826298a387c6230c6a18cc623470b988618ac620457d825215f2376c725029d18e629385848b8f1a6c26485c58bca00d2282c3b9076e0e341c44445825216040d74417866a41fa206c1d502da1c7c83143db809611d42f6841686f313d42bf85b08593197c2f384a50ca50b0e08c8331234d095e35a8616837f089c13a41a1853e0b3208ad0b9034101161f984d9008a1c1c83284468083181c945401580da117400a8041037e11bc2358eaf253201b40378041002a095c0df846f1d2a1174035846b1d5e119475381151d320a040968d411d62171c0c78e8502e61fb20dfc06d00d611b46af40ed825a4852030c1cf058501261928e4480830de400a86ed04ae010400a812d00921c6490a92b9127615842b38966809305ac2308113025a1174038806d00d6063c2ae81bf0b8a168c0768d73039e41b4390872920ae1c143cf873500920182076d2d9081a23c496180ec837f202495c856d102903b609681c080c3118422e80df00de01ac6c780611022181c33a8dc080c3037c069806b0bfe113c28d800707ee12c41648dbb097e)) (q (ReplayFast.packedGroup 6 0x203c7854c63a0520a8a62bcc5718c5357e04f8d5e9e3716c41bc8e3783e60e1270fce1f1e8638dc1558f1a9c3f387c15382ad1c5d387e70f82a91e212b4e1cf836e948b29142cb8a46959f2b3c2c98ad297e316545f853b386960d441b353b18b3246b29d7cfa11fed4e160d493849fef14b47fb538ba116161a98fc5db0bee4e2c8e1c05f0be908ae34b822b263d3a160f4812102c5396e0f581ae9caf00bc8e14d5f87f600d26a7cd5f1cb6353c0b68e569aef00243d04d5f9aee357c0b98e849aef059c0b48d76a75b10142574d8f8bb6363a379c6f306394eae7b19234a75313e422d52198d5648629d3cbdf07362e829c6c39f07814a8697c8e032101430e1b58988a17f453485f92189b3f06942c24a618d6e3e8434d456fa71a15ba528c39f16ad28fe51f8a5107362982520c23f1df128be52090c3145d31f66cf8d7f25423c0a63acc7518f94e961a781250d354e8e0f9855ca74303541da539f8662156a6d5c469090636aa9cdc6b91eb14e2e2ed8659216617da7d0c3131f414bde037938aa23b016488e4d9fa736367a6c7cd8f0ca93e8618a803494830e841d18a40984f005441549d99f4227642b88c269f4315ac2b189dc99771a947d04c7b80ce32ea2b7cbab07462d9a2b4c56925ee15bc63d539d8352162236fc39f0dbe42841b84c578b26165462b539b850e09ec6c55399a37215729cac6b90a620c5434d52fd8a5600d409c8540840b07240e38205035d15862b0939525f94e5e0ac81f4a0271ae48094e9d8172133a650c39f1d3a0dc22b0cc4b190a158465053958ace158c61f4f2b873e0db24e7c39b139d367e79592a11b3d4e4e18d84c88f3301a43cc539180ba050a9c7cba507462d8a9c6c3a1073e2d7a9c3c1a50b114e0e1cf836d21421b829bdc7730fc5047608e811f0d353e3e06b80e1043908361068f8ea51f4ddc79582851b3d4a0e1ac834a9f1342041cf8f888fbb1f747c84d8f8cc2176c2fb824b0bea017c32c83fb1b1e13dc04f83970d3e4a0c9bd86d50dd219d42ed869f0d5e4a7434d8035023a4a3c09381c70b0a079c868538185ee4aba941c3fb09ee027c1cb84af250623f418380d3021200d44b7811b03893e161cf8eac9b1f176c330865909ee027c0139381049609349c18f850bea0fec2578d8f0d6e4a749c3538b80da03741da8348a70f0e5c8ef8035270e06a49c4c0af038946fe8ef80e3015e46fa9c3c0e3034a169c01a93858a6a16129c1c0b911fa129c18380d5042a46fa9c0c39726ff0b4c16680af060d3e160138661072e176c32c84f7013e092c12685f507f612bc9bd8f84a6fb0e6c8a9537b89ee027c348853526fa00d27c2cd8f0d6a3e129bbc283051a362a7c2c69f0d364a7418d91df251d363e27b8674804f0e5c14f80271f0a06ac6c7838703e645c27c2cf85004e176c330829f0cb2027c1cb80b91d6223f425282d304960c1c0698109006a069c0e24f858bb6198414f86550cb213dc7c284ae87ab16ac2e740278bb6198414f86550cb213dc04f869f26ee0f54349937926f64dfc34f9379053e176c33086590caa13dc9bb83d50d261a641cb809f1f7e12bc013916f070e0de42aa537f853e176c33086590caa13dc9bb83d50d26027c75884a525d24df694e8674a6f74ddc1cb81ab1b1e0e1c7b1916aa6f319847ef43d5813e0e5c7f18383034606ac0718027095e4afc1ea88fca6ef0e5c05782fd05a112f625e86d4a6eb1ad430c53738986463a8c0c55b23021552994c699218206ac9945371835616229b7c9f70b2227a29b6c0d5076d4dae583824516a54ca634c8e3b265216229b4c367069d4d9e10885d4a6cb16646e4536388aa12529b0c6b70c314d4e1d083be9f3309047cc4415882a4d4a9afc5a323d14d763738ff89e931b8c7a44c478422311a9add22f0ba94d6695586dca6af1abc96d4c7398e6163c9aac59118a931ce639859718b54d4e2098c228a17144c28580e2a6a31654633534f883a14fa204c41d08114d3635a869b0b8b178c2e2532d83560e12540c59315011eee3dd8ff506460c740968685265a150a9a5c637152544fe02f913ea6931d543c453478a5e178c87853458a5e472a9a1cc9b2683164c63f533f8d2e095a99ec6250c762a6299dc28f05614ce62c78c86a66f2bcc2c78ae8991b18dc5464c7d991a31f299aca770b222a32999c0b50391284e1228a12a66318dc50f4b3f8b262cfa8fcc24523f14cbe0cc81c29427284c55a532d881617ba8e0c59323814cae6e487dd8fba45327aec2451eba0ad2994c4a325d131be2c9858d18dd261e1208986a64f401493dce03063d1446211927a8a131424288532580e244b2485c1ab12154b9e0d592e6a11f423c2ac532383860714990c05502854c7e2fa805f049d3e867d086be8adf15bc615531d83f6269298dc10b043a4c66070851ca62f0bd41788a56968314bc34d4b379682164c2c68b3694170bdc505531580b2071a989c8ef0be931d62c6859318e94c461db8384a61f10b42fc4c6398fa165c6314b3985de4aba597c5930b2a2cba598cb390b2e2cc2986d30d0b26165462a530d98f6165c63048078d6a201a985c455092d4c262ec85f8a60f0d54903530588aa095a967c30b06550f160fd83c496832d0459c40fd8386071c07e80ba86a3056c1a84c5987524b3a627c01d006610e2626cc591899) (ReplayFast.packedGroup 6 0xe7c9ac938ca8d70e7c496938ca8d31b242ea54678d1a1b447a1876ca8cb0f3c6e1546381e603c46834269844209f413450f5a1ea1132937ca23168e090455845c1a4de170457d54618912156aa2fc1ab2269517687a93f8a8b7085c2e85453853e25fa935c6c924d6038aa28c22105b2099a9b3c4c1087d4cf62d585d0a1ef1a1c34581e721ed49ae2d4926a8acf26e412289fa892f1a7ca28945328b6159c2b1856b092e20f63198996892f1b24a2e9367025a1b44495869f107a29a454b84972679517609686870d1651742ad806d28be04b4368892b0d3e1a7424b8aa4a8bf1a7c3198a6aa8bb1a7c36886c928ba08442e881c90a9e063c24586c6a8bb29a454b84552679516ea29869f0d3a2a9434e9451145204c44cd884b109e1a7c24b871b14dd125e09686890d0e1b4434584550ab6155430b8159092d514e31b9452a8b303fc0e454538d3e1a7438d9451025a1a7c34486870da21a743458641169e25cc6218977026227eca2b855b0aaa07c4a2a8617092f13f4a298497041a072224bc10101f6125aa2bc45528ab1a7c34e8aa4a8a701b409686d11256038aa28c69f0d3a1a84a2886370c8231faa28c69f0d3a1a8454286331511513e330944d8bc21952a25c6a11f5d3f8e14d8fe2a893115430b54478cca406aa22c6650bed510e0769088a7b34f6401a524389fa490a6cac4a71b2938de0f68e36a88314b49d64f6f8b323dbaa1fc0330056009400e839125e90bee747828705f550f6292943b8d7204ce0ad855a8227044c0e78132a7a301349e8543980ae48ba8fec52523f950de90a943580ba14faa19c3a3061e0db22c0c58107113d9e33185fc9e5f3d9c3028f2ea8630b941354da389ce368aa17c0e700f550b67cd839b2105234e95588d2a84b007c0444e999bc637646f284e704420fcc230905e954b2afc74c8aa10c462a9295bcaa1145209145084b11847e09045a74abf8c8218cc3158a9e95572aac588823f157d2aae121824115553a6631b862f19453a3e01e94249b4b0a3403f475f807a01e2100c2010e6e1d7a6c2d2b702f205b47504d579aae05e40b68e989aaf36146ab4d519aa205e47474d8582de36926a8cd8502de3542a15c2810e8536666ce846d1b3150a613b827306764052a13c39503891d7692e82a285f71d7417d5425850e01daa11c3f709be11229e6c0d501c2146a1b7c30f06dd3946873897f06c5352672893cd1a9137e604a80931bf14e4e0198031272543be0e790eea843073ca0f90efa1de0522a0fc1671bbd50760288255049e506e33285f4a83308bc1385417809e050aa0ac1030439504e086848b011150468e2844904b300340098258a55b3ab417b92aca1b3436433a53f38cba4fcaa07c38d0b0a162427a83fb22de4bb2a06c15b0329502e137824ea813178c22b861ca80f13d425747b58d321a4c2ac419f8b3a067c39587b4a80b197c49954038a5614faa00c4ad0b054ffe298855a9027017c6af44bf897e204a85fc6ab217d34be16c8d2e91571aac4559006a7fb0e441c2868d27f7197c93e505983c2026c0859058a07b079481e50cf80c6433a391c10700d607cc39153f989be0fdc223518388f612dc8c153f78b7a074c72c43cb87ae0f2c36a53f583ba0542728c17302da39429f9c5db0ca924b649687889d1f05b47474f339e660c9c7b553f181e201ea1cec39d077d4fbe37e8078a7db17848e943a585ca0e929f5c6b1120d250e0d5893187220e12496c777210d2036312880c921f1ddc1b640df9286037c3588967123e45942ca893481bf250c35a8967002a037c48d91650b2a24c206fc691128614fc00a80df12ce24b42ca890e925b00542178625122d037e4b380df01ba459491a85b123e610a42ca86251259250e35a896727d6250c2c9863110694fae35889670b26251a9f4c06f00da1a5c347834e92cf259c41e53e7861e0e6c1944967a57219044b351cd871e4732907d1d3053e48da8e9c66123a546ae30982729d6302e48d54e218cce3ac20d0c663241d03ae1c781a0808703ac021494f8cbe253a167c6e31c4103a607482cea78319949e043a785d20e9a964c0672591414e0329052a0030734800461f81de187a968c06525a1417e303905f008148f623b803f00f11d0e3a186fd00ee00141334e7982da39e42358fd702960044001923ca067024c8194f3f9e7e42229f2c2fd01c549ee93d938c9cdf39bc6d781691d413bee0578efaa7c7014c04553e1873e4b0a9efc099013e13429eec09b013e16229edc8492322132a9eccfa127354f5e19b869aa7ab0c341cf86f2a7a71a44349812aa11f1a4c84740218722026c04e80d922e200829ddd2e9006a04d40d3853127754f4607d80baa79f177421085f4a79b05cc0b38d56a7971ae42ad53c98c221a6a9e3c395042e07224ddc39f13754f160f983b4a35f160c2c491af03da038a60ccc190b26165c60e53c38d6e18729e0c5df049617da9dfc1c9038a046c91353a7a74e305a9dec035034e4bb29ddc15502554ee6188901296831ae45a04a1d8b2a2872489c1e52621244648880150ac6244a914c59924520f020dac5a3276e06d42e853b78b46479a569c30d15a54ed609e921ea54308fc95050298a4a43027acc6b51eb13d0e04d809d07113d061cf92a09e331b340e44f0b873e4be270ece1d1e320aa4787480f9e82)))) (q (q (q (ReplayFast.packedGroup 6 0x419c8288741001e09b2838c009001641c2a5ed121040552ee0e781d120bf37441a18de09c87035c06a80d11c8634b408394a9293a37a2721c6131bca039401e8471051601ec37b87491c8647246ee4e43821a37a472184d909ba37943098dee9c8704346f4803d0bfe417c7218de4a0bf04246ea80e500c602543098def05c63f843d08dd103a6417aa5bc10d1bd2136426d905f1bc91d7e0828d2d021237540868de901ca52dc6ec875f297209ca698d02b21791d7e07281051a5a04346f481091baa52dc6ec8d311bca1d7c1394d31821237540828d2d021a37a40728e788ebf03940828d2d021a37a40848dd5006605b40e7806301ae116c22e8deb0ebe170c37b86fd0df6413439b94a7029e34c46f0832507764db2a5cccc509b2136c6f289cf1bd952de04a816d039e0b7c13e88271fc24b5c19284db1bbe37846f694b5879a370a890c16502da058c6e850a785ae0a9c17d9121214d52ce662802f024e52cc34d939b0d6a09d2a59c02f0c16439413a54b18f2a43947d182791bca17fc8bdc47108991c361bf857d00e207cc27c90e701ca33143868ddd020a49046968dd702da52c46ec8827064a45ec6ef54b1a83249a435b833d0c1a1a6aa57cddf2092375a7fdc1071bd20414a4e470d86fe15f40f98cc50e1a379c2bf854d035e19447fd470d9bd601940b7870c8e4b0044009906d0e4a099aa56c79b0f3a3f5c812906d2957003c13354a980d6041407154a7812a0b8483341838306377a874c2d905be37748748ddaa3a313248e854a59bbe0ce46e854a38c0a1122a4fc67b1bb9504e08192331a5a5244143803d29350f561178227059652641ea839303911ce61e68dde87ab08bc113910505950d6e00e822f044e0b2c08290431bb6504c6f58de91bbe06340c28dd51ba2170c03281cf220a375407b816507760d6c1018731079a375407b80951bc20b8455286130f42092626e8dee809700ac1138dd7293e08bc00e8089046612242fc947521c2378c025848b1bb6087ca5182a504921ce43a483d503ca07846f082931ba50f566f48deb1baa170c1ea8a96a947089c117801d1bae527c0448233091217e4a3a8dcb2943376c6eb8ddd05960a9ca50549f845e08ec0818107020a3774165949ea9430a24507549f845e376c1538deb1bd237542e18cc5139e173c1448a0c87bf0f7c6ef549d8cfa3772a4dc0f300f552666ef81031f81525e33b8deea927040c22184ff2926123c0469495831a377aa49c0531f96377aa48c4671bd5519619c8ddea60701f4142828b1bb24b0680f8dd6a3b75064872c3331bbd098604a8260a1bb376c7228dd281f303e4173828108d6368a837c27b054e1d2a446c603111a439282fc54f1bd92236000800b111940566e8923b21b93d5e0398dde9de70a1c6eb4ef188da37aa623cddf0fb7061429ccd2d082f11bc6f5407380e6375483781211ba607640eb8ded014f51946f04073839607340e981d11ba637b46f085490aa23314039927f1bb101ce2a784171bb6379474281851a5a37ac23781650a92154404d806d198a01cc6f7916b07720df48d4869a80e701cc70780071ead01ce2738607044a0254173806d00ce331482f8449050209f43cb879d20ca1e7c6ee8dd7204a1c043ed832500e6419c0538165030646c403c8dd51bc600dc0e681d303a2374c6f68de1013604842a88549079a3f4c8ed84c9006901ce07780731baa14e4088906e814f3a146e981cd03ae37546f08109188e029a73fc27f1bae45dc6ef4dcd830a377a6dfc60707e6139c2274201a416421a0c0c181077a0744100437786ee0e5c15149ed872e02bc0e449d9a5f2380c960456d8ada36fc2358f868adb117c2328dcc8ad315a44ec93030ae615b44f649d59de2304a4e7c5470a9a40524e2c9bb139e27524ddc9bb138935be7798d6f02e239fa9d3c56f274d41ae5b283a3174d3d16077906a9cf739ec15582a71bed39ee6f882a91d1512e62a9869a896f05847a244b3896639ec25b8de8896712e42598de6a9130dac14c4085810a3456a448d14a1ff1a7c87f548f839e053a665c69d06ce332a9b3c0590d3e1a841fd9366a91b1b6461250e585ce0a14872548b8d3a0d9c66b5489892e335a66dc49719b5512634486872891521e2748fe09e071a741b38cb6888f40c49688011088d26f64de828504fe35fa4decf030516362a4ddc9bb1379521634b864d0a094a9e1cf83a116b53c062d888a301c536266c48f01254d29461d08a50a9072e245e4839b1805286650c8a0514b53626144828b04fe3622a40c053011151fe29290f0a8fb121c2fa547b8f1e428a9efc09f013a026c1c586990b11234e17a942c907751b442248338132026ca1341899066062431986410c7e2114416866327bd20ce3c181891066190441d4833831216443208832909f234c6e441898312213a9c5c429231d228e06d80d9013e026c9c54189a8f61efc37286b103121b3445141898d821b14366892b0132026c0c481c4a8f7236c4275479871a3d0a7d7c6671f5d49ee186927a9e030a14146828b1e01213e427946d0c6e25da9efc42527bd51de1888f429a831a4c6a054759bae17b46f152a7a54e35e2a39c8b9076d51c61c68386a8df178434d51a18cc64682792c42f1e4a068215ec38f057a0e240f580e2a8db027404f915a9d5f199421a8eaea6b3) (ReplayFast.packedGroup 6 0x3546ea81e103ca374c1c58de11bbe0dac7e08ddb1bae377416582a714051c4639087290e7a1e7c388821f044e08bc6eb8ddb05260a9415392591bb91c4613991ab0bfe3794272917a846737540f28de103ce37b40f08dd303ea372c1388157064a37bc82384e905d21c9c38883ed01e208ca6e5cdd503ca37840f08dd303ea038406e80d9046208bc6ed838b06d608344c4472ba3ae41b20cec16507b207d4070819d0096055c6f784479fb24a5a0cec17d032205946e883d9064a3754a4787210e5615741ec833b066607d40f691d7033a08bc9348157250906760f68dd31bc206746ed43d982fa0f640f681c087b307d413880d5003a410c070804b02b215720fac0d507b2374422381f51b9609c400e8dcd2085372e1ec94a4888f0f646e880d502ca0d6c6969043003a519413843d987b2418c696835b03e90f6606a8271003a0f640b2904306b634b21ecc271003a09dc06a81f501120f64309848b293237ba1ecc271003a03540fa808908ba05f46ea94191bb602541138dd704ee17fc0e58de50512377c6ee83d91bd203dc26c844d088e1e6c1708fd71bc241b40f591d687b309c4a0c82272316372c1ec866105a5418e86c9062a20305bc6f550d984de05147ec8ddd0512375c02882550bb250747db9148a0c7035480e827304ee375c00e90430512377c8808ddc88db0c0c6ee41f59a5a0354145828d1bae377c6ee901f06720ccc6e881f51f8237520abc2732356379413883250bfe072c6f5846d20c6055c6e8814f0e523f5c3cf86fd0896310422680071bc6136403e8de91f6e34b2831d1ab1bca09cc6f5846d04e20c942ff80d5218e418c6f681f103ce37446ea81f5291e410c39480530f3e31046f15063a356379413884e520c605846e850c783de4e8a861cd2d0396089c6eb803d23c2430c6f081e503de07ac6ea8dd123ae03bc86350c39a5a089c8f0822f1bb608c41cc90d91baa07846e9838b218543661178ddb05c20e64696822723c202546eb803d00c6072c077807720421bf437f87370ec224ec6ee90d91bda07c40fa8dd0a1b3072c2de84e51bca080c30983bb21b147861458dd6a0c7072c1398271235617fc1928de5029e11b4394879f089941766f5835b1a5a05f46ea816f1ba207a40e043a78e761e6a1adcdeb247605e40f18dd484670e9c6ee402b8cd20c9406a8271283209dc1138ddb1bae0254171823306b600ac6964233864a09c411982770cd203840fa804b04ad3aae0e582e909ce4b4475580951e3b00346ed844f0bfe49a20facd2d01de37840e580dd01b233140fa8def1e3a0a2c6eb8ddf044e407c80e94c906760cbc19285ff0c16379434d8471298e37b40f68dd323ae418c93387291fae378c3cf86fd23a201e429a80070f8611246f484df23c13c760fa8def1a5a03bc6f081cb00c63c74192901f1bae00f413b8271283201dc309821f1bb61bdc37d8de505c2529c3a484e51bda07b4a448dd29e3b34b407781cb1e3a375c01e8d3100ed3c760fa8def1a5a03bc6f094c91bca11c4a63807f1bda1bdc0f6904d1aef418c6e942fb9a5a0a346f083bd05b603bc80f8dd7007a0bec1538ddb1f4609e46f285ff0c9e23d46f341f5a52e34b407781f51ba607b46f684e91e3a37840e580dd01b2018c662905d0516375c6ef8227203e531c80e832506760cbc6f2860d0d3604a48e88de3205a499c6bb86f6a0bb37b4274905d064a407c6eb8fe12997506404a8ddaa0bb37846f680ef039641741f683a6a993184c80e54c781de072c06a847109ca1e6416d82e11bba376ca49c2b9060507d678e81cb1a5a024c0fa8de50c02139c23886ef0e220a2c1138dd683eb07dc0a2819903ea33144e781171e3a34b438884dd09c637a46f394c70802072c06e81891a5a331480f832524ce378c02f8fb91abe3e84306939a8e23045c04981cb0e213c7607080d501ba34b406082e305d20b746ed8de11bba08bc78e81ef03d637546e88dd302da524ca63cdd7007a0a2c86494c5864a09c2a49d01f075e4902a43c071230f0624071435b83ca07cc6ea94871bd900ae11782270bca00ac00e817d20860224a498de508a612248c485f928ea06441ad91872941524e2f2844304ad1d7e1718def05ae3774721875ea3b706249cc8de12926476c6ed5495845e5064a328fd8a7330b6c1749398a9270b5c17193999bba37bc08684f121c1353623882850c0a3532885d4191bb53f660be810504e63f648218191020a442c8214fd99ba204140298ddf1fb2442c082808d1bd2123c30994969fb3014c6f185ff02fa375408283251bd611e40b79101011a122c6f2948f1fb23102880c10522153f2ea4d828b1bae377c19c901e8f6b0424880417d82fa379489d818900d6524c6f48ddf1f96006c3de939882fb040c0be8ddf21f2375c1448fc11bb905f63da913b28ca05f23dac06b02061ed46f681e7031213e407147b58b321ed4a4a54c3891650947da5495a98637bca6094952275530e89d84fb009646aaa60c4ed293319dc6f454958312040c87052978cf237723dad13b252e040c070804b04e609c422a87b5011a06341a6513b9bb2040ca4c8ddd22763794a4a808d0916452633e8de8a27752541418deb292637a47db8de307e611b430282d92276375c1109148a52f377c19992971f9545668ac814ea97f076c032832720e2)) (q (ReplayFast.packedGroup 6 0x786077817900f106763de8dde82af0b8c14a40f78cf237ba040c0810802379c1fc8de307e203dc6f484b309ae37a423a80f302fa37546f585c30a0e1eb43c983db1bae3f1ca4e40f78102041ca12408189f24ea40408dd90c2637bc33b8de9031200ac08390e08103020407b8de909f205f46ea802b0312055c0ce82d9295237720ced3a90bfe153c6e881cf033a378407982612066376c3868dd2810303dc6f4817d1baa153c6e881cf0a8e4ea42ff806b0056331406684dd09ae37bc6f39199013e055c0ce8de122d645641928dc30772377c1e892e90f7e02041b1419d864e1bb4a18415784fe0a0c6eb8fc71bb903de27c806b0056041c8c3402b81ee34b4015845d02ae37a406a8deb290211cc6f140f78056055c6f4804b890237aa015cdeb005637640ab8de90096136c6f681f31bc207c46e8832703ce37540f691d701e6170c0b781e321dd012e0ab8de901e603dc6ea804b1bc207bc0f581f31ba2475c6f691011d0637aa025c1571bd203cc025819d01ee37540158dd900ce072c17290fb0e6e07846e881f11bda16fc0f1905d0405078e06a83bb077a0c1c6ee41e1805637640ab8de901e60b94a5f419d82ae37a4079802b1bb2024c0638dd303d207ac6e894bf1bc103de0ab8de901e600ac6ec81cb2276078c0f081e51a5a37446e991d71bc2024c172832706b6414a079c0f301ee07d2025c5ff033a37940ab8de9005637640258d2d02fa37541ec84891bc637ac30185c31bde0a4c0ce8de502ae37a40158dd900ce072c201844721f61e8439d87a90a0e12c47df85770b5e16746f64447805635dc6ec440382ae37a46f384b307ea141c3d587a309310f660be8dd5033a37940ab8de90056376407080d508b6212400f83f90806379c2668087012e12d40b281591ba24b246f081eb03e6374c2c58ded0af6306a025c3d900563764172826304be37845018dcb00950f660158dd91bd60d6c14283d900021c82149c095012e376c110c64f1bcd067611081571bd206746e881e31baa07c46f685bf1bd6173c82e846702b22772110c1571bd213640ce8dd103d2374c04981cb0056376403381e31baa03dc0f78de105ca419c83280e108ba113470785ff02b906766f581571bd213640158dd9033a375489d81e103ca34b46e98de101e63f420cec1571bd2119c26c80f70b8605bc0ce87290f5e1ecc28385970ae9055e0158dd901aa055c696817d1baa111c6ee822104fe377c6eb90fd22ee37ac4468dd10f363f5c0ce422182ae34b40be8dd51bd611e439482211ba206760b7802b1bb2523c0ce82928443111c6ee81571a5a377c620802b1bb203540f79177030a37846eb904305ca088400f8dcd04cd31063a384798f3e11e4446c1571a5a00ac6ec845d091612346f28de30c0a3102223c1571a5a05f46ea802b1bb2072c14182d901ea223422e848b091a37946f1860507e650448a384469b9b17fc3028fb51bc922360158dd9050611e60ab8d2d01aa022400f801b21fa3edca3a8de301ba03649e691a114d611e46f542339fae052a0aec6751bdd055e0158dd9050a08cc0778dd503c607840f28dd11ba63784193835b02ae38f43938fd7000a409437e815d0bfe50c2119c2330056376414281cb111a3794302847128220b946f08a03033a372e815807e911b0d6c4464a0383ca07bc6ea816d1ba122364468de7012e08cc6f583d98056376414283d91bda121403f86f70df64134739819d1bc122360158dd9050a08cc0e58a0308ba121c6f1803f111a37bc3908d7785be34f63278dda8e430d6c0158dd900ce072c81080931ba607a40f58720911b0a14173888c940710040158dd9050a03844248fdd0bfe280c6f1803f08fa01ec37b90450de2376c2f0864f0c31280e07080d50e5508ce0158dd9050a038406a80c307b237b42708de70466117423e8de30e5712ec28d42338e5637bc06182330dee0d6c03f43d9805637640e581f103e6079c6e883d91bc11cae06180cd005637640e584e91bda07c40f98721a02a3782223c0cd0056376430284e504d637b40f881f31ba20a4e1938de0846741343a480c3005637640e582931bc208cc6f681f103ce37441eccd3d1ba90a4e0f281ef03d637546e891d7029508ce06180cd005637640e584e11bce40540f48dd30c9e376c1129488846303d407881f59baa05f4696419d839607bc0f5872b1ba1057603b807d01e611f42388de91bc63ee46f2415783c607846e890471ba5012e0f281ef03d637546bb8dd0805700ac0258d2d28ca0f62025c35b009600ac0f18dd501de07a46e981ef1bc207d406a80770dee1bfc3a4876102ae09c4a0c821f044e376c6eb893b052643346ee4157a8ca00aa025c02b01ba0364662803d007e375c6f1822704e609c435b834102ba4742015c1f51ba2055c6f7804b1a5a08c41ad802b0465012e0258de507160672025c3d902ae37bc0fa80e10096111a0cec3d9064a05f46ea81571bde37440ce8fd91bba03d47558711a1ca37820cec0d5003a0672118cdd103ea072c696835b046603bc6f5924d1fae1bf4242807e82af37440fa823104e2055c192838b1a5a05b46ea8ddf03c2079c0f28dd323ae37b46f0871127e90e2e6e882cb82fa44046ea423181aa0074118819d833a410a118c2311a5a37440fb816d1bd6063c8614231844e08bc6ed823103ea) (ReplayFast.packedGroup 6 0x37b46f38de903ba025c0798123206105360b68dd482473744165923b1a5900160208dd10256044400284d509f213cc2768ded1bce37a40ee809701e64142002c01b02a200146f48123213a34b2091c1231bba08c40208deb247605347eb86fd090a3692091c0051bd200a401587c6800b00c40a8845b0bfe01046e8812b01e609246f68deb07ea34b4130814d247612046ee87271fae048c81286fd1bb201e4002826c87eb05f4040816f1ba909866f58041029a3f5c91d84810dfa0fd2124c0f30062054422d85ff0a6201046e8812b022233140ee84db20a2024c8388dd31bb2049c30a4151808211740a88fd70dfa092469682611bb2048c6ee923b07eb08c46d24347890e48ec8168de2824b331426e86ed1bdd048e017802b02460492130c2491a5a05447eb86fd0e4e409422e812b039a09846ee80c3024909262458de90cfa377409281f50491098622e812b050a05560aa807a839b0a0414a8155800a09920a8c0411ba205440e78dd502fa34b40a6c0411ba2044491d814c82a301046e8811102a104960208dd10256044401180290056038c3e394a901ca04246f48d2d1baa05b40e7814920a63f5c00086fd090601e2091c475235637ba033c4851bd5010601480230056010407180671baa48cc1a38def0f6a527a033c3471bde1cb40908dd3039a04941a38def0052008c015804101c603943908dd900ce024c09587150f6e048c3384125868e37bc39086031bb1048e0908dd3039a0d1c6f7866b0e4237640958029004600ac02080e301ca126c6f281551bce0fd40928123198a09846ed86510971126e1a38def07ea00a4011802b0082038c07287211bb204846e980930256181c273849b1baa07348e2929e893703940be92332922368c6964155868e37bc2718029004600ac02080e301ca05546f087211bb2019c0908dd30126048c0958111093637940af8fe9077237b41b481d9207e38ca24dc3471bde1c846ec860709350d1e0208675198a00ac0908123024a05546f083471bce17fc8cc849b1bc90d1e325864f068e1a6a24dc3f50052008c015804101c603943908dd90242374c09584df093607346ea817d246652443758d2c89373bc4a0843f580521c846ec80410e5d0dae19a8dde868f0d1c2824041808205546f087211bb2048409280f30a7237a427784eb0b160dac6e980f31bd213ac6f384ef1bda15ec2768def0c3637640798de909da37943038a9086d70a0c6ee81d7a326377a020c1551bc201046ef833500e5010626a80d702aa37843908dd900ce04846e9809302561c548338717204a41943d381d71bde0dac27984eb1bca37a430383f5002601041418ddd0e720c1a1fac4d5292211221b5c1211ba6024c09584d50e42376403387170f4e075c0aa8de11bce37bc26a80930256019c38b87a720ce1bec8328dbb06d615ec6f684f909de37946f4860707ee1124280849886d71354018801b093a126c1fb83f5096237946f1843b08ba12246968575050a01fa0ebc4d509f613f427b8de51bda167c6f341558e42376403381211ba6024c09581d702aa14e41b584d509f613f427b87171bca37b46f387a70b3f15ec1fb849c86d705540908dd30e4237640928123005233142cf85ff0e5e0dac2d08dda86d704ac112836b0de21cfc39e82988e5f00ac14182851bba52a469645a18c9a43c22cfc67502a914e601180290056039407983a781c613c46f441558242374c3908dd9004600a40158def02aa039407980e31bd213b427784eb1bca37b46f3857b24ae0e9c2d041559bde04846e981d70e423764033809302561cbc39690fb20ce1cec83281550b3e37946df8e0f1bc611749f185388b3f04846e981d70062008c014802b0a9e37b46f586d90b42167c2bb857b1bd2379c8c885091f7d1cbe35a812502463314a37472d8246048427484e71bda3fa46f24721a8ca41a230ac60d0c2a1a6a386c02f04e51bb601792210c964e52095c12b0dda1c4418a8cc505d20b846f78ddb0c9a4e6a376d069025516763ec8dd08aa3182c9e4412b9bb20b7c6ed82e51bc21c341bf80310052008c00d92e905ce37bc0178cc50c9a16746f685311eb61544095459d9bb20b7c6ed82e71bde193c6f382e51bc21c341bf8dd306d20b646ee80290dda008c9238dd50b3a37a406680c9022216fc2bd8e330f0a1cba386cdd905b2377401580290dda0b946f0802301c60b7c6ed82e71bde00bc66282a30c9a0bf49ca83b08ddb008c6ec859d1bd20b7c6ed82d91bba0b946f082e71bde0304088802b198a13f46f686ed077240f41da8325062a37541dd83cd0c9a16fc9d2834728423742376c2e71bde13dc6f384fb1bca0fdc27e8ded004616746f482df1bb60b946f080cd02220da41bf8dd31c661cb48329491294516761738def005613c4874457582ca37ac91d81791bbe375419a913688f3077c03983351bc10576279867702b911d626e84e709c637a46f28de7013e1f1a008c1db0df6019407994a71bb61bdc3ca8145001200443d082e505b637646ee84751a5a49a42ff86130f86379223ac22f1fb25062223c1db02da0f6c698840381e6012c03c43db83b601940798001000e000c01e81491bae1ca482b901d0f3e17fc3e18de50c2637bc1ecc4dd05d2419a1adc5a3035d0a5614093f083eb13ec0f7c02b031252a20f1c1052169))) (q (q (ReplayFast.packedGroup 6 0x1bc6ec8ddf01a6331419388271bae0c0c1628d9280530624015907b005100360b680c301960014015806f00e237646f287c51b520a0426f8015064a37846f3807f1b861bf41dd800d07721cdc8eb8dd306d252f42d9802e805337546968ddd02da030c06584d5005237640208de1077a044419280610b6643bc1018deb0cea000c39a86130df6379423881e080c30c946ea83bd1a5a032c26a802b198a16c40308dd3217a1c9c1f6911b1bb619347fb832f1bbd0446696816d05f5018666281108083375469680291bb23314020806102230de46f384df1bca184c040c9cf04e5018601591d71ba600bc1b490e5077101060a284d50056142c8b086130c22379426f8de72882156a014c16d0186032c066800500561f146d48ddf064a37846e183b907760f441b4802923ae374c01785b3297a458439b85ff285500be06588f10aee04540a54029998a0df40068de709be37942a3854d0d361914846400da78e0de2002c02b0052008c01880051bca048c6e9800d09aa139426f84d91bda379c6f4857f095e142c1bc400d8246374c0208dd1025604440118029005600346f681471bde0a4c27e80e3005e37a49199107020e37546ee8d2d02da0182017c02f01023752017c0051bca00bc6ec94910052008c0a38def001a37b49218ddd04b205f46968d2f0bfe458212cc1471bde00bc6ec800d1bda008c01480811baa05f49218d2d05023772040c1471bde0a4c0068ded010201046e8812b0222073c1364147801a37b404081231ba600146f280411ba204ac088801b004600a401581471bba441c6f482591baa073c73c8d2d2952041427a90431bce059404b903084b300346f681471bba01046e8802f1bb2020409580051bca181c1654147800a37940178dd90c0e00346f6808100823744095802300520a0c09281cf1baa05f48dc8d2d01f237a2017c00d1bda048c6e98129024e01046e8812b022200bc6628081028e37bc2a8829304ea0c9482881db296637820a3c147000a37940208dd1022200bc12c8d2d08d61c342ff844d0f363f5c138832524e21c4212cc041005e09c47ec949e828f00346f68081008237440118029005637a48dc84ef1baa038c0e781071a5a05b40068ded0246374c0028de500823744095811120621e6404b84651bce378c2bf8fb28103008c014802b01ca03cc07184ef1bd1003601781471bb253140a38dd904b201046e881dd000a37940918dd30252049c0958111005e33149fa87290f3e02048288095012e00346ed8de7089e17fc13a8651068a1a6a040c02f010109660a38dd9005e0964130808181020d1e2ff827284c3378413080051bca04440208dd104b24fd4394879f028e37640ee81231ba6049c095802f20a2003422785ff069a09d2130c0051bca04440208dd104b24fd4394879f20ae051c6ec81dd00ca04ac1309051294e3c72130c1231ba604a466294290bfe020212cc1471bb20c9402080050b32048c6e98129005e365c13a41478082374412c8327028e378212cc0051bca09646f78607008237440ee812b022202048389050828f051c6ee802b064a09846ef41d783ae3782165d4bf1bc2377c1e6909684b3051c6ee80411ba207740918dd30256044401585390526414412c8325064e37546f083d3034e0ec212cc1471bba14e40208dd103ba04ac088903120a205b4a0f83271a5a078e0f18de0828f01046e881dd0256044411881471a5a05f46ea82591bde0a4c136d1012061096611880411ba207740028de50256054630382830249051e11880411ba207740028de502560a0409286071bde0a4c0208dd102560774088923b206104968e28259089d048e020819927a600149ff4081800a37940208dd10222008c014802b01ca03cc0718de909de13ac6f687d91bcd019e2768de8800b020469681230bfe001419280411ba204ac011802902a237641938de11bbe049405f81dd039e07540a38ded1baa374c27c83cf1c8a491c6ed8ddd044a0a0413390450dee019a092c0411ba200140a88dd91bbe0c9c6f08325005604946ee8261879a0eda092c0411ba200146ef83271bc2020469681230bfe04ac0888231050204941e78dd502da44a43a14125824603dc304860f0082374400283271bc20c94018801b004600a4017802b198a04920a8c005064a41a2040c12308aa054402080310036020404480d71fba14c42ac424984e237620a8c041071504967ad83b080cf019c03f41238082374408880310246116c0928de9091634b491d81510196030c836902b068d0546018812308b604946f4848b1a5a01046e88023005200ac1248ded03ba054407280e2849304946f48123000a01046e88023005200ac1248ddd22da04346f090e1064e3762124c0310246116c0928de9091634b40208dd1005608c40a881cf1baa48cca434125824601046e88023005209246f68125039e076c6ea8de1248e377433d91611bdd0496018812300820984696923b01e6116c22e8dd102560444836815124123f5c6f386fd024a01fc1428dd884c319dc6f781f52939092607984ff0a6201046e8812b022216640ee84db02a234b40be82cb1baa37ac2ac85cf206216f435884410c5625a20a8c0310246116c22e80411ba204ac088815120da40c47eb800127dd0546020923a824701046e8812b0222135427c84f309da) (ReplayFast.packedGroup 6 0x3cc6ec809509b2014c696846b00ce0b64140823102af018c8a5414d81e63764112809509b2014c696846b00ce0b64140823100c6452c26c80531a5a11ac03380f31bb20b64140814d04ca1d1c82286f7052a001c8cb414d83b637440338231064a3d5a079c06f005604546f4905b1bce05340798de4829b04546f4806f028f00ac276918681e704546f4806f005603cc6f684ef230d03ce08a8de900de019c11880531a5a00ac0c480e309e237bc30082dd209603cc6ef411580ce0baca4e406780ce3772079c47903ba3742060c1e11ba902fe235949a814b44846ea407d807a01a6a2e807a80cf014c696818900d217fc0ab807d1bb209b480e817d1bae00f40338de50c0211c46f7807b09ee1bdc08a8de680cf014c696827900cd01f603481890056180c3028def264a3792034cddf00d242d40298d2d00de3764142806d014a378417280c280d306240298d2d000a00ac662806900fa0a1414581571bb2375c6ef90e1203e089c19d83392092135419780a523a2378c23e80bf1bca46c41308fc31ba902fe6f18de11bde13e427984ed08a637b426684b3291901f60348def031200ac03e80bf1bb101f60a380691bde06240298d2d000a00ac87084d508b2379499f847101e637a427584ef23b6379c6f683f702221e7c38080c1203e375c01e814d00fa02940b281628183014c69683f702221e6c3c0809708e20c940ef86ef01de02946ea83430182425a079c0531a5a11c40c48005198a03cc0a68dd7203e089c35b91d11bc6060c01f879f0e02526a0a3c18900a634b401581471bb209b480e8dd702fa05346f287c704f237a20bec0531a5a001407780a5033a37520a6c0531a5a11c401e84d52375051e0348def031200ac05fc0e305ce06240298d2d0056135405f81471bca1f1ca4c414788e21baa05fc0531a5a001401580a5028e02fc3ce8165204a457c0b140698312014c696802b005237a407180f30906135427d84f709fa37946f38ded21aa025c3ce90650f3e4094380814d02ae23d401e8dd7203a01a46ec415780a634b4142828b1bb240746eb414d805606240148de900a634b427b8de709f6379486a879f0e021e748129065012e13f46f684d5090603cc0348dd90c22055c7e580791ba2377c7e1814c82af014c6968005198a000c01f803d1bc6375c80f822723a20c941a0859c80d3014c696800500560a147398d4d00fe37841929121076e0f4c6ea405380d217fc7fd805280d33fec0ab8de503c63764302805380d237bc0c4806b0056014c6ee867d074d014e0ab8de500d237bc0c4817d1baa01ac015802905260c1c6f480e31bce0eec07984d908d213f41fb8ded0892074c2df879b20ca1cdc3d682030a0e059425a80532085078e0348def031201ac01582731ff6038c2788de907aa19f4236415780d237bc0fa8ddd02ae041c8a4415780d237bc27d818900d600ac071406980d217fc3008de52932041ca61406983de19dc6f48fb71bd601a46ec81571bae09fc74c41578cee37a40f78de509ce3edc6f1846307e611243ce902500d237641738157020e19e46ee94931bb61bc473f8ddf1ba20c9c0f14157820e09ac430828304fe376c6ee94931bad01a612b844103de379427386771bd23edc6f1846307e611243cf810700d205f46ea92691bb60b8c13b94bb0e2e08c46ee901d04e6055c9e0830284af07bc334818900d6001430d82cb00a2089c01a85e304ad0b2e33481ef0c3619dc6f48fb72612055ca4a929682af19dc6f48fb728ea375c0f78de509ce378c23183f308921e5c39e81071bb652841118303054a055a0f7d4c103de4a5a149c4f72951060e26c845f227105566f28dd905b201a407984d50cf637bc27b84fd1bce37b404b83f729224104002802b03a607746ea8dd102fa34b49fc879d0f3e4094380807f02aa05940c141df83ba077c82f427984f213eca4b427984b200ac8844081998a0202136c02b04b24382130c16d2949096612c8276832f065c6f64259821237540868de903c3377c1928339066637442238de0825740746eb86ff0ec21bdc3a4800503c2378412c8dd106721ef409581d11ba9096637b874903c2378480e8dd70dfe1d8482681db1c9e04ae072812b04ea09e4a5c8ddb246624ec6ea41e1a03a375c072802b066609d413c821f214e376a0ebc03d01ca078403d8dd5050e04246ee41bf85020b64118800500561bec3a0807f039a059491d8183864a058a061cdd103b64052060cde1077642ea05fc0ef1baa060c0c482311bba03cc6f4802b0f8e379423880e500da41e46f7860120f603bc6ea87b5000a058c0df8f8f0d72155428686950c2e2782052d23b1ba206241188ddd01e637a401587c71bca11c406180bf018202946f6907b09de01bc6ec872f0c0a1c94a568448814b48ec6e88189046237740798de900561f1c6f28471018602fc0528147089a01bc3028dd8814b11c43cd879f1fae1c040a780a5064a000c98141bf8462377407783df1ba9051e01580e501e637a40c482311bba41e46f787c701c63794275811107ee379a095c06304f206fc6ed8dd7012a0b8401e90208247198416a41158f2a4fe2088c47120a901860e992528083062401587c7252d00be0068ded1baa34b40b681451bd6063c2de89948053043483c400d9baa34b40b68029001a37740eb80c3019a)) (q (ReplayFast.packedGroup 6 0x12e03380071ba2073c6ea923301ca014c696804b00fd01e60398ddd000e37440298c7b1a5901260038dd100ce03940298d2d012a024c0628ddb1ba601243a240738026002c0038dd100ce03940298d2d021237540e787451bbe0c941e68061012a024c86e4061800e374403381091baa073c07280531a5a018c4b1401380ce035c068872e8017001c6e8806701ca014c6968de103b6002c6ee81091baa05b400980611bb1004e0058ddd00263784007c0531a5a407c6eb803d00ce001c6e881091baa05b40868de903b6039403194191bb6529c37d84028017004c0298d2d00160a1c14080a51bae089c6ec400b80ce03940298d2d00c6001c6e88de103b6002c833874120ae01cc6ec83270182003c93840738026014c6968073007a4b02039c013000e37446f081db00a634b4031806701ca002c3d086f7000a00ac81091211baa48cc80f807b1bad00fe0298d2d007e01e2005c0131bc2001c6e8806701a6001404a80970002002c6ed8de700e6375c11488131bc6029403c86f7208a030480f8dd881830c9c13240a580a634b4140824880f3019c07280531a5a0014015814700ee48cc05240738026001c6e88de100a634b414380731bb20c9c4114073a996004e0038dd11bc2076c03380e501a6014c6968005064a004c6ec80c1012a025c0048ddb1bce08bc03c8de31026375c0398de9246604346ea8ddd02da03ca039c005012a376c11780971bce019c06988131bae00240008325000e37440398ddd00f61bdc826927080f7014c696828700ce0394241807a81e705248158e8e80f303040048001064a001c6e881db00ce03940298d2d01e6377408681091bd2375423b816d24ca01e2079c0c100120c940038dd100ce014c696867d246637541de909e8183001c6e881db00ce03940298d2d00c61e8437b873101e601cc0608ddd236a378a079c0071ba2076c03380531a5a37a4919810d1baa37741de8f448183001c6e881db00a634b403380e501a603440028cc500e637746ef832f067602fc6eb803d050e120c86740bf844e4742039c06700a634b408480c08027001c6e88de103b6019c07280531a5a004c030c28525ad004e0298d2d2476001e03380531a5a001c0848dd5002605e46f5401380e63764030812b017e019c00381091baa03940298d2d00c6004c13e8dd71bbe0cd46f081d105ca1e8404a8ddb248204941dd80f28257019ca5b8006824b01cc6ec80531a5a004c13e8dd7000e045615c8300802701cc6ec806102b60c9405f904500ce001c0848dd5021a37a407280531a5a018c00987ef20461bec6ed836b1bc2074417283d90f4237bc26b822081e701cc6ec8061064a02fc3bf8067000e04246ea8369075237840e883a480e75194030c00700ce014c69680611bb2096435a80f280c3019c00381091baa01cc6f2854f1bda074c0868de909b637ac2e180531a5a120440d80bf01ca018c030812508aa29a45b789150229049654c8b950882045612e87a080c3019c00381091baa04346f480731bca37ac2e1854f103637b405f80e500a634b403185ff02ba379c030825f04c628da039c0bf0f2a019c00381091baa04346f480e500a634b4002846b09b2383c9fc8def1bce193c6ed82df0f32074c039819681e702fc3ca8067000e04346f480531a5a331412c85ff24fe152c6f294b721a502fe6f5806700a634b400380bf1bb2096435a86f7021237540868de901ca034c0688005198a12040bc81d7247a375c6f1901f044e0d048e840bf8dee014c69682850027019c00381091baa04346f480e500a634b46f5848102f201fa003cdeb00a634b424280531a5a377408a8dd9037e1cd48a480071bca153c6f68deb1bba014c696806701ca042c6ea817903a616f41018ddf07760ef46f0833526d9001e6ee81151bb20b640298d2d0502001c37b8795208a3bc430282670026112a003c0531a5a377408a8dd90502019c07280050056001c0b18165188e01fa003c0531a5a377408a8dd90502019c07280d301a2001466283250d72001c6f685491bd611bc0eb807b00fe375c01f80f31fa647446f1400785b2014c696828100ce139409281d31baa48cca4880bf039a001c8cb8746824b019c0728124822b0014015811528ca058a08accc502b604546f2854b0aa649fa08ac15b02ca377403380e500a634b408a86f71d1e4b0208ac15b02ca377403380e500a634b43ca8ddf0fb6407c9fc8dd71bce0a1c747812b0bfe11342738def1c8634f2033c067022a37a20a3c03f08ee526a033c0671bca01c40a340f9839e3752079c005005605940b183311bbd019e03380cb01f1019e0798dd90c0a019c16c80531a5a0a0411884170dd503e60a6806d02aa137c07c8de682ab019c0798dd905b2014c696828104620496302812481f303e46f4802b20b505466e78e74829b019c0798dd905b208c40a68def09ce05420a6c06701e6376416c80531a5a0a04118860508e2412c6f3864f1bb61bc482286f7247601fa07cc44300ce03cc6ec82d900a634b41408231005603e40aa846b09b237bc37585ff029a376c04e80e300da37440ce87e902ad05360798dd900a634b4033828105b21364118846b0dd617fc07c8def08860554112814d1bc205f40ce8dd12312026c04f8dd31bce0fdc0df874d0f4a0a640cd849c833b07748b08dec82fb) (ReplayFast.packedGroup 6 0x5b40b78d4283ff276c2c889d683c709bc913929082671b3c09d80350b8a29841378547278502a62ff81df01ca07cc0f083b5035623c42d98dc309fa1ae41c881c906fe069c1b48311064a026c2f08e230cb204cc25884a50a16134c02e8d5f043e09bc11c81e3244e41d40b2818b28d2043c2e383010a8e0a94013843d08ba02a40ff82970e9a1d3c3a0873710c238240f78df283ff382c7148e2d1a6e37d40fac4d91cf102a63eb80a90e061c243a48737052e35ac6aa81ef839e07fa0f1d3b9028504ce35c93ad24ee12bc099903483c30714a1392c483bf07cc27e916b21ce026ca139170839b10947b341bf837e073453c41db814239ec74482ad1d2d075e05092df1a71075605082a9101d073693081bf081e29aa0dfc71924c10676373908c83370e6c1d18bee832f0a1c8174055838a01540e1418380b642420bec11f1fc905ae2d485cf09da15720aec56f1741055e0ab86230c5a29aa0abca6d0c6a2a7a008c809002105562d38d9e829b197c965414b80660a8a0a4c5e90095051e0a381491ada09f476f4149850e09ec6b441479db2359c1408ed481170144045412b8cc20a7c1c782d2824344d44bf83a9024249a41a941258d661b1208ac5d9261d03e61cb81c281ef14bc22b855a81bf178c22b8616819b0cbc137939b23a1032e04f806f2281032633b86791ec1030e73780c31ca605dc6ac40c382e205ac6a540c18dce0e5490040a78ada11dc6e340a580de02fa040cd851add01ee33285fa80f31a448ea40778cd24fca039c3a125f1019e09a896e80c3198414f865880a70cdc1e883b68097129c8bf4049816a10c426840418d421b5201fc6671d3900be06f93aa805726ec4e283a10746271a009c39507d50046387870a801f19d427b8658801702641c8800a801b03fc163400b816a4ef2003c4a1000b197c8d940038982498a000c003064a00346ec80071ba20004033901f1bae1d7c8854003801a37640038dd100a634b40058dd502da000403380e5000a377416b82db0006376c6f08de5045e11c46d2800f0dee448c6e94005801a376400080071ba2019c0088de1000a376c3af94ae800b00446f0800d1bb200140038dd100a634b40058dd502da019c072822f001e374c8648037007a375c15c824e8023019c0868de9001a376400280071ba2014c696800b1baa05b400080cd0192039417483db1bde01dc37b80112599003e4f68e12801b377c005800105ca378416c8ddd079a0b7c6ed830105760722002c00100a634b40028dd905b20b9416f827d1bba37846ed8dd71bbe0f3408a40058016375400080cd00ce03440298d2d005600146f082db273237746f481e1001d002e00080670212377416d8de105ae376c16e8def05b2376406680531a5a002ca5886f68017019c0848ddd0006379400082db1bc20b646ec9413295d000e00082db1bc20b5c6ed82dd1bde0b646ec90e51f450006003806701ca014c696800100160034001923309b6012c6f68dd90186029c6ef400d80c237740298d2d0502004c6ec40038002014c0308067021e00346f38dd5009237940038dd11a5a01cc6ec80030dee4134822803f0a2a01040178dee807f21242ff94ab029500360038dd100a6138c270800c800737540398dd9000e37440298d2d02da0184033810f1bba002c00080491bca039403b803f0006378c7dc85ff046650aa039c00b2582001c6e880531a5a05b40308ddd0016019c072802b1d1e1bdc37f87490ec201e46ed893b00e6378203cc0611bba002c00080491bca3e8c07b401380c2377400080531a5a004c77940618016000406580071ba2019c07280d701a2014c696810d021237a46ea84db009605b46f68dd91bbe52d46f0872f25ad002e00080cb000e374403380e501ae03440298d2d064a002c6ec8061021237540b6872f0e89018600083250016376406580071ba2019c07280531a5a3774140923b0e89002e19280cb000e374403380e500a634b40058dd7009637a4919810d1baa37740b692931d1d012e0248de509b613746f68def0c260202005c0491bca089c139800b1bba184c07b4049800e3744033805309b2139c2728de9246600366f7800d1bd9004e11380531a5a09cc005828d1bb9002e033802b021a11d46f48def09b2184c6f240018016004c6ec8001000b43940298d2d203e4782000c0131bb2002c0038dd100a634b4000816502da377c6ea8333226d00060038dd1009203e4024804b0dee1e543a480071ba207546e9800b0026376400080611bba01e419e834500f637940028dd72392376c1178e1306ee048a002c0672466034c0688005198a089c05f8de3068e060a03dc0071ba207746f68cc50102151c30a407980ce012402586f70e92001c6e881d51ba6002c0098dd9000201846ee80e500a634b401580791bb601cca57407984263912039c223214d012600580131bb200040038dd100ce03940298d2d00c64084001803d20a6375c192901e8003001c6e8806701ca014c696802b198a025404980c5000200246ed8dd300ee08bc1bf86f71c264134330814913da0f2c8aa4013800e014c696923b0016001c6e880531a5a01241dd80130dfa01cc39b8dd5039e3d12009c01300ce03940298d2d00ee012c000807880e70f3c6ef404980e63774009800b009201e403380071ba2073c6ea867d2465))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138c40080c3025a220c7fe90110f120f041d0892489cb4ad406144e3802a229c0fb806d00d6064c09684d700de01ac4418f4f26ee309a270c6af0d85137612a8c7c89b7053434a91fe89af136c038806d246a373c7b184d727d5136e038806d1b9e135c46d890689af39d4315890289ab084c9c444cd8d3211a425fc2a1071112e602e9314896f0a7c90283870622370a1c0c69b07021d7225ac06b00da064a259c75d0cb112762129294893710a436086cb10dd120634f92e31eb511f62ee901b084217ea113c5df044e17da23cc5c124dd118e33b867d1ec90df61be871b0e6618dc537408980d6014411390ff017e022413880d1203a11e4306846307f24f6223dc597184511e61138051017e09c404480d121fe01ac23980bf044e09c40ad808a88ef024404b8dfe88eb0e3c1c144738d72156c6e7869908d911be04a8091012e38aa236cb4127b111ae34d84698a6a11a207cc21101f111a6299803488c7014412a85d9283902fe80e80bf044e118c305941c88c7118c80f805108d24072231d01d017e089c306941c817f014480e822708d6014480e806b044e062480f84630d6e43fc9ca80be88d7176412a4463862a118a234c22710060952233ca1105ea297a232c11f11c60952231c8ef04a9118603084f723a5117e33085e9053a195222dc38f053e443a22cc09d1f9d114e1c68382889f28342c98a088897284c515824104862ad220bc4ab082d11267c986791ebd111e1d992e92621110e7d093d6882f16942c344038d261a64038855a87eb0a7c9f943efa1ae3ab219bc6e707de0cdc00943f3894e00120d0d2b10d2a06821f6c199079d0f7e1cd877506890f6e17b8e6287b3109415d43d594a22ed21e9cfa1006a17a471143d18bb201ea1e7c92d07810f2e1af8190879313dc25743b98b5217421d3cf771ffa07dc3b185d11f3e4d921d2c5ab096d0e2e33c90a286fb18cc3994377a7824c4a1b5c3c10f121e2c80887d123d90ba61749214869b164c60143479516164c54e434587360dba1a1c3431dd619e477e43438cfa19dc776433f8d2e0c54989433d873e4ab219dc1311ce10cc67358eef02ce3a6a196c6930ab50bee11d909285d34edc2d190aa827f0e8c8034137826e04fc01a4121862a0482173c6a128fd0b961ca92d885c703c46d242e1872a3bea136c48304d90b7e373916285bb1b9ca2d42d986b2049206fc6b501bd0b5e01c942e85971ad4a0442c789d612fa160c06f21cd00660168018857719748bc42b7812237e2154c525286d011622f8044853313d478d429787224ef20dac6cd036900860788e9480330064010429586264952056c0ad1dd10a4e896865284fb016c805427989d61caa136c03d0516526a135c3c922e509a60b78e8284cf1a4467040a7814e15b4237846708c236f2053c0a704ce11ec2398dc484cf3e042408db8814f029c7c14265828204e42e242638cc6143c21284ca84c307fc80b425f8ee60ca212ec759056d09663738395128a030212bc66728950926096932e8467199c8f1421da42a149410e853e846306649db40a7814e3e2a117c6630946107c26842258d6a156a111d1af0956038c110c5af1b3d087e33a8652843b17347dd85d08213042410e42038ab604648c041ff8a4a485429f805d087600c41ff83f90aaa156c0f8817f02c60b0c71141e387520c4490341e18b2a2b7a0efc5b32381076e32e85fc83af14b48ff41bf8bae1a04793865482a3012c34a921081cb15c4806403782a21b2435086cf01ca077c0f981e1006e0e540e4811b013613f40df81d706f245a426884cf20fe4e44086835507dd075e2859468837f075c8b081510d0e1a3436486a10d9e1a2c07281df03e6078401b83950392046c04d84fd037e11541bc907722d206ac83f81db079a4f947d48e13202600740a141db87de41d42ad41d7a2c20544344868d0d921b3c07281df006e0e540e481f303c2026c27e81bf06f241dc28b9169035641fc0eb83ef021e0d547d841d783e60f349f28fa90eb64f0a0dfc6870d921a84367868b023607cc27e85a3035e0dfc8b49277095e40d4a34855b021a05fc1f7415181ca077c0f981e1006e05441dc81ab06fa23c43739161033a197c8d4947f0baa145432e81bf0f7e1cca0dfc6e70c661efc639415183e6078401b83950392046c1d48e5b01ca077c04d86b922c246a47fb833f067a3504196940908aa4ebc09d804f00b6020469f89bd132e18d44c6414f9792164c5eb4133978e164c5ea4037806e03968b080a980da01c40a84037806e4582051c4d3095d00de0ef8dc303e60ed435c831101521b3c8d4869b0a8e07cc0f0809b1b860ed40d581a706fe0e440e488f103be02a418886cf268a04cc32f94070d9603942d983690a9214942ea8723021a14549c8865d03c600d401b805b029e0ccc04081ff0c4e366469d80a31afd053e2ff8325029e076c101821f037e073c1108d9d03ae05bc74941bf828e06fc7714221839e05b4160861f1d95087e7878d7b1e223b5c78681792305080e05182030ea2075c1548e1d1c3e3b646ab91831e2d080e6bc8f051e0e3c2476a816d2305028e15582230146426414b41db83b6028c38387030e821d2410187511d0e0a5a101ce891aaa09a4748414f8406053c6f98df11bee41bc6fa4203828e06fc706414f839e080c38f814e8407) (ReplayFast.packedGroup 6 0x24a412c82dc8d87163c5b646918ce6038a0cdc3d516c20f540cd8ba287ab0f541cd8a5116ed1a067528db302da3bda338c6a11f55192e29286108c63068c2d446278bc248aa312c58d1835187e2ca8c1e8c371644617461792de46141a44615964a165459144cd987616346194205872e02e4102436d872e0db200ac0150999116600a845888e70054239446b802a11aa234c01508d111b600a846c8903005424043d3802a0f4a13ec01504f904de00a8136888700542214447802a111a149c01505250dde00a8376867f005419f4265802a0992111c0150445096600a8258819b0054066417d802a05f22e2c0150b89184600a934c80170054005460f802a4742014c0150051183600a9244857b005415e4609802a49aa303c01514c1178e00a91ee8baf005478045cf802a3d6a2e3c0151ca1170600a94028b5f005497a45a9802a4f922d0c015281d167e00a9058852f005414b459d802a4eea106c0150419162e00a8d5e8af700549d74575802a45ba2b8c01525f9142e00a850a8adf00547d0456d802a46fa2a9c0152651142600a85088aa30054974454d802a4bb229cc015234114ae00a90ea8a1b00544774507802a439a282c01521a113e600a91de89db00548b544eb802a441a273c01520f5038e00a80e289cb00542864035802a00d2271c0150a55137603791d289af164c5f344b7802a02e44b792c71d6241640e344b5877e0a3c17588fc882b0e54a02440d8cce42e2201c58f14cd0f36108896e86db199c05c82d286d71a0c1b643378b1e30c2193c38f096d0c8614f923700c10b163288388850300541c881ab121612b4976427b886a49b42a141cd8a4e1a841c881ab121607343248386839b00541c881ab26e249f425685c900aa4bb2079c0f306fe48420a3c4fd211503ce32f84a70096195c2f0916081a70e440d58386815330ac20a8c4280ef00542349401006901c634d806f802a444a036c2f5140d01ae1478076805f0ccca0c402581e203ca011c26f26c1005601788db0046005405480708047005442540178b320b7200ac02f002a1b9c2d980d300de01b40358017004a07341b582c506aa0f34181824f00461fcc3fb82f1047e085c0098e8b1afa051c1cc83a9081a41843fd402386d600541628355079a008c0968025002e093c0698303002a085c13d4023804a005c12780d3060600540118395042e0cdc95e8143064201bc0358015042e051c37380d3002e4f1c1938281017621a43318faa879b0dac00a82c50dce01bc036806b080619847ef868d0d0e0d4c1e68d88850301bc036806b1a9212d466e8281195d12d60b68167195909ee037806b028e01b46ab8d511a9e09ec6a34403802a0e4c00b8025236e2412162c36b002a1b9c037806b002e009420184b507261b5433282c509b912d6069806f00d6005c0128303049e31f2201c06f00da1a34343834e858b01bc03582c513790dae0e6864111790c9e037806b1cba35141408e5e8643034c181806f00da01ac00b80250fee093c1908d49028d0c861788852839b073419283210b320d8c16f80148643005419281cd06c6086c373839506421f84320801513021aac8038f710db60e641d1897d0cd20fac46f93ed1ced0c8600a8325039a0d8c8b38395025a1b9c8088641112e0c2c19092b3048621c44a08972839b0c9c1b581cd0c5602a4408436b864e20540e6c01500da01ac10b808081bb4b6c3488540802b073406e801525720d9a0e6c8db03990cb61c8895e84ab15dc25741cd802a0d9c06e41bd9e7218147bd401581ba0cb41ac84b5002a06f442588410c4a211a0dec025002e005412a80d300de01ac1838d88802b0cb435c801480e318ac4234015837a00541b5883500e201ac24a84250b2e20ba0dec641037a03741968359002a0dac4a381cd0b2e24d20dec32d002e009412784030d2a06f2201c665065a190420180dd06b2005434f869b0bea109449a852d0b22255a201c403065912d619686b7253a03741968359096a25cc3208840896b18dc06e832d06b218cc42544038d3206f200ac0dd065a0d6448f80151056100c318891a8807005435b929d0c76245a1b5c07100d6223a1a4c3970172199c16a432da5ba0d7c06e41bd80e201b49e540dd86d61f4c06e81bd065a205440292d327162034408432d864e00ba0dec0dd0fa606f4096807100da12d440a8dcf1cea18ac408432780da01ac19341bd81ba01c40368dcf0a6e01ac2c98967037a0c9e1088194837b01c40378023002e050c7368e651cea181440840dd8fa6135c06e806d00d60c9c44b89810102030c6c2812d037a06c493d88df065a100c988432d80de01b41a4919507320fbc4be432780da01ac272808101ba01bc036832d064a0edc1938f331d410c9e06e832d064a0edc036806b018606c40de81f709ae01c403792bb0d264c4427181711b4e0c9c6c5432d81ba01b403580c3036206f409681f709ae01c42738879118649ec44f93110d320cb2273d3e924564bda272c16500da01ac27244e380da23a474d83a111c90dae271806d00e20dac35c92ba86d70dac400806d00d6030c95a836b89ae1f4c27184e703ee01b403783490732247c03584eb032604b4441821112220daa275c4e300e250f2273c06d00d6139a271c06d00d6138c273c19501022002271c015114e135c036806b03ee)) (q (ReplayFast.packedGroup 6 0x15f65e28597177515ae605859317f9158638b874118b9151e3b3853b8d6a11542928203242914c65978b308a47148c5be85971705148e2ca859316f10d361a68c0e82b3056438944fb8722154499644818a5e4602232c6b5115d106e61d85951841100e29287ba8083199c02043cd8bb21ad429282a9231e108424043778bb24a621a8c6a10c950d066d58dad08e23db219fc90f0fc10cbe35286dc85970e8453842bf9ff244749e342678d4e0c2c098856b12e108ae35d837c844b10842b84219872e25020efc1df266d083620f929480af015c02d81c8822b149434f81890bb20a549ca81148327190429141538cc61d2208ac1150842083208ac5d9261217d4a238224819b164c53440c38dce3eaa05fc74518be165c63c40238046183434f81892716149415480cd0a7e176421086068047190430685db004502962a784948047183432e860d0046033405f8425014a1d3c2fb40bf85761832052c023019a18340c483130cba0cfa011c60d0cba008c08a860d0bb21adc0c480a506ee1154298815f0ab502964a5805f0325008e08a860d0bb202fc34f86bb0312029406183670dce008c36986630cca406c72b8217277e4c8ca1c82bf00ae174c4bf857d0c0d008e05f80a50d76030c1b386e7022a18342ec85f500be008c627824f07262502011c1150c1a17642fa805f014a1aec06183670d6e02fc34f8189083e15bc10c802308d5030e30685d901864a5429d40c3814a1af408a808b0c1a176435b869f02a60fe481a84c925360d0406142198c7e063e2018a648047176435b869f044e008c94d91990a8e1faa0a9c18900be15bc303815304de11b20a9c72b04cd02963068561022a18342ec86b70d3e06242fa805f02a6063c7f6843907f24a6c19780a4831f183405f8115031e4f042ec85f500be062420f856f006a18349e084650799063e2ec85f500be1adc34f8189203608ac859824f0872089c011818f25360d448b482192332151c8624153822a18342ec85f500be1adc05f82cb2782054c21c83f92536022427d415380be18340c4841f0ade054c01a42cb8bb217d402f822b059504563068189261217e408a841b0ade176435b869f03121154236826f2535047e08f93908d7b18fc4c645f98c1a4b542b0c6630a7718fc532859714c513ee108940c817f183405f80cd271613ea291c62b14b913ee05f8641069f18ac06fca990b262a1a066c63f0fd902fe306875b019a176435b818908aa4a6c13780bf0ea2143205fc0bf0bf10336066860d0bb2511412686650d3e062406f8525279e181a06fc0cd0c1a1764a22824d0cca17d49e0869f03121c3c06f40cd8c1a176435b869f0312148c72b901b019a1494112805f0c0d089634f81890e510336291860d0bb21adc066929b04de093c02f84fa819b033429186bb1cae183435b869f0312197415d822b014a238c112854b069e0d4c1e3c3c722a113ee94a84fa8a4718342ec81892612148c21082e706260832291c60d0bb217dc33184fb8c7e3062106c5d9086a1cd2066c60d0cba18342ec92d50bea017c066824f031f176435b8227004613ec94d40cd8c1a4b542ec85f50d3e063c0c4901b00be15bc21c857b019a22d48fe418f8c1a4b5472b81890c1a1a7c2ec85f525aa017c20f856f019a0e640ad86bb0eba1ba4217840b04761adc01a92f1044e008c94d86692332148c36a853b025a08340c7948107224e8229dc6bb06461d8c3b58f9f0f6214ec35e86dd0ac114ee65d853b18591d760c492d50bb217d402f856f06aa0b2e165824e8eb718342ec81890eb619943ae875106ed1d762ec9445049a19942fa93c10d3e062428b870f883e1c3a3adc60d0cba1d6c2ec86b725aa17d4a3e842d28164a6a3adc5170cc6176494a84bb263d0e9629283a48ea31a7c2ed93948e9f1ae434f81890bb60aec9ca83770d3610b498f90b3288213dc32a41938d6e093c11388ae82a7054c35b834f011211940c9474d8ade388a3a4c1890bfa107c29c42cb844e404a112c5d90d6e1a7c0c488e3272a02943959368819b056c35b9207019a0d4a06fc6b70d3e10e490b82cb01be115c11285548e8f16342c98c708e8b164c2ca8c528e4f487c39391f28e8710642b847418b2e31da110c52d04411cfe10383e88a331464857810d07cd1cf62c9859714ed1cee20c86068e7350dc01a47358d42138c30340bf817e124a399d27309251cc61d780e288630e5c16941378a52138c09b84310a891cbe34a82650a811cb62c785931795182e2cb8a7e844b184c305822502c20d047fb907688770aa421d918e8e571a542a593c28e5309f42a1470d83e6038a306c6330e19086610c860c8e1b1aec55286bb06fa1ae40c484550e1a463c15492bb0832057c01a85c50e451c3638687290c822a3c2c78a848e53168c8c64727883204da392d0811c06428a38dc5a50956160a386c71b0e191c8e13793c28e4304e401a471f8b2a164c53c851115091c6e32087198d760df42c98595150a459453c47178b2a164c62847158cf20efa388c3ad01c51c3e2b7846c8e1b190454b470b871e483a308c52f0c21044e0b381128e133b7490a470184761f7237fc76f25f51bee1b182588aaf15742ab845710911bc61cb919c8ddf0e8c7cf87df200e16641b781990c711bb62ca8b6e8dd71b9c10b80128db7168c16e4259842e) (ReplayFast.packedGroup 6 0x90c4cf40a98ad202a421b87b50a2e3e1a4bec81123d525ce09c807092e3050425c85428e7f163c64a4427884e02d44a743ad872a0eb439f4967993e165463448158282205224fc65f093e48440d48410894b12947584963914e40a42b8495f862247324abc65f23fe129c4084947848a261a4a2cb010b262bc2488cc051221154e59f8b4a860b17ac2a9426f860a3f14a2c42658d6e485422a814104ca187413785c08e870ea46b245c18e86170249dc65f083a129426549358fc209268088777049110f621e93da925b02d47704925853a0db248fc691000d247632f84cf0ca645fc05884589237180c3e848119022194a48bc4a50069245605c83970cbe1d741b6834912de071414e918b02360c1c267927909a50b5e85682d6922340645fc41478722484c34a8146898317844814135834e04d40e141eb83d607cc0e284c10b0d243e32f84a109e2132a261c4c30185127e32f849e920f23a413e46318c62116a482c2c923ea0a8401a49038d2221822f3c13b2665114e1ca86971e8617a42f3800b052e3e942f485e70d2e197c229800b0ca21342430c65f10c2194a0a3c4a7029a36540d581ad028d23e632f84a7029a23e4348821e91f3129c0d2858691e3197c163865309e21a4433a48ef842e02e4a1381ed0cce24a42bf840e91d300cc79e4249a11209248434015835647ec02a80148b5f14948c7943708320c861908296850306ac14081410972473a0b1ce8502c60c6449841d984a2157a05bc38f053e03ac09587c7013202dc2a885af21b60762472c0b708791fde7c887f71b910c8615085ae81e7129c03083210d2a03ca2d0c6a10a4e0a542d048e3851e3e6246fc669289d230e2f08606917b0a3c79548b58cc2478a0e6c1cd1ae514be34e852e896f0e5c25b48af8d42449a3e3c5e70f8d229e294934e80f301e424d41158d6a045215fc6e7057d03ce0798d9483b303fc0ec48978d424de2318c29f064251c438584f70c61088e33082228abf008c69f88970c661aec1be85470ac21aec1be82dd0b56157a44fc6330c82283a305c60b1515045e2748116912f34fc55f488f80aa1542446ce3b0a4e181a3a8d0971e311d36a3681db0ea2115a393c6950e4e150a2afc92909ca4d7222bc43508421d320f1c35503c5064630880350d32115c2af415b82b60642441c65d0d3e030a43fca830b1e2a32112ceaf0449088e170822283c307842cb859315c521e608282d484bb09743b445cf8d6a173a438c6e70da9211e06a931888cf211c233486f8bc611aa434c637133508e634d823909c50b4688c8fe705a1211e17b884690c31284071485385624d2497c42afa6920aba425c637160507860f08ae890932a2431b8c7e905f20bc99a484785e22b5a420c4e50ba920d634a8652905f16342ca8a74881f142c26740a9881e02a2415c9d5194d205621591ce9027195432b85e7095d052e037814b0069204627e821e901b0d144008f9a90130a3c0a848058b262f42401cba70b262e923a3c597178519163a38c890b1e31e20cfc645254e41aa08bc117033d200614787fb8332054224fc49f094e087a3fbc5990cd2136a3f9c7f302f205bc6ad47f39ae205c474047ed8bc247d47d486188fd70e0c1db838303d60e223f4c65f01aa02c47f984cf094e318a3edc849227a194a208c5e900de104404e87ae80ef168c03b4603835614cc25685888a5f14bc75446018c06180479b47d18bce052e0a587c68c8b2f5c607839b1731104632686450fa1097e35586dd04be1f8a207c411081e31fa3ecd483271e0e7c1d08b5888270a8c8bf440f881e104c63344118822104c62a47b59f2e1ed22fcc5f91ed51f5e742913107091f56279865a8fa3179c3d78fd50ce91f1e252917e8f8b4f440e243e587ca509a3dec8cf0f791f0e32f887f00dd1efe2ea85d1021a13bc28d47bd8bc218467ac861100691eee940821e8f6f08ac53747b59846140c61e47b38f66180c3028f728f673cc43008f348f631ebc33a800f0bce3f523d7c6550cae027c03747ad885e145a3a6c5e30e991eae27c80548f53472c2e286068f4f1cbc91547a5a2ca1d9c4d547a39572164c55e479f87463ab23cec09d013223e2169c09d01320b4a3cdcb3b0b262d1a3ccc7990b26165c5f9479997e22fea231c46318de4ce23c9c39b20051e16557859315611e062ca8bb68eff2c542c98b16826f04dc958407b8852487429f81410d2a1704125807a8eeb0a3ca19476b848645323b0ca370b2628ca3afca590b2629523aed09706911c9e0a081390bc51776963858b007d154e5028a1904822ab227dc553128513569ef84fa87270e4c26a41f581de07d229cc20d0a71047e29e811e8b4338ec3934321871e0c82106c5dd041911de0498476857b4f742d042618d6209820ecc0990579067e0ec819e844714b41114197807a065a0eac2eb03a9060607a81808eb7197498f474f8cc2363a2d7d2eb0b5d1d2602e843e8e8b32042c98c9c8e832e142c98b928e7b402457d44818062115c240473585ea428a395cbc10b1a2f0a394d2ff1701118e6378c768893118c224471f84b21d9c1b147178e3e2a5a387c73d1506165453946bd83564c42325ca0905ea295210dc6e704361f52306c12d123917e674d81711b4d174e0f583b680b710ac02d8544835b06b42e985870d3238da2e9c1ad0b11))) (q (q (ReplayFast.packedGroup 6 0x2e41cb896f038e07dc1f6415196a609cc60a839f02a20bac15390811f124184808828f03321e241818c9f093e31a447e82e4854f05441398c15054e0b9617a8b06854f09cc60a839f054e455c0a887791fea4224096823b05d60d2428442a78476054414782a7160e0db42718c69211204b4172415184e630541cf83bf0e4a1e2480887772112455c843812d03320a3c11d850906da4dac6518f2502a20f82284cc6905cb165c172430384e630541cf900513fa1d9c18144e398d209cc60a839f16a61d8c3ef90870332259c24fc591093d0bee1cf80b905f61e24808877721123e3484342fba71a428c0fb82eb233a0d240cc82fa893f4edc64a446d8cce142449685dc87c31cfc641425d85e24acc11f825c8753259c64f858d0b2632541d48c828607164c64142738606320c1398593193d09ce13986db192909ce13983038606327c2c68967192a0ea629390c1093d0c0e55286a1133d0b9690a8c82859717ac55242738b1e320a0f1c8cf0d2104861658a30823f15fca0340ad89de1c32054c6231369003610980e28017008c0058357001a1a7c55240a381464ada006c97f05420c44005827307521ae41a9945f001a197c323869b1c46152416e8c4c801b0ea41c6897f05420c4400582730d720d4c09081e318b251e41ab86d5033a0f841f1800d0ca21a6c711846d0a96015c05481c926660b1c05640a9a82e362443f400d871a25fc1508311001609cc0f18c590daa0f8c0ce83a90d720d4ca2f947906ae003434d8e2308da194c2a5805709c619d405683051e32047c05440ada2320164054c49103b602a2006c3a9071a25fc1508311001609cc35c8c5928f2176c2298c4d0b5e07fa005c31107524c1c4bf831128f2514c89a83a9071a002c05683030d9e1b2434f91b3117a0944348855f05ca003408684ce8607514c2f080ad001625fc150838d060609442af865f000a449c33986b704a2157c188869b28f244d44bf838d0c2217f43a18fa70582084c27145fd84a2157c1f184e3a66602d408f84d08607514c3ad40ad86ae517c00585e10d6e0c4489a80ad0d961b24373869b0606047c0db84d124b5101e0a084e2860702b489a83110bc21b2400586cb236625fc1509479071a068c3488213039202ac23640ad8752514c05686eb042e438c18140ad871a0ea489a9453117a002c2f0831128f202b432f800512060b940588029099d02b6a2f85e10622388c626400ba8be25fc188947928a644d41d4838d0c92002c18180ad0daa22f435080e3123e1bac62640ada26a0c442f0897f28f2002c327945f0346218471186e71899028e3fd8b11249e2aca005c97f0c92517c2f086b705420c44a3c83a9071a0d5c06b80a30d921a6c20393ad00160c8405682130392017402b85fd06f9028e4bf913507520e3436a86a101ae0e340d382e50426003408681c9206a4e4405148bda1963cea3fdcaa116222c0a2e6c1f30a0d12f6a0c93f2836b468c2d181b5097a1732194c6ab06524dec80346e186160e84993468585de08fc8d345f581da49ea2e0c243066114f617b91a6891f1c9c52d82f115a912266258bed073e2eca105c24d049600d20bac35d0d660d9a083c20b272d0416082828d050a3cb2082cda105063632009c0130fa5013e61c81fb17d1004e0b2911903ee004c359804f228a3c64360404f80260d5c359869d02ca44640fb80d1020a041c0ba86c10d961b343718f19060a3ec402785f50b82123c29e8fd305aa12240fd81c11e42170c791448988f23c8433e8f14860b07240e2811b282d07061828a19163e08fc56a41758d661b0488c86cd1e3207147d8811b0912463ca0b401382ca44640fb817522fa0d74372801282eb07dc0b281751d0a07020bac17502ce05bc73841759caa05d4752452195d6469459d44238d424304461415d884606b4253865f118205745b380c3138e1a242d3850b1239108e2908b970b26108c5c34521a41a129c4a780b1016a1484460852d270e127c2f088f086c306b40a3433185ee1c920dfc685117a06fa0aec3bb02ba2e845af833106c216640eb4361939e2c4c18693830dc20a3c3f087770ff62b4a198cb5f17420eec0ae83b316fe0cc42d18595172d0cc65bf83310b2e2e1a198cb13077618e40cc8ad30ef21ddc7fa8789276a280c4e18e8506c242541984a0383ee4e320d6c3910cbe129c9098d95035a1a2c34a8fbd123927b691f915a93ab10942ed8f790cc6087c4878dba8f9351ec3e449c7872a1b9c90d850f16ea47dc4e349cf8cd219ac1f98b9e8847108c5ba842f138f18d45ce463da516459464d8c3d0c7a2a6a4d0c4550d6a080a1d8c0d507611fce17882f713411a063f98680938b28bc51f485385de214a489c91325190fbe5298a6d07de29c2257c407095d19d627886748acf159c4d4472785ee0bd4507422f930a0bd44c54205806202e411782048beb10a439385f480cf083403393c1006a093429c49bd886a17f223dc47b185526ee253875a867f0cfc36e499f8cba030a2efc425085214c209bc1370bbe4a6249dc93b07a5261e2ed814c9303244417a81de852713cc1494947988a166c618487f9536164c54445118a22496a3eac87f0b1a2a02310cbff0b263032120c5eb08f2164c3ea82410c411f5622782430f0918861228a1e8ad3178434880e30faa188221bc947130a) (ReplayFast.packedGroup 6 0x4941ac820d05761d6c69f922d00be395c9df8905064207dc3348399070e1bca111c123122200741cf92a1166d077e0d4801d054a051c111814b05c218dc0ef42238352007415281470246088c1a3875f073e0bd41df87890f0e1ddc7cf8f8501be1adc1cf87ed0bc219a402592c3051e0daa111c34f003a0bbc0d482a51376088c31b87450e4a1e6a1c3c68325850d3e00e812303520a944dd86370ad50c9e3c48f0a849b08fc7a041b9a24e253c05081b9101236020d4c01d0e1e06a411f8530835314c400e81230f321c3c1778c4d0352148c12084a50e4a315a120c391062206ac196838907320a3c42941a9803a048c3cc870f05de3134959937d22a61da425283990eb20e440d5933b070d04ce35683a10cd64b0a091c123035204ca111c01d054a090423c85930a41048e09980230246088c00e82a5028e093436586c9094e1ad4206424d826618cc1118123072a47dc3a08745049a19a41f9422384460d3c099424d8246051c16081de8447190409941e1961e164c586413382460e540f0824d04464c340a38132849b048c0f0801d054a0da4126930d05c3129c05f89ed02a509361ca82238cba24ca0f0c1e1268610542b041e1872a0784499843883c3197c24f414b9496164c523412996b2164c5ad41238faa048c3208c8a8247105462640678c6e118a00ec3dd0246322c00e81e10296019c1ef4123803a07840a580b90cce019c1ca84a7017e253c01f88a3024613c411186d50252012c170824c844702e44a780670d12012c11182e1853a3d52126c667094e00fc05c834905c20f9427588f882531a5c34785e90c9a183c1b641238172253c05f84a7029a117c34a86970d121a3c90881290c1e048a0efc8051789052e1ee81e103be09340a3832702961e8c319873d128a261c33482c082970f74011824c8293052c1148148881b178429684b287bb0f740f0801d0dca1a741ca91150e7a18dc22743dd83c2103400e41e1803a07841ca83dd0dca250424f856087bb4c340d4c6410e1d007600e83dd0351071e0e3828f209d0c0e0d5829f06050f761ee930d02164d0c1ee84398c6e21fa1b9d0890ec61f7c186839706da0d2414782eb06e63cfc0cc81f7233910961cd82a687db11a49ce803487bb0f743cc810b0c6615aa1eec3dd189a042c1efc63308c50f7601183dd0a460f7c2b08d3f004e14c411d84a5229a4df4387839b0ec60a0c37f43df87ba18ec38743dd8046042c31981470e821d142da87f717a21f843bb880c849b2bbc2c98afe845b1f840fb8248803b00740d4cacf07da1e1422781e1028e0c9c0d4823b04821cf433192d507ba0cf44a241a983c2051c1938331128902fe0d48535242100761f680bf114602e448a810b1ac223a400e803500be253a00ec0bf0216228c48a88e9049a1a7400e822d0af61d0431b876085f71acc941424d817e245419288a305f609340cf810b072e08ec4748d610872109401a818300ae06640fb836f0ef23fd41ef856b0ebe1dac58e442591460c9417d824d047610e4085822911fa0bac25a84250ad512d69be8a230c6e2d1a21cc77f10062f5c29e8a4a85f7042c1cb81ab233a1d7448988e903061542126c593064a1f641268553069a0a9c5e4424d8b26093417d877f1006291c121853c85f7164c12682fb084b18dc3af42fb8b26093419287d9054e4cc2126c10b072e15ac3a28bc505f62cea125cb630b262d9210ccb890b262e6205fc70f093e15843328219129618bc05f42198496148c24f85612782086462b88a30e1e10e4212850d049a0ffc297443998ae092c291870f087210969c28599084910e6125849f0ac24f0410c88a30a1a12d4126c24d087112d634986990d3a0fec9b893928497127c2b082191146009c252824b0d321a5c18a824d283614c49e0858b0b120664a22823b1df20a3c8ad424d8cca0e5c059824d096d092e34e86b3278208643328397096a06a4125886f016612de0ed82d500ba1d42125c24b049a21ba25ac6b3072e1a7469f824b0306176c23544a5894a1d1c5dc44a58b261e0224fc6370e1d10969c0879883cf079c08443ed83be313408584630c6e1f521f0c72d0e550f7657e859315d90ea605a843309a10c9e5618593158d0b0635583a30dba1f843bb9433100241f2109c23b1a7d081617a91a6824f05cc413411b83be118c4888b370e5246f463a410b821625bc1cb919d0236026c0938538825300fc2758582824f042c4b78397233a046c04d820d0415042e34f810b0bb6049c08e806702520e5c7539126824f049c2ed8e2128da082c4928034824f107c252410b8252009c09382050215049e1cb81290d3e449c03381270dd104a6a36869f072e449c05c86650b9624e427c4127872e02e40e3946d0d3e176c1608129024e3aa2085c0671f1e042c018801f083e101494484b6821700fc08582128583019c105875c842700fc75884250a3d019e34f80b9072e176c893946d2532511403382c1277e084c10380e3094224e433a8dba858351b42ed80b9072e199434f9299288a019c9df83dd0426081c47e81e3123e0b049ba4067841e019a181c3271b2105460a883a885cb0a844b1415182a22f741818c6907c2320c2c782e487c34a2c8b28010860705445ee859105cb4d7c64a415182a232a2153c2a7025a42243b190110fbe1e2425a9156854f)) (q (ReplayFast.packedGroup 6 0x96c2ed865d028a07dc0b781eb05e626341d89274831f087400b818f14c6220c2ca8a68831f1edc085837d0fce26ec1bb818e849b163c53242338426469a10ec5eb0f6d0806844823b025a071a0f5c023057634fc2f8823b0be607ac5388a310d4e4dd43348765143507ae53687db1e5d06764d189d1049a263209bcbed05ea2b72027c0171462013c1008137082a067209bca3116ee013c1008b6102162adc11f833116ae176c454813716d64a540f586c284032da42cb876716d5013e518804f033b19045ba404f809e1054518804f033a2ddc5b0835d09c22dcc95692bf14a106763718b6f0b264a2c5b5404f96d2236c3764017802e2dc40278be906ae0ea200bc04f17d20c941158c430dca06742cc8017043a005c0ce8599164e31146b98639175e06641d180ed040108764a3821d1871005e00e804f17d2005c0cec22b1886013c5f48b27188a0e541b58c39042e08cc0ce8baf074624d409f419da6ba1b9434e819d26e60982119c36b1872013c5f48217164e3114614833707320e8c5d78a6b04662b6412e858f014230c40d594268467013c5f4822b18861b9434e82170dd608cc3df433798520dac61c804f17d2085c1ca8b27188a401c3f0901104922ebc76e92a9066d0dae1928b27188a16cc1c38baf027e1f84808836b16b90f6e90a801c870f013c5f4822b18861b9434e93fb0c3d013e53583db18720e1c5b8804f188a4e042cc91e9128d0f6e59383870456310c371869d188a2dc41d0804f061629ac4ec88b515b1013e5d783db003a0eec6228767164e277c02785f487b7236c1be43a98046310a1c3c3870046236c621438787760e1c1888c39123200742c685950d4230c460f81ab0a4e242c1c893fb1d4e4304251838924be15c21c3cc39164e311448c8baf073e00742c685951862307c29382a7069b430405f87d107a50d1e203801c861f19a40f042e9944618dc5a382e91692190c08d8b2485d30ba43198b4685d30aec2ef92ee84df1b34137422f833208020dac7f3045d01b60368a528247292c091830f1496048c174419f949606d40cf8bd0836b0d1c1a6811b17a9067e091863b17aa06d4970819e8247008c5ea8347070e048c5e843878c6e292a1b5c0ed00390d363208a4a868f292c3218bac861f2f440cfcb5b174e067c1ed8b1685d32d6c5d382f717ae34fc11d91a7162d06d63118bd2818303040da821705d10306060830f05d3081c10782e8861f03044198767061e07c4459430f8e5e1a842d8918f0a4a48544d088150e750ba635085b10f06463c292921513422054397873a836b20cc350918f0a4a48543b387131342017409c816105861ea2054c0a905d226e2054c6b1036a14943fc80a9136a01e44d5830f0c5a26da187c6a11f9a17643608fef0dca10d4210860706b90ba631989b5068e06d64d781b50b2e26b20dac2e90d3a26bc00e858f0dc606d44d842e989620c3c4dc40a98bd60ba44d99357015226da174c34d06d60ba44d9436b8b2a463c4d6842f0f4a18d44da42e98c6626e437182e8869f253c29391cf036e48421a6c58d13610d1e31f938b13550c3e4d6863f0c5618cc4d589b71ef226d2179d1c30bed09fe13f8d3485c3406c8598d5c85930eac95142c18d724eca148c69f21e509c65558a151402091451c424b88962a8c582823f16a109060518cf082a710dc0a94227914e1ce20f5c433083e0e440a381ab0aa213541088ff30712436c0f5850684471a449f642198dce19c2106d20d0039071e1cb80b9038e0db20f0c3a12585077e534856514c906a63b3801c82a7269c4da823f132d053e0a58aa506fa2594011835f0046094418086410c6628e42478f13029e265c13385470a41053e31986410e2e094478987670a42163c2cb8a8f241a29e20a5c14b109628420a5c30108ce09440518aa506fa3c4c1b3835f12ca052c0a98aa11826329c198876717b2053c424415388ce18dc52f8aa90e4a293c3b388490b1e165c54981ad14f9053e2c782411921052e00e85a10a2105267468d7f02da3b6a092d3a71ddd048e358849b0039046e358849b01bf236c00e40738bc617da033c8c9120d01961138270803b06a432f8067024600741528065028e244463a83a10d5601cc231898102660efc96186450f1219a42f087d50eaa238c32a407380ce06a400e82a500ca051c63a86ab024624441d080190cbe1a7c2ed898102664b0c322866912960b249f982370866173a032c1a90cbe019c00e82a500ca01cc25380bf1146037c0948745075205240a940df824a01ce0328067024600744888c7507c2118c1cd86ab0faa0bbca16806b258501960918067064a007415285eb01be244463a83e107361aac187807328660d1404a829120022cdc08d82450de60bcc99590bf0fba16e4274857900ca033a039c1231222019c00e87770f1201cc3ea4129894e197c1d182c10cd2136c32b8599051e401c850943281bf037c092c0670352048c00e88030296053c03992ab0fed037e03381a90246007406f834d05ea0e6c841880c81bf019c0d482c10cd219ac26d83f3024a16649c080de80cf019c0f080670352007439481470252077c3b092a1073e08620efc0670246092a092c1230c41019e0ef8c7500ce008c64540678faa088c1f080670faa007459b823f03520e44a3b812312220bbc15285db07b2) (ReplayFast.packedGroup 6 0x22e4092c58d12b1043e9058d86813b22e44b4809d06c2026a04ec09d12ea2264048809511c2361c3bd87591b02021c439409d92d20274085809a813b2264439884d0126024404a823f04ba22fca2f8ef911c1026e2ca8936811b22e44b44087801e007203bcf9b27ce1e4c3a540758cbe132c26980b5070d01062f5814e805b027404f80db12a500ae2ca89e8801f14942a083e306820df4033802d07c61d9c0078341072e14944b880410a7e198409c808d00561db49e0822480570d9403b8087033600ac2b98daf00ea2712043c3b306ca369c7b580870bf205e40bd8eee80ef0ecc1b293a71b4e3dac03b8087890a067203bc3b3274e3dac6d385f902f205ec092402d8a4a14fc09c8341072e003c4b8876707c6019c0438393057a00b42a682a922620eac494908f1e8500b6292853f0ece25c40208139005a10841fc91810d261ad43eb82850aba13bc03b4087872e006415483f923021a4c49890c7262101067ed808701f60712007c76700ce1494350809b1d0a48540a08139036e003c358918f0ab60fe4020803504fa1b2c08740778f960982007c76700ce01dc1b1800e80ef485409c809b028201bc33081b10ece019c74286a1231e05ac139829f053a0c6c01a83a900ee4d1c3dd42738ece019c7429215036205ac44b813901360504037866107c6149432c852b0aae174ca1f85ab0761003e90a81390136050403786a10cc206dc3b380671d0a1494139865908621ebc1bc800f0d6a3f4c09042738d420e5c8f286e9242a06c41f1806720fe0f9c15c8d3f06f9098600b822b0c4609ca020c39700820f8c4a0826082e33a7c6d681711ee90f8e03387670a760d041f0d18f08522a921efd0b705a904961d9812486831d9c033831591720c4e358835d0d890b4e01986610bd20a741b542a9806a15447f1410fa4ba10c2033c52500ce0c4c18a92150552043c04f858b006a1004a1e928882c307ec379410f80ce1a5c1898315242a0aa41d483110cc21ae41cb85250ca6196404e8035231e115c1fc8419287607fc49e855b09fa058422c80af0762145c08782d306820f7600b83c98c6e004a087c6610d2e194c32c84590572043a1d8c5a30ad9043e27e8517211606c47d8810e875319841c38659013a00d420e8eb0870f027c48b436b8caa0f2432c42d3a50e21e40434067a42a04e435c8e230bb619841cb85250d42019c169943500e10cf666b86d486771ad4240433786c206ac3e242858aea0e1213fc27f1a660a1470b427f851609fa0c3d119030e0c1212bd3e304ad0bce01b865a8503220c00e425b89da0faa12bcfb10a8909366338591192105d637186c102ea3f22117c22f03fa272a117c1b5043a190c08d819c843b273432081b484073fd4109914c833b06d40ce864113c506760ce86e5036a18bc88b89e0833b2744054819d061627941d081b505ee27644d1866107421aac09981e1077e278433487890bc24fb432a87770eea27220cec203043a02a40ce83911391080e10e89bf0d6602a40ce89c9062206d431b8017040619742ed869d25aa0bcc3ad90b30b02276c7ff858d13b906760ce89e4843b06d44f286610152274411780170b8208741c789c8845f2794117823b0662009c4e4422f8cc24b5401389e1067a272210ec9d1015217044e48fff13ba16542c689d7028e276a101c62f13c107f631b81b4837f0e8c97941b98b6600720dac99d037207ac34e87f1036a1b2c37189950b2a16344c789930a4e22541a780bf094e430420e87c312fa45fc1f686af24b906d60f581fd0d5e06d44c7859525b626520dac1fd037e06e432f8203132a06e40f5869d0152077c12b80c327f6054c4c581b50e4a2622101c1eb0fe216344c98257082a246c293842306b907f60ef89970c4626620dfc1b9202e07aa0dcc1df03d6007437189910b2e263c34e858f13263ebc0a989850152265c9fd8989061a0c743b487630f721d647cf87df0cbe10540dc898b08160e7c0df85ee83d7266c41e81df832a077c0f588db133507ae9c5863f0025077e4c881df0b2e263a0efc195132248342c78992832b00744ca928b0b2a263a0c8c1d103f9056e1ac815a826b0e4409a418f87220a020a2c5e50e45001e339800682431ad40c841038a261fa203bc78300ed0336350888c811b17842084013811a294c0668013073201b4358869d105a29c41cf8a4307220cb41888a67070609348c785250a820504264925d0ae10336009808d0242294a046c06d032a29a42ca841514c5004e0ca801303522632009c19514d201b450d882d0026023453285250a820d5c0968a53264e07ec1868a430f4e0fba009ca1b02ca004c53880cd14ca04c42c78a6723d2479c1178a42819b06545348a1b14620c2c03686b10a4a15640a28e851156479c0c7408d832a0332009c01303e651cc036401382ca065403681eb27c63ec404680130a8a040c0ef8ef683d707ac0b2806d0d6217e4340835d07c61b020f5c165032a01b43588a1b0a92153c101854114ca077c19d419591b601b20c7c59b14cd01b6537806d047605be69f822a80db286c537802314624534881876320221dbc3c48a6f0046063c529812103d6290c5378a310d4e063c1af8a53259e0efc1e0814505d607dc0b7898d032a1b1c22d806c83d729bc51886a7031e0d7c529836907364f9c11592cf0782)))) (q (q (q (ReplayFast.packedGroup 6 0xd6435981230d3a025c048808b08ee0dfc0d88e411c220ef41808e34811704b40498097036e4c8485891191d86358c75b811d050e176c0f240258126025c0488ec9036e38fa004c0c900020a840478651068e480a000c0c90622056c1c880bd0012024404a83890706066c19a8001036e06c42378df51c160a6471882691c5d0006064839106220e0c14e815b03360d6434e808f01220254012901b04a219742ed93f322b60dac27b93fb07b21cc4137808b016238947178d37000205dc1ed402581920e44188838303360ccc1c481a70d661a74047802500de08e400e402581920e441888383053a056c0cd833506660d6488883890d660c9434e8009018a024404a80ab000237d470c80b5021250547128d3702d2009205ac46f0122000404a93331c1612bc0b384f727e6054a055c3590d660c9405e80c7011e025c04a81b3223202d402c80ab03b6038c2b4844102e6399c7728f291b36049c78741739f7e13dc6d8809508f2202c6bd8ed702e639820cdc31107220e2404880950726389a0adc0c903560a741b083910d3a066c3598311065a056c1c483af06660d6415092e70f82079c110883f0b2a20c2110c0911b1242c413f41e78722505419b41e58122025440e881f1eba210a0cdc0c9011e00740c7c1ab0c060e44293818f12e20884223415b86220e440478093012e02444a181ab075e3b246fe838909561414150865100aa11aa091c8fb0192048c2c688f6824723ec1b082bc8193056c09180c9053a024c04a819b03ca0d640f39225073e1ddc3c483bf271a0894177886703f61fd2112c83f200a1fba0f3c093012a0adc43b41e58126025c76490a91ed20e7c12e419b82461acc064829d012e02540cf885b03360e640f28f471f52079c1a541e5812202541ac822f10fa20940fd82ef047e0abc852419b8126025c1128ecd1d920ed40f2835903363ad2112d0a9012e02447208f6903660d6477a819b83f608ba091c0c9053a025c04883b30246066c42d88e711420e8472082f521623d420cdc29d0192048c0498091012a066c43b88c5073608941b7419b853a0324091809301220254912877b0eb209848ec819a84c316640498095244a1dec3ac922310ce16348d688628247024c463890d11f622941d1907d0efa1f942c69007276223da064c093019216641a1812304c2231c452907d214204fa130c29d019216641a1812303360e04130419b81260254139885a82470d0c0648599053a024c0ad812310b62154a35810f03ee04b41b8415b853a21744638093012a0e1a091c343012602540ad8123244a1ddc193883e82b70d0c14e815b1f52066c3c4838105ea0efc1e283990ffa0bec0f3c2350545066e04880950eaa47620adc29d05fe0a74049809502b621741c388c682b703241bc829d012602541d8815b10b6066c1d988a107423af20cdc093012a3aec1ac822f104a07ec1778eb303ce3ae20adc093012a0e7c9e28ebc81930a741d4829d04ba025406483410336024471881b31dce056c46381fb0ffa0f941d988a107423d321f2c3591e950e1e4408ef9047e20a20adc095068203240cd80911c6206dc73481b3070e4854479815b076622941d18f4c82b7056c44081310ffd0e1e14e83410336024404a80c91c6206dc0d98ee706e20e061cf83e486e3024c04a886710ba216c43b81fb0dbe1fd4355815b10b10d0614e834107020dc40cf859b11a2165425388ca86e30a741d4829d06820e04049809506e21ddc3c4838687cb024c04a83710ef61d6404891d8870f166c2dc8595078223b425388f68703024c0488095121a21dc473822506e10d06064819b06861b5c1c9829d0db20ea42cd838707020d0442e839f10b50e1e1d083a3118d0e06452839f11410d0614e83a906820e04414839f10490e0604880950702231c468822f05de06940fd8e250212382a1c0c093012a3284520888086870a7417fc87711ce024c04a82b7913a2904428425d81220254486887711ce097444e40c983360a7432782b705fe0ea41c081b3216203241a184490b863e521c0c29d0c9e0adc17f80911c9a391c33d83011c710bfe15b864f058e0244726829d05fe19e471c42b78ca20a743278fa903360adc1c0829d075206941f284410cd60e1a1f2c6af0c310e0622286510d3a1ac41c043db8fea0bd43ff42b7853a193c0cd83a907b606cc16382b70b7e16f47c943db853a0ea4327809107b639242dd8e4a87b7066c048829d0752193c1ed859f1c290f6e32780910b7a392a15bcefd0b763bfa0cdc2b70c9e0a7404980910336381476982c71d9e42c433d8ec683370a740cd82ff058e024c0488e070cf237ea0cdc29d012602440cd8e011da242c433c8ec487630a741d4419b856e194414e83a90b7e140c1d8819b121a23b42cd814d11ed0ec642f8877029a166c431419b812202540cd42b78126025415b8ec1058e3afc14e85b70753024c048809511f625b40918867044a48921c9c1b707b50e1e2c6895c8683024404a83591c4d0c6e4638d8711010af62ca88ec853b0d0400e4223815e02cc05c83030346069c14f822305a61ec213ec1bb26b509ce42c86ab0dbd098646388a111ce2ce4412425d9b0e08963bd875923b1066e8ec93490e39023645c808d109905ae6c091f90ead023604688830c6e25d204ed3790d1a4732046c08d013a) (ReplayFast.packedGroup 6 0x1b20adc317097d055656482f51751054e859836a827b18040de410383ba040a093ca3d1452297c3ee8aa8809f013c585412387220c8206fc12317c6037c31f8c00824b176425e861882470494600811b024504963208a5482472ff409186331801048e0918bff26ae0072091c62317f903ce0e882db03221cdc079400182620002087c6a11fa644fc12985428003000481c40cf8002033a081c001206103ce00090fa81d700043d040c980023f82063c67d1a2503161df8bec817b090c00940b7a89a054205acad1263a2bca054c1c70dea185a04ec5db057612742148c7281374c5c5058ad0812b027464b809b186e025408d8c92813b190454a409b8c862a5204bc3911ffd025631b8a948127203c0ea82ab1e2502461d08aa2811b18bc549404b872a0eac0d182c9038607149fe924b28e100ae3558ea2804b009443489fb0cba00aa012c02513d1012632f8048804b197c01289d3102e023435080c313f216344fb8049894e45941a780bf0a4e012420e87c312ae0d441f682350095023601289d3072a197c40b89ef003a163c37389f71f5a3fc40d691ff0e36055402588ef0206038a015c02513a616542cb89f9043227ba012c02526de00ac11789ff01520e7c15389a92542266a015c02513ee00ac2c789ee805700ac94589fa805700944fb802b0b1a27e2015c00f135217ac2b380a9102e27fc10289c305ca0c4432f8391102e44441c4850b034e492449d402593fe009410e935f13f2009410e814700550096012899a80c308b49ac4025873e02a418689d91352009415389e8804b02a41cf830d13b226a419892ad0b8208ec0a889fb0b2e0f444f784290c860672000c0010046009405e8850804b02340498025012a024405e80610fc23e4433483f5103902560488001011a024c012862b088218cc03087e110d64fb48ba8978812300040468093004a18cc3c482f526a625e40468093012202548ec8757017a080c40f4093817a208a030c00100c2024c3208824812700943b88001011a025446286a727ce50b4141885080c301840498095011a00043528ca1004a023e3c4838a80c3009404688a10fc23e443c4867926a500960008023013608ec047809d025603ac04b80b50166031404683bb06060b4c175838f053e009433487eb0d2e018429588ad03c2253205ac08d077602da04ec09b04761ddc0008d3f0139026e80880b50136031c007808e818f22248a688ac818b023c00086a7001e22b205ac08f011a0eec05a8303018a1ddc2cb80c6818b023c08580f2816b163c29b9011000202d48a680231161025e29b808f011a0eec00080c9018a025c01180b68193163c0478777011a0eec2cb80c8811f043c3aa8001011e18cc435410f8eaa023404880951a7e08ec8ec9011000221548a6802310b1042632f84a1121e194a079c0f30eee000404ec633013903264938303018f232c6c38886818b02341dd84a70692462c01f408fa4460232012c08d0776198414f870b06060092046c0010136023435386a511890236000808d0c66023c04980950c821afc421881f0c7e34fc34f865d002608ec9c58ef9106e20942b1838d10e220fa04ec8911b0e235a04bc777016a02746c38096813b1ddc4668d870169025e2c788d0811f023404d87cf018a000431987cd1f3e1ddc0478097117625e435380c911ae0a7c06383990c62027405c89610b2a24ba063c6dd1d5a031a064c093012a0dd2063c669289e110204bc0c50f9a3e7c0638669012e21ec44e81bf004e21f204bc0010c66031415287cf1aea1ddc6c38027012d031e2ed80010c66031415287cf1aea1ddc0638093012a21ec44e83f506ea21f2063c7cf0eee361c8e98096818b000431980c510d6216469f87cf202208ec8a68854818b031400086330f9e1ddc3aa8091012a361c15982b505e208ec06380c902120d8441241098eaa025404882b504761ddc6c380010c66404469f83951176235c4978ffd0356165409681c3042e2582064cd3f12a1031e2c785910b1a031c69f892e818f34fc46b893f12c20e3437388ae818b207c05ec641000102d6444858f1115026e0118000812f1a7c08580c3119616540cf408d8002008c44088a50122025404b885d011a23fc101875704260ad204bc8a5012e23fc1018779004e0c6a04bc63300010236048809502d5009686d88128003000401289590b2224dc2c78949251645944908974804b026c3ac878d0ea61f7c04680011212025c4398025012602544c1922511c20bd40d689370b2e252489281cc8137000404b8873011a488c4844097811a025c18180010136256204bc001011a242404b809111c2026c4ac8983073e02d449b80b9094e39048548476816b000400785971291026e000858f001e2522012c00112d204940468001004a21cc04d830311c102ae09e801c813702340008909113200944398969012602546c3810f1df21ddc096823b0f12185c04d4025800225a409280010126025444c802511c23be411f884c804b00044b481470135000604688db0002048c14e802512da219c45b82e907420c2c4ec883e804b0a74091815b0002163443188b11116009418589d91071022e17a8132804b22c41d0895c801304c43704001803a4854064800105420c44359869d011e0024203814112e5002614e80c900020a8400480250f82)) (q (ReplayFast.packedGroup 6 0x70c49581ed01c5010e01086d10d42021201ec04f0d92174201dc04f0052340406380bd031201b4272403983f203aa010d455019a1a7c34e8aa5005200e465a80211a0e120c00985ff0cee342c3098d030926120c014803d19de09b426c90f4807317fc01080390cf219f469586131a3a11c40098493007600f602f90fe80770a3401494630d3e1b4434e86cf19f200f447a8d2326ce334416a82ad113e028a01cc0210cfa3302010c0bd0042515c24a4021807200ec0108d2480774d9c25d80d2804302f401c8cc3005234240658cfb007a121c0108d1e807302f4243802902b2016401c806901de052c6724039819600e405e84870d3e1a8402188d500b2056422e8189007600f40af80210dfa1cdc66d81010d424e440dd816519d2065c9fb8d17015a348201dc0f10202018c243845d03121a8467a84df004200ec66993910376059467182e301e61bf46798737015a4fdc67e403980b2056406580bd090e039c034807d19ea331c01c802080fb117401e815f0df21c14010903b1999008634f869d01d20082034c0cb00521a7c34e8d0319de0a2c01e80e911e9010e02c8159019602f4243845d005212c426280e70086340c677828b00f9010e073828d008633d4663803900d1010e01e815f0dee1be43c887050086333426f83f7093101660ac80bd08ba032c0148059096212ec2628cf71a0a04dc667405982b2032c05e848708ba0624014869f0d420584080936700b2346c67b8d05087e00f40af83f10dee1bf43ca87370222349c278851d01c616cc27c81cb1cb233aa0b0c159019602f422e80e70052034c67b8d05199e0a248cd90ad2075034e34f86d10d420fec06941598d3e1b443508159197e0fec9b384bb01a7034c3a484b90b3e07220acc161005232d40658cb3051202f4243815903121b240b38101223a147407182a50b6613e465885d1030207cc65c4167817a121c65e80cb196600a465a845d0d3e1a74655903b0e0e4194074942282c302f42438cbd07ee137c0658cb3005232d425884c51956010c38187910931057e14393f082b31a1c34584ef0aa9052e01480f101ce06ec24b8cd4826f0a1c16b804281cf00a407880e71991032e065869f0d3a2a949b180bc824b18140a840e98bfe2a92069c69f0d420fec25d843e8197017c014869f0da21a84367825111d246dc21f84c507bd021688c8304808b008c1b1402980520334a2a40298d3a0214014833928aa1a7c345871306f900a6a2a8085008a1a7c34486d10d921a7435086cf0d16062401180d305fa25941be884908aa4c14a1d802502620cf481a83ad019600a401f81870e65034e34f869d04a20902042c04528ce021486590df29520214a2a869f0d3a0df48cf930a810b0114a2a86d10d3a1a8417e80bd01a602141b181871a2902163458713030a0212069c0bd008a0bf4a3386a101a60384304801c81a702f4069804505fa519ca2a86d10d921a7434585a902b20d8c0128cb7040e0fa4673918902da337a069c04528aa034c2af80cd28320db2069d455203e033634f86890d3a201c1be4045808a033436786d10f3a426c36486a1212e007442080bc819b426c34e835f0d3e094467881c104e20edc12583a11a19011684b94550d3e1a740a7918b221a4414152837d0bfe1a74350868b08ba1154a1d83671e06332c6738d131a22136402281f5089a343c66f879702be1c149c880e9291502f634e869f06f901b636490f72679013e350801c802f028c66940138296004c027801d02ce2ca4036869d0a4a0a5444289630c29004e027816700da004c00b835717d5005e069806d0d3a013c00b8295003a004c47580bd0b2a258c5f040178a4a0072009c1670026005c5d880bd0b2a30840a384cc802f02f400e804f026e0f7496a85d91296017c1bb93cf019a165431240138026049411d801d009e059c09b8243047e005c96a806715b50496009908120221e2405e801d05ee0cc41e2819d276a163404a40bd809e059c61d801d026e0f2400b894b0bb210bc21a8421183a033430d40a9825a02a2027c0d3009e2f9c05e80df024a005c945859517c1049602780bd01be2c6c5b08be717de05845d181250dde1d8c8a7800f1599058602780bd01be23ac5f3818f024b16345f240bd89ae013e0278b2d16ee30fc0b080bd229a404400e858d0f12025429391dd033a40141cc84fb07a902f60278b2d024a02f400b4161809e30fc2ca8c24824b013c61f81610bb200742ca92991849013e027816100261aac03686af05ee07843348637024a005a027c3c9009d05860b38c4916e630ec0b5801701a62fac00e800f0742059c56d858d1866149c59491dd061609140b0819c82d7059c00e928b0835018633586a900c105a617a93e082cf18bc009414b91b601b209bc3c90cba005a030c39f00c23e12069c8b900d9031605780b312be0c44398920508c2069c037406d80da1904595814b018a003c23d40c58296308c062812d0b2211ec90f8c34818b05a409b8add0296308c98083230b221da48088c350eb21e2415880c509120a3c1cc80d28297059c5d9816902960c0c0a58c350b1e003c615414b82d605a40a5416b82ce2ecc0b492bf0dd24d7c61a858f251630aa0b3cc4b02d22fb41cf82a702ce2b720b4c169187a248c2c68595003a30d40248c2282d3220c1be4167a542) (ReplayFast.packedGroup 6 0x20ac15380e881db4d7c07640e9960601246098b4f073e0c344ec8aa0809301241dd80e881e70194043404999364d044bb804926a103a660986e7072a03cc0608c670b66165c07440f398261b9c1ca80c1049903c69a88c670b22165c00480e981d231fa076cc9b26a20d8492840e7801e039a075c59118cd03a664d8ca70a4e487ca1b812d169e03a43b1908917b20e440d5890b02b614aa074cb4f0fbe4d7c9db85a317b2066416e8ad31825039e2c78c7e814f029c248801281a70e5c9df407b8402420202dc07b085234fc32e85db23e6406c02d8152802f005c91840cf802e130a066c0171185032e00b812080e3005c03840c7802e1ef2061c017078d030600b9126817b005c23940b7802e457205ac017088502b600b826a8153005c303409d802e047204dc0170529025e00b8fd2812b005c7de408d802e1b52044c0170d35021600b86b9273e1a6a041c017018501f61fa8a1680f3163c0044065802e4de2010c0210025013e232801f8cba0192004c01f1172002402780130c86295a034c6350025013e00f88b90012020c603863714ad0026004804f1686007c04680090c862882027c0090c6e2882004c07d003e01a404a807900120214311804e810b06a4004407d803e002437181a8809f0e8418581650b660b3c0278599229a1dac42792af11560ca407a81ef206e514203cc01f00120b640348637146901a6004876700d2025400e801f00120eec16780970b32026c957406980fa007c00e86e3222e28d43178b8e801301a42d9801d00120214034808901290026004807d00f201a405a83770b2a2dea004c08500d207ec0048095048a02b40dc80a9013a1c7431a878900264044191860d25c902a612290a508061e2a04ec00900d201e4042809503f609149ea81b90c4e292203cc0790c6e188c5484079810a01a42d9809500f2022400e407980fa01a42d9801f016a2e3c00e8079011718b40094069803e01a403e809d011602d45c580790dc6004c88b80b6811702740048095003e02a404586e3009e1c22045c08b191102a604a800900d202a464382130409027600e8069013902de3168b8e813b007c371807d077648e2034cc8d001209142f582a5077601a4128809b06020d7478940098012021c04e40b580fa2e32056c30b07421bca04ec017003e1ac400483bb016a2bcc4328095010a164c57392150a4a463c096805d02721b8493d8abb158a0c4403840098012027457a80a90c462bda054d357003d027600f8097802e1b8c91840098776007c0ba80850bd601f404a808715762bcc004808981da1b82042c095010a2694044807d13e6270434281de811302244f3801f036a165431489f126ae27d2044c085134a007c32f809d012e022204ec085134a07f403e89f313820c2c1d089d903290226117839f254206d2042c2a5010a279c08581fd13e502164d284b1001e279c2cb89ea80132aec57389a500122bca03ec06900fa02140438088811b046c009408995e61654570928b0039021603e808715e901f6034807d010a323c3178a8e810b01a403e8095151e08fc1988bcd06221784173801c80fb01f400980838236007a03ec643003a4a2c41740699e92007a02fc4e9019d007e03e8083003e017c51a8a571442080c3f18095046619e47c8401f803e18cc03440838046007a03ec01f0c6601a4441801f00db011400e4069951e017e320801f80be01b40348c73003e324431181510c6a14ec009405f80be002c00f807d029d01b6034876718e5017e034806d168a2f3c186806918e6316c2ca925b003e32444ad8af9048a017c0098095063a1d8c8088f9f0ede1f7c3c4808317222a4c3118f0b02a23024373821705ba4d741dc80c10a2a1c42041c6ab074604fc83e86dd022e0caa00fc01f00fb01a4036c00f18e5007e0348c5b003e140404e8012803f2be4036888318120bd404a801f179e1f2417a865d0cfe016411b82a280db01a492d401f803e004c010806912b60f34639401f8cba01a400f806d12964b5421690b280db02340a8401f8bb619748ad836b07f612a400f82e103b501a69a58c910bb61274009805f8c862a4a02cc6690cd602da028c0a906e5013e1d0876320223e7c3c492291b91011631f938b002500f6111812a80770c7c017c76320223e7c3c487150db900a6320862b00521d2c97d825f0ee619e48074029a2ae50b43be86790fca0cba010c62d0c7e054200bc69f0d3a2a9400b94490179005e01086cf0da200ec00b869f04a201448db868b00520f7c83986870ab2008401d86cf0da2005c34f825100a246dc11482d1031600a41ef907301f6232487c8089017a1a1c34684ed06a6013a00bc017007a00ec01080290d3e1b4434e86a10d9e017c0348d0919f601141448a891452028c09882cd004a5064017818d06aa016452f4069892e005a02fc017017a008424584970052342433e8d28808b33fc34486870d3a347c30e8124802f008436886a1008a061c36780290da2017c16a803d0d3e1a7400b405f808a44640104045817a00f401d802100521a7c343869d0d1606140c58cd319aa0a2455085ed28c2336201ec03b004200f40c6869d008901660148d191a120ef4676404f8042020c01d818500521b44364869d0796519c12d403d807a010e31f8012807b00f427e803b00421b44021818b0106))) (q (q (ReplayFast.packedGroup 6 0x17490a401f803e10ac21a837c803f018c0178fb70042007c69f915b1b761d6c08a823b203e0ae4334889700fd007e7db80210bb210a401782790cba34fc08a810d0476007c9ba8669010601fe1af928f024d018e024802f004206240348419090e018c02483e300d1018e2b88145018a053a017c06306fa00840c4816e804300bc010807f085200bc552407f8022018e21487ac805f008401780690c6e188c01cd16514f6165454c402f805e008401c9165085219d4031862f0116459445c82d914b6462c54b8aa3036a4c6c33581fb1dda0f8c393406398ca165464c4039804200e2017c021005e00e60e08517085e055a017c0211f72123421480910c6e188c55386230c6e22e41929165108e0edc0c4802f0cda19e43378a5d07423dbc6e487e30fca1dcc3c780dd020a0f0c01c91a70192486201cc06301de05e403f86f700720ba2082cf5309ce3df206ecdb509ce3682017c62311720c9442383b70cea00bc1748595166500be3558623061603741d087dd18da00bc12f8f7f1ef636dc11e824705da3ff40bb8e7c81bb22e45fa85951819024645c832522ca211c1db81d70cea0c948c582770122329454f83a102090246317809102790086010842903a603740e881d483af30443178a5a83ab2d343178a2483a318dc3118a2681bb2a9496d86a303a2037409688b90dc607540eb87631ff9075e31788b91f3e2a8c6c18a5a83ab30441d38ca483a3037409688b90c6e188c0e841d3804210a455292db0d66022c51d86371735022e31786231471008601088b925b6037435186b3025a074c04581c11475074e04581c103a3289c52e8aa71ffa0e8401741598b1a16440ac41cd80fa19a43358151039706e400241c9837206f203fc45d00fd004e23f8012838f121400941c18c86004a0dfc5770b6106be2bb81ae8013161400441bd8b0e00220ddc589001106e62538008836f12ac00441a5834a00220d9c4ad001106b62d280088357169c004419f8b5a00220cec5a30011066e0d58008832f14cc00441958a6a0022050c52d0011024e050809283270e3414240c591721c7a04cc0990189012e103804a8323019415f40f78d6a03da0c7c5290811032e2e280ca82df09942a3415d92ca042c0b0800f0253165c0a5402782a60ba40b7801d0b1a002403e8027025205720c6c30d061603a20c5c161048a05920c3c1110b2e03c203dd0110eee01ea000c00126a9033e00080ce80930004024405980020162093c001024d0096000802482a300040a840a38002028a0aec00102b90616000863c83070004424418180021ed20bac00108cd05ce00093a682df000444d416d80022eaa0b5c00118a9059e0008b7e82cb0004572416180022cd20afc00117ed05660008c6082ab0004590415380022c620a6c0011625052e0008b3c828f00045b3413780022e1a095c00115dd04960008afe8243000456b411d80022c2208dc00110e9045e0008c168223000463540f580022f7a078c001190903b60008bbc81d7000456540e980022d7a072c001178d02fe00088dc80fb00045aa407980022b02036c001149d01ae0008a7c80b70004559404f80022842022c0011479010e0008a8880774e1400440298a4e0022013c527069900063208000802b019c0a740018002009c1f180428003005400085b3005201140a38008802b00ec69f8029000216cc41781ab002901162c68000807700043198718805300042d9801d007618cc55180290c6600ec52680450f9e4044a214045800218cc0728767132d00ee00085b300d900a6013895525162874000402783720002011c1d7001100060118000802b0e440c18fea800318cc0008027005200541748a97146e067c54e83a304061de43f1943300d60cba014c0010c6601940144027800218cc01d8065004e2a5a01dc0010c660054014c06d152d005631986bb002a220c1158a3903b21c7c10d8a8504ce07aa00ac63311062892000c0290076000401486331076042c0138d3f047600543a789c5051e182c0228a151f1228b2022c62b009e285c02280bf037d013e352802f2299011633480e900f9000601480010077010c0278192800300a4000862b1476007c2328042802b010c8b2805a800300040228015143d00060228001002a2a2a000c2030fc61e2c1858045074208cc6e48f910076409c1e082f90c960bb427481d310320002014c6330d76289451c814f061618cc52d86a7054a0e5c55183a1005e00a418e8a4d04760a7c0754015802a01e2075c66126fd039e33384cf11ca132a060c3950181023e176839c802b007407380150462023a074c679285902fe35387e10fc61f943bb87730f1e409c03b4015803a039c00a86a701d6078431982f7031218fc0098a45017e129c213850f04c601bc01f80e881d719a433c92af0b32136c3208a4481d315f40aa830f0299023e015907d0eee023a00ac325072200640d58603002a16642d3884f0d7a07dc44740158356105c1c884f90029039e00e935f041a03a400e80e704620d12073c7770f12039a074cbc90b2e2efc31984a717b6042c4ea89ed02dd039e073859714fe1e4c5df40e795161e4c5e4403b8d4a00ea067c58f10910126024800901ce304c92886e7042e163c63f918f0baa033c07540e78092002407383bb029d01260788b4f0092304c65380ed17b2) (ReplayFast.packedGroup 6 0x4400584ff03024d741b283b302e6004c7b5400f801e0044006800b0ece068400180151106145c0c08018802b0034012801100290066012825706c605c200ac00b07660d940b98fb10bf1003e0068003002a003c36989bc802b002c00786d310ae0464039400fa31e10bc005800f0ece44ba007c00b02f603540f4800f12d50046005854707c200363b388b90626002e006800b0d72019c292874d012e093a006c00b0a4a10d48f8400b80ce002c45c800d0022224c436890112f6006442288211e822362008d2150016463c09c805d0a4a01bc35c81890fa6022404283f90add003600681890c6e01a4311816f007100367a4800b802a463c90a813902820624005841907a5002e0089215001604e4006801b036214947ce81590375004690a8139031214948b282270136004200dc189242a04e40a08525003624f41fc83d28037062490a81390092149400d822701360b2a00dd21502720504033800b0312009c00d86b90a4a043c0cf800d07a600cc1ff841907f202f405b81ff0a3206040518f1e804f0e5435c80670a4a03540f681f112d6156c8b2841d044e026c9d4401b8016485409c800d035e509c0df9215001604e4006806701ae498c2c68184801b0e54033918f074a0b7410b935d033a44740d781c4801301041b4865f0106009a001c00b0cba000600180010b1e0022001c00b000608ec2ed85f68007002c945800b006e003404180030012176c0d3802d0a4a09ec23e802e801b002c0048029001a16440af8161022208140b385db24550036945800b80ae006c0d48aa5003600dc005804b0cbe000c74281a3005a0094014800709820034058825101460d8c01a8e1b015a0dfc049404b954a002c19d804b0a7610ea025c01b003900d61f394a904a2028c0a4401b806e00d4365865f00ae002c55286fb0bc224a410b839105be096400d813b02fe09f407b81c50b3a047c09182a105e500ee0af8161031608140b340358106015a017c03505421ebc32c84f704a900a601b803b02ca013c014814f005e00f67bc81c0805f00dc1c88029023a04840ba804f02a24ab40998399005e01e201dc0370052053c32e8591001100c62cb812a805300a49ae8037023600a4373804b09ca07040274029803a00dc08d80310012197c0144031806e00f2014c391033600a44b883910336018c0ad872101f9000602180f1006e04ac1c882f100020544354866b003a020c06f92c302660e6409b802f86220e0c93482c08003010c0e0800900023de40c1400983360022001d135006e0e440ad802d011a000c06b803b009a070c02a896b000e09d40298385018602ac003913100621a3c01788110ab900c60be800702a203840328089006204e42ed94850f66114421e406580de00d403883fd0211014e00386990d261a5c01788110aa901361c8808d0076038489a83d7041e0e140b186990d261a5c01790ed0ca500ee07080d7226a00dc1c884a109e613d44b583d7041e0e140b18d52800700dc1c88009005a00340e2805500760b1c00180b101f6095420083fb014d000e1c8815b000602ec0c9831900e900ee1c88037005a003402a81c5001200ec0df80d5075607c405d8453024603dc10f403b872200b400681c300aa056c01d817d12a60dec1c880550386056c016804d0232031c10f868f0ab10136038806f0d6a087a01dc391005a00340e281c300aa00ec07f80d502b60e141f3869706320b0c065821e807700dc01680e30176064c2ba86970632154410f818f020e050a004c009013e034406c80db0032013404185d680130e44046803b0106014c0ad8063001206543d5803480130e44032806302b600dc00481bb0b9206e40e281c300aa4f4405d8297006a4db408c8135016a020401240658d2a1a5c16281ba80a706b4045403b8722023401d81b7009a06ec27e88348077018c1c8815b00ca07140e18055052e154401a83890076065408c81350b9a07cc0dd802501f6194404e805301010196374800d840e0032031c197036606ea02bc037029d00f62c68124806f0e440438065003201fc0d181a700c600f41db809908b6425c183805709ba00dc40d4063801e024423a829b00fe066c2c8858f00fe069c0d1808700ca0064031804902d611b40344091810e01fc188819b00ca02443f1870b0cd2163c07880df1f2204da048cff5010e0574184807f00ca447c01ec661003200f203fc00f00fe018c067407f80fe022e050800880ff021c03280190722022c0e28091042a01fa048c391070a1a6427c81ad0011022e0438065003202cc057808b035a06ac071408b807600240cb82a880ff021c0328019035a1c32031c063021616442c7800f02d5018e07980190722066c03189410dd206ac0d685c9038a02bc071406383360e44026803b0012027c34a84050cca0aa410584b90bf501360cd81bc805f038406b80db052500860a5812b047e010a00dc217072a4f1c373819126ba00841f580831b82131c02687bf00360294895401ba78e4d7410b8395038607b437383b90106370400d810104b222e42e3835a80434f1c9ae81010dce085c1dc8395038607b403289290aea0084287922f00360d6a010d3c726ba040437382170772146c2638082803f0084017852500fe062400f86af25b6018c066407f803e14948ee831480c7106420e8516805f)) (q (ReplayFast.packedGroup 5 0x400380170dd205741cb8009000a165c0308151073e057400787890019003e33083970eee09248ab821504120a3c0f1944e801b0e7c8018042801300140018029000205ac0b080ed02ca0e7c1cb80170dd200240fb82490f12400c0354009873e0f3c93d8199025a04c407c80248007000c002c0df00020032001c001000a000c003839f2542008a003c0e50b2e03b2002c01100030004007865f000a001c0a5800900260122003c019000a197c0078001003642048088789000e004e2c78012803700642ed865f047617da00cc005029d001e002800f01e2037c39a812a800b197c016800f000200140ae8397021602e400b80490dd2006411d90810c461d8c0a887df0bc2001c27c86f101a6179c0cc91c7051e1f1c32c88fd0152426c22240198172042c1cb865f00a2037c2c781b9007e103c28781a50035003e000800f003e05440008018803f01b401e814e801f042c02480010c6e01b2000c65f00010016001801f031a00bc00280f101be04dc00e85b3001e0e5c019802105d60be4015828f004d00ae7958f890ef21ddc02387730f124864089938c804f198489980590e010086a16813318da0a3c46f8150801f04ac0108204800b007c0c6802f02e600d401b800500f227640224005831a05cc01b8005001e1aac2cb81650076234c0b48049051e197402c4005831a05cc01b8005023a234c952858f051e01240dc915a800b1aac2c78027271a00ac00281508057163c3cf866b0fc21f8c01590110ee63ff48a19218806f051c08b86ab0b2e057c32f858f000a06e40a8866b0c4600ac02481990bb620440e4403582e600bc00f818d006a051c08b800d0d5601ec3f0879f02a2163c002403582e600bc00f80350b2e0a9c0b34035872e109400e8597022200cc0968131025e009410880f9049206643b887890fc242140159219011e372417c866d020500ce35582a521121d8c8088f9f0ede1f7c3c48f8500ed00be00f80e502da03a405f818d02e603d42c785930b2e03b401780eb00660bac17682f9069208ec379932b217e1f740e7805e806704cc63681510cd2072a017c9d900d9007e00f81530002197c00840058cbe06e42f080050cb219a4147833e804f1e243c387771f3e0dbc09f81990b320722011c0430b2e01aa00fc155029605342c7859702c2057403e81cd00b61aac0b4401b83720724031809501cd004e2ed81b90046456c2098811046a004a00cc62f00d90056373801c80270284148401182520582007c597022100362cb815e80170034005801106f9002e90a928b231e00343b3800f0022002c2f980010026007c7d883631b5a071c7ba4013801a) (ReplayFast.packedGroup 1 0xb003a236c005800100060054060400380020a0402486370045000600081870006002401880030052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29558 : (runProg 6 (evenMask 217) (s29558,get4 s29558 0) p29558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h84 h87 h90 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29558 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4002,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z782 u14 14),(R Z5058 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1698 65),Z5615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2619 52),Z6927,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z178,(R Z4263 u90 90),Z178,Z178⟩,⟨Z976,(R Z5149 u84 84),Z976,Z976⟩,⟨Z1836,(R Z5778 u127 127),Z1836,Z1836⟩,⟨(R u57 Z2939 57),Z7193,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4448,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5297 u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2042 56),(R Z6494 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩,⟨⟨Z577,(R Z4730 u127 127),Z577,Z577⟩,⟨Z1490,Z5465,Z1490,Z1490⟩,⟨Z2339,Z6799,Z2339,Z2339⟩,⟨Z3610,Z7798,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4128 u84 84) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z5080 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5658,Z1746,Z1746⟩,⟨Z2665,Z6959,Z2665,Z2665⟩⟩,⟨⟨Z247,Z4315,Z247,Z247⟩,⟨(R u117 Z1067 117),(R Z5181 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R Z5852 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7253 u28 28) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4507,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5350 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2082 u120 120),Z6642,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3424,Z7534,Z3424,Z3424⟩⟩,⟨⟨Z625,Z4771,Z625,Z625⟩,⟨Z1560,(R Z5508 u127 127),Z1560,Z1560⟩,⟨(R Z2427 u43 43),Z6830,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z877,(R Z5102 u84 84),Z877,Z877⟩,⟨Z1764,Z5693,Z1764,Z1764⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7003,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4364,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1113,Z5220,Z1113,Z1113⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨(R (R Z3118 u108 108) u116 116),Z7340,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z484 78),Z4568,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1381,(R Z5390 u90 90),Z1381,Z1381⟩,⟨(R (R Z2185 u108 108) u110 110),Z6725,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3501,(R Z7633 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4805,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5543,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),Z6862,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3780⟩⟩,⟨⟨⟨Z88,Z4214,Z88,Z88⟩,⟨Z926,(R (R Z5126 u84 84) u127 127),Z926,Z926⟩,⟨Z1820,Z5736,Z1820,Z1820⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7088,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4415,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),Z5260,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z6206,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7416,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4651,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1443 u90 90),Z5431,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2253,Z6772,Z2253,Z2253⟩,⟨Z3550,Z7724,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),Z4844,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1650,Z5587,Z1650,Z1650⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6892,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4022,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z788 78),(R Z5063 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1706,Z5630,Z1706,Z1706⟩,⟨Z2651,Z6933,Z2651,Z2651⟩⟩,⟨⟨(R Z190 u84 84),(R Z4275 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u52 Z983 52),(R Z5155 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1848,Z5818,Z1848,Z1848⟩,⟨(R u121 Z2951 121),Z7203,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4463,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5312 u127 127),Z1235,Z1235⟩,⟨Z2057,(R Z6518 u108 108),Z2057,Z2057⟩,⟨Z3376,(R Z7497 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z584,(R Z4754 u84 84),Z584,Z584⟩,⟨(R Z1498 u125 125),(R Z5472 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6807,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3615,(R Z7819 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4139 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z5086 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z5666,Z1752,Z1752⟩,⟨(R u52 Z2670 52),Z6975,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R Z271 u14 14),Z4324,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1079,(R (R Z5192 u84 84) u127 127),Z1079,Z1079⟩,⟨(R u117 Z1909 117),(R Z5868 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3029 57),Z7273,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4524,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5358 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2117 121),(R Z6674 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3430,Z7572,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z632 78),Z4782,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1580,Z5515,Z1580,Z1580⟩,⟨(R u107 Z2432 107),(R Z6840 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4171 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z887,(R Z5107 u84 84),Z887,Z887⟩,⟨Z1788,(R Z5701 u127 127),Z1788,Z1788⟩,⟨(R u117 Z2755 117),Z7030,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4372,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,Z5229,Z1121,Z1121⟩,⟨Z1969,Z6058,Z1969,Z1969⟩,⟨(R u126 Z3200 126),(R Z7356 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z514,Z4583,Z514,Z514⟩,⟨Z1388,(R Z5401 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z6737,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3517,(R (R Z7648 u28 28) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4814,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1634,(R Z5550 u127 127),Z1634,Z1634⟩,⟨Z2490,Z6866,Z2490,Z2490⟩,Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4230,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z941,(R Z5131 u84 84),Z941,Z941⟩,⟨(R u52 Z1824 52),Z5745,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2825,Z7115,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R Z4420 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5270,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),Z6322,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7437,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z548,Z4667,Z548,Z548⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨Z2257,Z6780,Z2257,Z2257⟩,⟨Z3568,(R Z7735 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),Z4857,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1655,Z5592,Z1655,Z1655⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6896,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4030,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z797 78),(R Z5071 u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1724,Z5638,Z1724,Z1724⟩,⟨Z2657,Z6940,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R Z5167 u84 84),Z1025,Z1025⟩,⟨(R Z1866 u108 108),Z5826,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2956 121),Z7215,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4474,Z387,Z387⟩,⟨(R u121 Z1274 121),(R Z5321 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2069,(R Z6542 u28 28),Z2069,Z2069⟩,⟨Z3385,(R Z7508 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z595 u108 108),(R Z4758 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5486,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6811,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3620,(R Z7843 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4147 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5090 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z5681,Z1756,Z1756⟩,⟨(R u52 Z2675 52),Z6979,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u78 Z288 78),Z4339,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5201 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1924,Z5970,Z1924,Z1924⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7287 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z456,Z4534,Z456,Z456⟩,⟨Z1370,(R Z5366 u90 90),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6716,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3469,(R Z7590 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z679 78),(R Z4791 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1600 u87 87),Z5527,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2451 u127 127),Z6849,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4187 u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5114 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1796 107),Z5711,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u117 Z2764 117),Z7042,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4391,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,Z5239,Z1126,Z1126⟩,⟨(R Z1975 u110 110),Z6082,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3206 126),Z7391,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4627,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1392,(R (R Z5407 u90 90) u127 127),Z1392,Z1392⟩,⟨(R u107 Z2234 107),Z6750,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3524,Z7699,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),Z4826,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,Z5566,Z1639,Z1639⟩,⟨(R (R Z2503 u108 108) u110 110),Z6884,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5137 u84 84) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u52 Z1828 52),Z5763,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2851 u53 53),(R Z7141 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z340 7),Z4430,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1195 56),(R Z5276 u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2013 71),(R Z6362 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3326,(R Z7446 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z555,Z4676,Z555,Z555⟩,⟨(R (R Z1471 u30 30) u61 61),Z5448,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2261,Z6784,Z2261,Z2261⟩,⟨Z3574,(R Z7751 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z749 71),Z4876,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5598,Z1659,Z1659⟩,⟨Z2596,Z6903,Z2596,Z2596⟩,(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4121 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z802,(R (R Z5075 u84 84) u90 90),Z802,Z802⟩,⟨Z1740,Z5653,Z1740,Z1740⟩,⟨(R Z2661 u116 116),Z6947,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5173 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1894 u53 53),Z5838,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2963 121),(R Z7244 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4492,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5338 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,(R Z6586 u108 108),Z2078,Z2078⟩,⟨Z3412,Z7516,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4763 u84 84),Z599,Z599⟩,⟨Z1553,(R Z5493 u127 127),Z1553,Z1553⟩,⟨Z2401,Z6822,Z2401,Z2401⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4159 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z5096 u84 84),Z859,Z859⟩,⟨Z1760,Z5687,Z1760,Z1760⟩,⟨(R u52 Z2680 52),Z6989,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u78 Z293 78),Z4344,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1103,Z5212,Z1103,Z1103⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7332,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4560,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1375,(R Z5375 u90 90),Z1375,Z1375⟩,⟨Z2151,Z6720,Z2151,Z2151⟩,⟨Z3488,Z7604,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z686 78),(R Z4797 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1605 u87 87) u127 127),Z5535,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u46 Z2458 46),Z6856,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4195,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5120 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z5725,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7075,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4400,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5252,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),Z6138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3231,Z7400,Z3231,Z3231⟩⟩,⟨⟨(R u107 Z526 107),Z4643,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1430,Z5421,Z1430,Z1430⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6754 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3531,Z7713,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),Z4839,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1643,Z5575,Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6888,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3868⟩⟩,⟨⟨⟨Z163,(R Z4254 u90 90),Z163,Z163⟩,⟨(R Z969 u87 87),(R Z5142 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u52 Z1832 52),Z5769,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u56 (R u52 Z2885 52) 56),Z7155,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4440,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1202 56),Z5290,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2021 71),Z6382,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3352,Z7461,Z3352,Z3352⟩⟩,⟨⟨Z564,(R Z4691 u127 127),Z564,Z564⟩,⟨Z1476,Z5454,Z1476,Z1476⟩,⟨(R u46 Z2299 46),Z6793,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3593,(R Z7778 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z768,Z4887,Z768,Z768⟩,⟨(R u65 Z1689 65),Z5609,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),Z6920,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R Z5059 u84 84),Z783,Z783⟩,⟨(R u65 Z1700 65),(R Z5616 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2620 52),(R Z6928 u108 108),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z185,(R Z4266 u90 90),Z185,Z185⟩,⟨(R u52 Z977 52),(R Z5150 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 Z1837 52),Z5781,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2941 57),Z7195,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4450,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5301,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2044 56),Z6506,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3372,(R Z7491 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z578,(R Z4731 u127 127),Z578,Z578⟩,⟨(R Z1495 u125 125),Z5466,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6800,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3611,(R Z7799 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4131 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R (R Z5081 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1749,Z5661,Z1749,Z1749⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6964,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R Z268 u14 14),Z4316,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1070 u87 87),(R (R Z5182 u84 84) u127 127),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1902,Z5855,Z1902,Z1902⟩,⟨Z3018,Z7258,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),Z4508,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5352 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2083,Z6654,Z2083,Z2083⟩,⟨Z3425,(R Z7535 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z628 78),Z4772,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1566,Z5509,Z1566,Z1566⟩,⟨(R u107 Z2428 107),Z6832,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4167 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z879,(R Z5103 u84 84),Z879,Z879⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z7018 u108 108),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4366 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,Z5225,Z1114,Z1114⟩,⟨Z1962,(R Z6014 u108 108),Z1962,Z1962⟩,⟨(R Z3120 u108 108),Z7347,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z490 u90 90),Z4570,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1384,(R Z5391 u90 90),Z1384,Z1384⟩,⟨(R Z2187 u110 110),(R Z6727 u108 108),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3503,(R Z7639 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4811,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5544,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2472,Z6863,Z2472,Z2472⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z5127 u84 84),Z935,Z935⟩,⟨(R u52 Z1821 52),(R Z5737 u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 Z2815 126),Z7094,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4416,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z6294,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3302 126),Z7426,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z540,Z4654,Z540,Z540⟩,⟨(R (R Z1444 u84 84) u90 90),Z5433,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2254,Z6773,Z2254,Z2254⟩,⟨Z3563,(R Z7727 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),Z4847,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1651,Z5588,Z1651,Z1651⟩,⟨(R u121 Z2547 121),Z6893,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4023,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z790,(R Z5065 u84 84),Z790,Z790⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨Z2652,Z6934,Z2652,Z2652⟩⟩,⟨⟨(R Z191 u84 84),(R Z4283 u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u52 Z986 52),(R (R Z5156 u84 84) u127 127),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1851,Z5821,Z1851,Z1851⟩,⟨(R u121 Z2952 121),Z7204,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4464,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R Z5315 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,Z6530,Z2058,Z2058⟩,⟨Z3378,(R Z7502 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z586,(R Z4755 u84 84),Z586,Z586⟩,⟨(R Z1499 u125 125),Z5481,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),(R Z6808 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3616,(R Z7823 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4142 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z5670,Z1753,Z1753⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6976,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u78 Z284 78),Z4328,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1082,(R Z5193 u90 90),Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z5954,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3031 57),(R Z7274 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5361 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2119 121),Z6686,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R Z7578 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z635 78),(R Z4787 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1582,Z5519,Z1582,Z1582⟩,⟨(R u107 Z2434 107),(R Z6841 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4182 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z5108 u84 84),Z897,Z897⟩,⟨(R Z1789 u43 43),(R Z5707 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2757 117),(R Z7033 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4379,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,Z5233,Z1123,Z1123⟩,⟨(R Z1971 u110 110),(R Z6062 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3201 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4584,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1389,(R (R Z5402 u90 90) u127 127),Z1389,Z1389⟩,⟨(R u107 Z2230 107),(R Z6738 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3519,(R Z7649 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z705,Z4820,Z705,Z705⟩,⟨Z1635,Z5559,Z1635,Z1635⟩,⟨Z2500,(R Z6870 u108 108),Z2500,Z2500⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R Z5132 u84 84),Z942,Z942⟩,⟨Z1825,(R Z5752 u127 127),Z1825,Z1825⟩,⟨(R u56 Z2830 56),(R Z7128 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4424,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5271,Z1182,Z1182⟩,⟨(R u71 Z2007 71),Z6326,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3318,Z7439,Z3318,Z3318⟩⟩,⟨⟨Z550,Z4668,Z550,Z550⟩,⟨Z1461,Z5444,Z1461,Z1461⟩,⟨Z2258,Z6781,Z2258,Z2258⟩,⟨Z3569,(R (R Z7737 u28 28) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),Z4860,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1656,Z5593,Z1656,Z1656⟩,⟨Z2560,(R Z6897 u108 108),Z2560,Z2560⟩,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4031,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z798 78),(R (R Z5072 u84 84) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1726,Z5641,Z1726,Z1726⟩,⟨Z2658,(R Z6942 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5170 u84 84),Z1044,Z1044⟩,⟨(R Z1867 u116 116),(R Z5827 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2957 121),Z7220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5325 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,(R Z6550 u28 28),Z2071,Z2071⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z596 u108 108),(R Z4760 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1541 126),Z5488,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6813,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3635,(R Z7845 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4148 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5092 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5682,Z1757,Z1757⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6985,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u78 Z290 78),Z4340,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5206 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨(R u121 Z3048 121),Z7295,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4535,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1372,(R Z5368 u90 90),Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z6717,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3470,(R (R Z7593 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z680 78),(R Z4792 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5530,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2454,(R Z6852 u108 108),Z2454,Z2454⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4190 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z913 u84 84),(R Z5115 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1797,Z5712,Z1797,Z1797⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7043 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4392,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,Z5240,Z1127,Z1127⟩,⟨(R Z1976 u110 110),Z6114,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3208 126),Z7396,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z522,Z4628,Z522,Z522⟩,⟨Z1393,(R Z5410 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2235 107),Z6751,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3527,(R Z7701 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),Z4836,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,Z5567,Z1640,Z1640⟩,⟨(R Z2504 u110 110),Z6885,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3861⟩⟩,⟨⟨⟨Z153,Z4247,Z153,Z153⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5138 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1829,Z5766,Z1829,Z1829⟩,⟨(R u117 Z2863 117),Z7145,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4431,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,Z5285,Z1196,Z1196⟩,⟨(R u71 Z2016 71),Z6366,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,(R (R Z7449 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨Z557,Z4686,Z557,Z557⟩,⟨(R (R Z1472 u30 30) u61 61),Z5449,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2262,Z6785,Z2262,Z2262⟩,⟨Z3575,(R Z7753 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z751 71),Z4877,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5601,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z6904,Z2605,Z2605⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4122 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z803,(R (R Z5076 u84 84) u90 90),Z803,Z803⟩,⟨Z1741,Z5655,Z1741,Z1741⟩,⟨(R Z2662 u116 116),(R Z6949 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5176 u84 84),Z1054,Z1054⟩,⟨(R Z1895 u53 53),Z5841,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7248 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),(R Z5340 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2079 u120 120),Z6630,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3413,(R Z7518 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z615,(R Z4766 u84 84),Z615,Z615⟩,⟨Z1554,Z5494,Z1554,Z1554⟩,⟨Z2404,Z6823,Z2404,Z2404⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4160 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R Z5097 u84 84),Z864,Z864⟩,⟨Z1761,Z5688,Z1761,Z1761⟩,⟨(R u52 Z2681 52),(R Z6992 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z296,Z4347,Z296,Z296⟩,⟨Z1104,Z5214,Z1104,Z1104⟩,⟨Z1951,Z5998,Z1951,Z1951⟩,⟨Z3071,(R Z7333 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z477 78),Z4562,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1376,(R Z5376 u90 90),Z1376,Z1376⟩,⟨(R Z2160 u58 58),(R Z6721 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3489,Z7613,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z689 78),Z4799,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨Z2459,Z6857,Z2459,Z2459⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4199,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R Z5121 u84 84),Z917,Z917⟩,⟨Z1814,Z5730,Z1814,Z1814⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7078 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4403,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z5253,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z6142,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7401 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),Z4644,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1439,Z5424,Z1439,Z1439⟩,⟨(R (R u107 Z2239 107) u108 108),Z6755,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3545,(R Z7714 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),Z4841,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1644,(R Z5576 u127 127),Z1644,Z1644⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6889,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3875⟩⟩,⟨⟨⟨Z164,(R Z4255 u90 90),Z164,Z164⟩,⟨Z971,(R Z5143 u84 84),Z971,Z971⟩,⟨Z1833,Z5772,Z1833,Z1833⟩,⟨(R u56 Z2888 56),Z7158,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4443,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1203,Z5292,Z1203,Z1203⟩,⟨(R u71 Z2022 71),(R Z6386 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3353,(R Z7470 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z573,(R Z4692 u127 127),Z573,Z573⟩,⟨Z1484,Z5456,Z1484,Z1484⟩,⟨Z2310,Z6794,Z2310,Z2310⟩,⟨Z3594,Z7781,Z3594,Z3594⟩⟩,⟨⟨Z777,Z4892,Z777,Z777⟩,⟨(R u65 Z1692 65),Z5610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6921,Z2611,Z2611⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z785 78),(R Z5060 u84 84),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1703 65),Z5625,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2623 52),Z6929,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4268 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u52 Z980 52),(R Z5151 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 Z1838 52),(R Z5788 u127 127),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2946 57),(R Z7198 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4451,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5302 u127 127),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u56 Z2047 56),Z6510,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3373,Z7493,Z3373,Z3373⟩⟩,⟨⟨Z580,(R Z4751 u84 84),Z580,Z580⟩,⟨(R Z1496 u125 125),Z5467,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6802 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3613,Z7800,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4135 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R (R Z5082 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1750,(R Z5662 u127 127),Z1750,Z1750⟩,⟨(R u52 Z2668 52),Z6971,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z269 u14 14),Z4319,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1076,(R Z5185 u84 84),Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z5856 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3019 57),(R Z7261 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4510 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R Z5356 u90 90),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6658 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3427,(R Z7548 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z629 78),Z4776,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1574,Z5511,Z1574,Z1574⟩,⟨Z2429,(R Z6835 u108 108),Z2429,Z2429⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4168 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R Z5104 u84 84),Z882,Z882⟩,⟨Z1771,(R Z5697 u127 127),Z1771,Z1771⟩,⟨(R u117 Z2746 117),(R Z7027 u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4367 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1115,Z5227,Z1115,Z1115⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R (R Z3121 u108 108) u116 116),Z7348,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z493,Z4571,Z493,Z493⟩,⟨Z1385,(R Z5395 u90 90),Z1385,Z1385⟩,⟨(R (R Z2188 u108 108) u110 110),Z6734,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3505,(R Z7643 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4812 u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5545,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6864,Z2488,Z2488⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z938,(R Z5128 u84 84),Z938,Z938⟩,⟨Z1822,Z5738,Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R Z7097 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R Z4418 u127 127),Z334,Z334⟩,⟨(R u7 Z1146 7),Z5266,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z6306,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3303 126),Z7428,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z546,Z4655,Z546,Z546⟩,⟨(R Z1445 u84 84),Z5436,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2255,(R Z6775 u108 108),Z2255,Z2255⟩,⟨Z3564,(R Z7729 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R Z4848 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,Z5590,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4026,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z795 78),(R Z5066 u84 84),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1713,Z5633,Z1713,Z1713⟩,⟨Z2655,Z6938,Z2655,Z2655⟩⟩,⟨⟨(R Z192 u84 84),(R Z4284 u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u52 Z989 52),(R Z5165 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1857,(R Z5822 u127 127),Z1857,Z1857⟩,⟨(R u121 Z2953 121),(R Z7205 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4467 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5317 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,(R Z6534 u28 28),Z2061,Z2061⟩,⟨Z3382,Z7504,Z3382,Z3382⟩⟩,⟨⟨Z589,(R Z4756 u84 84),Z589,Z589⟩,⟨(R u126 Z1530 126),Z5482,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6809,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3617,Z7824,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z5088 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R Z5671 u127 127),Z1754,Z1754⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6977,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨Z286,Z4331,Z286,Z286⟩,⟨Z1088,(R Z5195 u90 90),Z1088,Z1088⟩,⟨(R u117 Z1914 117),Z5958,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3033 57),Z7275,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4530,Z440,Z440⟩,⟨Z1368,(R (R Z5362 u90 90) u127 127),Z1368,Z1368⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6713,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3445,Z7579,Z3445,Z3445⟩⟩,⟨⟨Z641,(R Z4788 u90 90),Z641,Z641⟩,⟨Z1585,Z5525,Z1585,Z1585⟩,⟨(R u107 Z2438 107),(R Z6843 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4183 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R Z5109 u84 84),Z909,Z909⟩,⟨(R Z1790 u43 43),Z5709,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2758 117),Z7035,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4383,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,Z5235,Z1124,Z1124⟩,⟨(R Z1972 u110 110),Z6074,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3203 126),Z7364,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4587 u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1390,(R Z5403 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2232 107),Z6741,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3521,Z7657,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),Z4824,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z5560,Z1637,Z1637⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6874 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4232,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5133 u84 84),Z943,Z943⟩,⟨(R u52 Z1826 52),Z5761,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u56 Z2833 56),(R Z7130 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4427,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1191 56),Z5272,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2010 71),(R Z6334 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3319,Z7443,Z3319,Z3319⟩⟩,⟨⟨Z551,(R Z4671 u127 127),Z551,Z551⟩,⟨(R (R Z1469 u30 30) u61 61),Z5446,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2259,Z6782,Z2259,Z2259⟩,⟨Z3570,(R Z7749 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),Z4861,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1657,Z5596,Z1657,Z1657⟩,⟨(R u52 Z2576 52),Z6898,(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4042,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z799 78),(R (R Z5073 u84 84) u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1729,Z5645,Z1729,Z1729⟩,⟨Z2659,Z6945,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5171 u84 84) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5830,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2961 121),(R Z7223 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4487,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5330 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,(R (R Z6554 u28 28) u108 108),Z2074,Z2074⟩,⟨Z3388,Z7513,Z3388,Z3388⟩⟩,⟨⟨(R Z597 u108 108),(R Z4761 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5489,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6814 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3642,Z7847,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4150 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z5094 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5685,Z1758,Z1758⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6986,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R u78 Z291 78),Z4342,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5207 u90 90) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,Z5986,Z1928,Z1928⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7301,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4546,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1373,(R Z5371 u90 90),Z1373,Z1373⟩,⟨(R u121 Z2128 121),Z6718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3471,(R Z7596 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z681 78),(R Z4793 u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5531 u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u46 Z2455 46),Z6853,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4191 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5117 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),Z5715,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7044,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4396,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,Z5241,Z1128,Z1128⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7398,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4631,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1426,(R (R Z5417 u90 90) u127 127),Z1426,Z1426⟩,⟨(R (R u107 Z2236 107) u108 108),Z6752,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3528,Z7705,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R Z4837 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,Z5570,Z1641,Z1641⟩,⟨(R (R Z2506 u108 108) u110 110),Z6886,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3864⟩⟩,⟨⟨⟨Z161,Z4248,Z161,Z161⟩,⟨(R Z967 u84 84),(R Z5140 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u52 Z1830 52),(R Z5767 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7153,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4432,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1197 56),Z5286,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2018 71),Z6374,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3341,Z7455,Z3341,Z3341⟩⟩,⟨⟨Z559,Z4687,Z559,Z559⟩,⟨(R Z1473 u61 61),Z5452,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2264 u43 43),Z6786,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3589,(R (R Z7759 u28 28) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z754,Z4878,Z754,Z754⟩,⟨(R u1 Z1666 1),Z5603,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),Z6905,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,(R (R Z5077 u84 84) u90 90),Z809,Z809⟩,⟨Z1743,Z5656,Z1743,Z1743⟩,⟨(R Z2663 u116 116),Z6953,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4311 u90 90) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5177 u84 84) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1897 u53 53),(R Z5842 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4495,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5345 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z6634,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3415,(R Z7522 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4767 u84 84) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1555,Z5497,Z1555,Z1555⟩,⟨(R Z2423 u43 43),(R Z6825 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4162 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z873,(R Z5100 u84 84),Z873,Z873⟩,⟨Z1762,Z5691,Z1762,Z1762⟩,⟨(R u52 Z2682 52),(R Z6994 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4362,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,Z5215,Z1105,Z1105⟩,⟨Z1953,Z6002,Z1953,Z1953⟩,⟨(R u52 Z3079 52),Z7334,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u78 Z479 78),Z4564,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1378,(R Z5380 u90 90),Z1378,Z1378⟩,⟨Z2171,Z6723,Z2171,Z2171⟩,⟨Z3498,(R Z7614 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z690 78),Z4800,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1614,Z5540,Z1614,Z1614⟩,⟨Z2461,Z6858,Z2461,Z2461⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R Z5122 u84 84),Z922,Z922⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7082,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4413,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z5256,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z6182,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7404,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R Z4647 u127 127),Z531,Z531⟩,⟨(R (R Z1441 u84 84) u90 90),Z5425,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6757,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3547,Z7715,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),Z4842,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1646,Z5579,Z1646,Z1646⟩,⟨(R u121 Z2541 121),Z6890,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3880⟩⟩,⟨⟨⟨Z165,(R Z4259 u90 90),Z165,Z165⟩,⟨Z973,(R Z5146 u84 84),Z973,Z973⟩,⟨(R u52 Z1834 52),(R Z5773 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z7181,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4444,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,Z5293,Z1222,Z1222⟩,⟨(R u71 Z2023 71),Z6390,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3355,Z7482,Z3355,Z3355⟩⟩,⟨⟨Z574,Z4702,Z574,Z574⟩,⟨Z1485,Z5457,Z1485,Z1485⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,⟨Z3596,(R Z7791 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z779 u14 14),Z4896,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1694 65),Z5611,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),(R Z6922 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4020,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z787 78),(R Z5061 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1704 65),Z5626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6931,Z2632,Z2632⟩⟩,⟨⟨Z189,(R Z4271 u90 90),Z189,Z189⟩,⟨Z982,(R Z5152 u84 84),Z982,Z982⟩,⟨Z1845,Z5817,Z1845,Z1845⟩,⟨(R u121 Z2949 121),Z7202,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4462,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5305,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2052,Z6514,Z2052,Z2052⟩,⟨Z3375,Z7495,Z3375,Z3375⟩⟩,⟨⟨Z583,(R (R Z4752 u84 84) u90 90),Z583,Z583⟩,⟨(R Z1497 u125 125),Z5471,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6806,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3614,(R Z7808 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4138 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z5083 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,Z5665,Z1751,Z1751⟩,⟨(R u52 Z2669 52),(R Z6972 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z270,Z4322,Z270,Z270⟩,⟨Z1077,(R (R Z5186 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u117 Z1905 117),(R Z5862 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3022 57),(R Z7268 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4523,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5357 u90 90),Z1358,Z1358⟩,⟨(R u121 Z2115 121),Z6670,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3428,Z7567,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z631 78),Z4778,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1578,Z5514,Z1578,Z1578⟩,⟨Z2431,(R Z6839 u28 28),Z2431,Z2431⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4170 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,(R Z5105 u84 84),Z884,Z884⟩,⟨(R Z1787 u43 43),Z5700,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2752 117),Z7028,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4371,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,Z5228,Z1118,Z1118⟩,⟨Z1966,Z6046,Z1966,Z1966⟩,⟨(R (R Z3123 u108 108) u116 116),Z7350,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z499,Z4582,Z499,Z499⟩,⟨Z1386,(R Z5397 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2226 107),Z6735,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3506,(R Z7646 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4813,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1633,Z5549,Z1633,Z1633⟩,⟨Z2489,(R Z6865 u108 108),Z2489,Z2489⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4227,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z940,(R Z5130 u84 84),Z940,Z940⟩,⟨Z1823,Z5741,Z1823,Z1823⟩,⟨(R u126 Z2818 126),Z7112,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4419 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5269,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z6310 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),Z7431,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z547,Z4666,Z547,Z547⟩,⟨(R (R Z1446 u84 84) u90 90),Z5441,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2256,Z6779,Z2256,Z2256⟩,⟨Z3566,(R Z7734 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),Z4851,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1653,Z5591,Z1653,Z1653⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6895,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4028,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z796 78),(R Z5067 u84 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1723,(R Z5637 u127 127),Z1723,Z1723⟩,⟨Z2656,Z6939,Z2656,Z2656⟩⟩,⟨⟨Z194,(R Z4288 u90 90),Z194,Z194⟩,⟨Z1023,(R Z5166 u84 84),Z1023,Z1023⟩,⟨(R (R Z1865 u108 108) u116 116),Z5823,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2955 121),(R Z7211 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,Z4470,Z386,Z386⟩,⟨(R u57 Z1248 57),(R Z5320 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2067,(R Z6538 u28 28),Z2067,Z2067⟩,⟨Z3384,Z7506,Z3384,Z3384⟩⟩,⟨⟨(R Z594 u108 108),(R Z4757 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1535 126),Z5483,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6810,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3619,(R Z7827 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4146 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5089 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5680,Z1755,Z1755⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z6978 u108 108),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u78 Z287 78),Z4332,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1097 u30 30),(R Z5198 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1919,Z5962,Z1919,Z1919⟩,⟨(R u121 Z3046 121),(R Z7283 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,Z4531,Z450,Z450⟩,⟨Z1369,(R Z5363 u90 90),Z1369,Z1369⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6714,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3449,(R Z7588 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z651,(R Z4789 u90 90),Z651,Z651⟩,⟨Z1591,Z5526,Z1591,Z1591⟩,⟨(R u107 Z2440 107),(R (R Z6844 u28 28) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4184 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5113 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),Z5710,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2761 117),Z7040,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4384,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,Z5237,Z1125,Z1125⟩,⟨(R Z1974 u110 110),Z6078,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3204 126),Z7389,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4624,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1391,(R Z5406 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2233 107),(R Z6744 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3522,(R Z7669 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R Z4825 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z5564,Z1638,Z1638⟩,⟨(R (R Z2502 u108 108) u110 110),Z6877,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4235,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z5136 u84 84),Z958,Z958⟩,⟨Z1827,Z5762,Z1827,Z1827⟩,⟨(R u56 Z2834 56),(R (R Z7133 u28 28) u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4428,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨(R u71 Z2012 71),Z6358,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3322,(R Z7444 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z553,Z4675,Z553,Z553⟩,⟨(R (R Z1470 u30 30) u61 61),Z5447,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2260,(R Z6783 u28 28),Z2260,Z2260⟩,⟨Z3572,(R (R Z7750 u28 28) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),Z4866,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1658,(R Z5597 u127 127),Z1658,Z1658⟩,⟨(R (R Z2585 u54 54) u58 58),Z6900,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z800 78),(R (R Z5074 u84 84) u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1735,(R Z5652 u127 127),Z1735,Z1735⟩,⟨(R Z2660 u116 116),Z6946,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1048 u53 53),(R Z5172 u84 84),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5837 u127 127),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2962 121),Z7227,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5333 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u120 120),Z6574,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3390,Z7514,Z3390,Z3390⟩⟩,⟨⟨(R Z598 u108 108),(R Z4762 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5492,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6818,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3644⟩⟩,⟨⟨⟨Z35,(R Z4151 u84 84),Z35,Z35⟩,⟨(R u65 Z856 65),(R Z5095 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1759,(R Z5686 u127 127),Z1759,Z1759⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z6988 u108 108),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z292,Z4343,Z292,Z292⟩,⟨(R (R Z1102 u30 30) u54 54),Z5210,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,(R Z5990 u28 28),Z1931,Z1931⟩,⟨(R u121 Z3059 121),Z7314,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z470,Z4547,Z470,Z470⟩,⟨Z1374,(R Z5374 u90 90),Z1374,Z1374⟩,⟨Z2136,Z6719,Z2136,Z2136⟩,⟨Z3472,Z7598,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z683 78),(R Z4794 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5532,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u46 Z2456 46),Z6855,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4192 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u90 90),(R Z5119 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1805 107),(R Z5716 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7049 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4399,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3230,Z7399,Z3230,Z3230⟩⟩,⟨⟨Z525,Z4642,Z525,Z525⟩,⟨Z1427,Z5419,Z1427,Z1427⟩,⟨(R (R u107 Z2237 107) u108 108),Z6753,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3530,(R Z7708 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),Z4838,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,(R Z5571 u127 127),Z1642,Z1642⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,Z3866⟩⟩,⟨⟨⟨Z162,(R Z4251 u127 127),Z162,Z162⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5141 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1831,Z5768,Z1831,Z1831⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z7154 u108 108),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4439,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1200 56),Z5287,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2019 71),Z6378,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,(R Z7457 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z561,Z4688,Z561,Z561⟩,⟨Z1475,(R Z5453 u127 127),Z1475,Z1475⟩,⟨Z2295,(R Z6789 u108 108),Z2295,Z2295⟩,⟨Z3591,Z7777,Z3591,Z3591⟩⟩,⟨⟨Z758,Z4881,Z758,Z758⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),Z6906,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4127 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5078 u84 84) u90 90),Z811,Z811⟩,⟨Z1744,Z5657,Z1744,Z1744⟩,⟨(R Z2664 u116 116),(R Z6955 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4314,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5178 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1899,Z5845,Z1899,Z1899⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4506,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5346 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),(R Z6638 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3422,(R Z7526 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z621 u14 14),(R Z4768 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1557,Z5501,Z1557,Z1557⟩,⟨(R Z2426 u43 43),(R Z6829 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4163 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z875,(R (R Z5101 u84 84) u127 127),Z875,Z875⟩,⟨Z1763,(R Z5692 u127 127),Z1763,Z1763⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z6995 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4363,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5216,Z1108,Z1108⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7338,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4567,Z481,Z481⟩,⟨Z1379,(R (R Z5381 u90 90) u127 127),Z1379,Z1379⟩,⟨(R (R Z2183 u108 108) u110 110),Z6724,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z692 78),Z4801,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5541 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z6859 u108 108),Z2463,Z2463⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z5125 u84 84),Z924,Z924⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7084,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4414,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5258,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z6194 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7412,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4650,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5429,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2241 107),(R Z6760 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3548,(R Z7723 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),Z4843,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,(R Z5586 u127 127),Z1649,Z1649⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3881⟩⟩,⟨⟨⟨Z166,(R Z4260 u90 90),Z166,Z166⟩,⟨(R u52 Z974 52),(R (R Z5147 u84 84) u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u52 Z1835 52),Z5777,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7192 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4447,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5296,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2030,(R Z6434 u108 108),Z2030,Z2030⟩,⟨Z3357,(R Z7485 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z575,Z4703,Z575,Z575⟩,⟨Z1487,Z5462,Z1487,Z1487⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,⟨Z3606,(R Z7793 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R Z780 u14 14),(R Z4903 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1695 65),Z5612,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,Z3999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29558 ok29558)
