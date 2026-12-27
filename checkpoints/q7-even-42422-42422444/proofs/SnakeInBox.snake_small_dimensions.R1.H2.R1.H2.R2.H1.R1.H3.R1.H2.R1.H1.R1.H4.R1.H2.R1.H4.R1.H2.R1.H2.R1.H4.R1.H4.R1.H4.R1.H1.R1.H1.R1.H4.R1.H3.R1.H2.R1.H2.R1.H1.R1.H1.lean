import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s39294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293467) (lf 8191264178321450680342) (lf 90117)) (node (lf 2617548835) (lf 9371720692151699734552) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 1035927976698921014) (lf 14295867589) (lf 14295867589)) (node (lf 6913040483) (lf 1103496267982045206) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 3473749) (lf 8191264187117543702566) (lf 112710479126669)) (node (lf 11745468587) (lf 774704901707366428) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 1144030862041055290) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040681643) (lf 134703328591940) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801155093) (lf 9060220939) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 6715425585324827770924) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1144040757645852736) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 999903577189629960) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 126450682773515) (lf 50031738724379) (lf 50031738724379)) (node (lf 532539) (lf 8486322028001467220020) (lf 532539) (lf 532539)) (node (lf 122610245066907) (lf 9372063002007264231514) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953199) (lf 7010528441314304147476) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204359) (lf 3162411) (lf 738678306798600224) (lf 1204359)) (node (lf 10773348923200854310916) (lf 83567179153432) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 9371864823832450269238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727339076) (lf 134700912672800) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647215) (lf 3375457) (lf 936856486981271620) (lf 647215)) (node (lf 130303739125901) (lf 9150395794262824747036) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 1035953265466703930) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 792710503452475400) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 1143997877296545816) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319140) (lf 9371765739143089799212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232641470535) (lf 9150666036628746534988) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691))) (node (node (lf 2214830093) (lf 139646432968711) (lf 2214830093) (lf 2214830093)) (node (lf 69823216705591) (lf 954862082686713908) (lf 69823216705591) (lf 69823216705591)) (node (lf 8265136760400524181660) (lf 9372063008604333998182) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17249018081) (lf 7674755343157132083220) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 999900283084193824) (lf 4630814725)) (node (lf 125906229436549) (lf 7896125281440327368728) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175202411205714526218) (lf 8855464076158700388406) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 57731273252903) (lf 1103492970520854566) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957257) (lf 3244399) (lf 8781532989073698357310) (lf 5435957257)) (node (lf 4228243495) (lf 1144000075715264540) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540220432) (lf 1117004865827602496) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203907735783) (lf 82470351585288) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447049751) (lf 98959939239947) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 1008900880973955116) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 8412697199984778100822) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 7674566187574735667212) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 1080981567373705302) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 8855392017465150701620) (lf 4362477601) (lf 4362477601)) (node (lf 105785658223678075989245982) (lf 16442523656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211529) (lf 738672809240461334) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 855774096133701668) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 8265123213309972791320) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495239061920104516) (lf 136347495432250) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071983720075411622) (lf 1103512762401538096) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 8412679153700431380508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353681) (lf 1144031961552699456) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792662138960) (lf 999890383049900040) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 18143619768329) (lf 1026920779659116598) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 9371954890327439704108) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040021) (lf 9372026971011221946454) (lf 2040021) (lf 2040021)) (node (lf 25233924200) (lf 7305586274501646270484) (lf 25233924200) (lf 25233924200))) (node (node (lf 53328528744465) (lf 1117024658043895920) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161633475) (lf 9371954894725486215220) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 1103478675661520916) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178773) (lf 936849887629803542) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3277089) (lf 1071939182069088278) (lf 155655)) (node (lf 6644097059) (lf 7822230218754297856024) (lf 6644097059) (lf 6644097059)) (node (lf 14295801989) (lf 918834384642506806) (lf 14295801989) (lf 14295801989)) (node (lf 6913024035) (lf 134700510019610) (lf 6913024035) (lf 6913024035))) (node (node (lf 112711552835717) (lf 3408215) (lf 8191210146121038413866) (lf 112711552835717)) (node (lf 1417261) (lf 8412490002516081475612) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1080981565829988410) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723052202) (lf 1103512763877933126) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 83418980732527781374738436) (lf 136348502523915) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 9371900864724097204300) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 114356189265928) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251082) (lf 112159246352448) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 532533) (lf 98960341942324) (lf 532533) (lf 532533)) (node (lf 990912328639266970) (lf 9371972933313251541088) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204310388927) (lf 7674638249566820237332) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597603) (lf 3178801) (lf 7305658338692754096160) (lf 1597603)) (node (lf 15369281699) (lf 1008889885857628184) (lf 15369281699) (lf 15369281699)) (node (lf 14430101703) (lf 8412679167994082541622) (lf 14430101703) (lf 14430101703)) (node (lf 1603338648727093284) (lf 134702523777060) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695889) (lf 3514795) (lf 108864000032838) (lf 1695889)) (node (lf 1062946280693907620) (lf 7822239228152575868956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 1080990361923141690) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574767) (lf 101165002031112) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822122132367603810436) (lf 85765799510027) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098979476296204436) (lf 963864884029112364) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12618104422856248672278) (lf 9150566961834990714964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007253) (lf 8781316788803793485836) (lf 2007253) (lf 2007253))) (node (node (lf 86322065875085) (lf 963886877550231636) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251527134608856825886) (lf 1026919677798383668) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825498701915) (lf 134700240912392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3187075) (lf 6125039690877872898070) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3244351) (lf 7674701306558673305632) (lf 11074183301)) (node (lf 56628540137507) (lf 9371864807339775852568) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410282221763) (lf 9371981917422762115126) (lf 120410282221763) (lf 120410282221763)) (node (lf 108203214782563847118798918) (lf 1103512761730449446) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 3342703) (lf 8781587032269226901566) (lf 10805715085)) (node (lf 11879702695) (lf 981870486714056732) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 1008922871206674496) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 891800691847462920) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 963869285364187188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505339063) (lf 1116987273641459756) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 8412724221582542372950) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130743) (lf 855785093665898508) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112411) (lf 1008926172358901850) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 8265105214304626065460) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099727) (lf 1103469879031496716) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 7674593214670058078230) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188963496839159814) (lf 3195211) (lf 855785095410728998) (lf 1188963496839159814)) (node (lf 12416589991) (lf 8486511163792654336024) (lf 12416589991) (lf 12416589991)) (node (lf 121510062301387) (lf 1008918473160097850) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243941) (lf 134703731900490) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403111059) (lf 3539321) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333661712) (lf 8486511165991677591580) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107603027) (lf 1117012562409111616) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 891806189405683720) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261025489527685128) (lf 1116992772206690358) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717107974297) (lf 9371972904725949218860) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843353) (lf 8855446081551400173658) (lf 1843353) (lf 1843353)) (node (lf 2105581) (lf 675621314945531924) (lf 2105581) (lf 2105581))) (node (node (lf 87046201075363972919820304) (lf 702645108646051864) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412128323) (lf 9371972909123995729972) (lf 46734412128323) (lf 46734412128323)) (node (lf 17248821471) (lf 1103496267847827476) (lf 17248821471) (lf 17248821471)) (node (lf 3211543) (lf 7305766419586253045782) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286739) (lf 3227941) (lf 8191102050933888303130) (lf 286739)) (node (lf 15235063971) (lf 8855247886883911794712) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1008906378532094006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1103478676466827296) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 3359067) (lf 8191291214212866113584) (lf 918828891648401540)) (node (lf 3020251149) (lf 810733698726395932) (lf 3020251149) (lf 3020251149)) (node (lf 6376005711) (lf 1080983764853276730) (lf 6376005711) (lf 6376005711)) (node (lf 1941733) (lf 134704133898320) (lf 1941733) (lf 1941733))) (node (node (lf 117108525670547) (lf 83571943931928) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 8486313016404165951532) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 9371927886321861476428) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007267) (lf 6051198665889813790732) (lf 2007267) (lf 2007267))) (node (node (lf 119857237680274) (lf 123151745286151) (lf 119857237680274) (lf 119857237680274)) (node (lf 434205) (lf 981883680853540916) (lf 434205) (lf 434205)) (node (lf 14832853197) (lf 9372026976508780085344) (lf 14832853197) (lf 14832853197)) (node (lf 1153061708850118846) (lf 101165002719252) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 747685506053357600) (lf 1409359877)) (node (lf 12148121765) (lf 963853888912883736) (lf 12148121765) (lf 12148121765)) (node (lf 8486466157489704943750) (lf 9371909859828724056118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099004218327990436) (lf 1103496268921569316) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 113261375783046) (lf 3506533) (lf 999913478834339920) (lf 113261375783046)) (node (lf 1433647) (lf 918820090991296540) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1144046255204073530) (lf 16040714439) (lf 16040714439)) (node (lf 13503584177088541540398) (lf 81370839941128) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7822230220957885309060) (lf 94567060209708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638307581975) (lf 1035922479140782124) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134471) (lf 8855464092651374805076) (lf 14430134471) (lf 14430134471)) (node (lf 8121147495) (lf 6493929530858903093260) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682637) (lf 1035944471588290644) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819284142) (lf 1144013269854847028) (lf 12819284142) (lf 12819284142)) (node (lf 69825498701903) (lf 134701985955848) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293443) (lf 8191075027137100775446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7674728328156437577760) (lf 1105927)) (node (lf 10847144912192639614982) (lf 8855392002071987912728) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698537163) (lf 112155286831162) (lf 14698537163) (lf 14698537163)) (node (lf 131407143526567) (lf 134702523875376) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14027071633) (lf 3482023) (lf 999907975907491910) (lf 14027071633)) (node (lf 12819226795) (lf 1080949679992602652) (lf 12819226795) (lf 12819226795)) (node (lf 16174948557) (lf 1117009263874179136) (lf 16174948557) (lf 16174948557)) (node (lf 140203773452495) (lf 765702099425329160) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 819738705199775878) (lf 1116991672695062580) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 8265096202707324796972) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761493) (lf 9371954913417183887446) (lf 1761493) (lf 1761493)) (node (lf 16577781975) (lf 101164465848332) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375858207) (lf 1035951068658057312) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 9150548929844295155764) (lf 6644359235) (lf 6644359235)) (node (lf 1144037465621479638) (lf 134702523580428) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3260685) (lf 828755799991205910) (lf 3260685) (lf 3260685)))) (node (node (node (lf 614411) (lf 3178833) (lf 936849888703545382) (lf 614411)) (node (lf 11812520100) (lf 8855464059666025971736) (lf 11812520100) (lf 11812520100)) (node (lf 112713566560397) (lf 1117004865827602490) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621357445551800420) (lf 134706147819630) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 8486529180390187106332) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 1117015860944044096) (lf 5839151123) (lf 5839151123)) (node (lf 132507057660081) (lf 104465953177608) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715631349911) (lf 4295442443) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 9372026947921477763116) (lf 12416622745) (lf 12416622745)) (node (lf 52232909905947) (lf 8855464095949909688410) (lf 52232909905947) (lf 52232909905947)) (node (lf 1941725) (lf 7305631310497920057364) (lf 1941725) (lf 1941725))) (node (node (lf 123705863938193) (lf 8412417942723020161048) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953868503918561476612) (lf 9372026952319524274228) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345490593) (lf 1103469879702585366) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326231) (lf 7453367393773962166294) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 828752502127362080) (lf 1106053)) (node (lf 8338730055520019054755) (lf 7527091320773662916632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664488512300269574) (lf 1116992771199598646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859779) (lf 1103490771094913056) (lf 1859779) (lf 1859779))) (node (node (lf 647185) (lf 3244383) (lf 936853188446388286) (lf 647185)) (node (lf 97318390292645) (lf 8264952078723155656732) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1035951066443415610) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 666609712007053320) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108525703317) (lf 1026904286984699928) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740197) (lf 819749694074175532) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832803989) (lf 8855464088253328293964) (lf 14832803989) (lf 14832803989)) (node (lf 2023635) (lf 828743704692031500) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 126452897726528) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1080962874132086836) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 9150666049822886068324) (lf 15101304989) (lf 15101304989)) (node (lf 17249067257) (lf 7674701299961603538964) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 855785095008075808) (lf 2483134469)) (node (lf 15369412773) (lf 1035911484024553496) (lf 15369412773) (lf 15369412773)) (node (lf 1712325) (lf 8855446061760190873654) (lf 1712325) (lf 1712325)) (node (lf 57731273482311) (lf 134702523793446) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 3288473613) (lf 3211625) (lf 1071978769453793374) (lf 3288473613)) (node (lf 7449485359) (lf 1026906483658801180) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 1008918473160097856) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 101165136265224) (lf 16175194343) (lf 16175194343))) (node (node (lf 30238650343447) (lf 1008900883591462956) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512784544503578646) (lf 918828887084367916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967038103) (lf 9150621005030519259220) (lf 14967038103) (lf 14967038103)) (node (lf 8523800663) (lf 7453160222693544607756) (lf 8523800663) (lf 8523800663))) (node (node (lf 990879889489084556) (lf 981902375571374166) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139650796011694) (lf 9371864822732938641460) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825364418639) (lf 134703462531080) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 6272631657866327261206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3342661) (lf 7010555471708161441828) (lf 581639)) (node (lf 15503515811) (lf 8412679151501408124952) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 123151745286202) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 1103492971191943216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1543675923) (lf 3506547) (lf 1071978764487688286) (lf 1543675923)) (node (lf 16040583343) (lf 8486457122796149047324) (lf 16040583343) (lf 16040583343)) (node (lf 132505178579089) (lf 1026938369496236096) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913489) (lf 882796790993436680) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870385950048390) (lf 954863185621057590) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322647) (lf 8265105209906579554348) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040023) (lf 9371972927815693402198) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 6124994653782087483412) (lf 2039929) (lf 2039929))) (node (node (lf 53328528777241) (lf 1117018060974129252) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 9371927873127721943092) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1103464382010146836) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 7674638250666331865110) (lf 3244303) (lf 3244303)))) (node (node (node (lf 81000834017446539126980612) (lf 3342673) (lf 8191210143922015158310) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 9150666008041444212760) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1026937269984591930) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960171) (lf 1103503967247908926) (lf 16040960171) (lf 16040960171))) (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (node (lf 1080961229026328720) (lf 8855473069064303984668) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 1117018059967332416) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 122058139484168) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12416393365) (lf 119852807700491) (lf 12416393365) (lf 12416393365)) (node (lf 4228341803) (lf 7527091336166825705524) (lf 4228341803) (lf 4228341803)) (node (lf 1558295504352788506) (lf 9150621008329054142554) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563640414) (lf 6493992585651732906004) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 123156108116120) (lf 9371648634557661675544) (lf 123156108116120) (lf 123156108116120)) (node (lf 13758931139) (lf 963870381587251254) (lf 13758931139) (lf 13758931139)) (node (lf 15101206689) (lf 1103478675795738646) (lf 15101206689) (lf 15101206689)) (node (lf 3162395) (lf 8191246163922941165590) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 8191291199919214952470) (lf 155653)) (node (lf 2885984291) (lf 810731499703140376) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 1080963973643714614) (lf 15369609413) (lf 15369609413)) (node (lf 6778806339) (lf 134700241584150) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552868493) (lf 3490133) (lf 8191291208715307974694) (lf 112711552868493)) (node (lf 11611234467) (lf 774704902110019612) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 1008923970718318650) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15235375275) (lf 1103496271203270726) (lf 15235375275) (lf 15235375275))) (node (node (lf 46732801187861) (lf 116557292929035) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691405347) (lf 810742494819418156) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 1117024657037197376) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 104460584468488) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 131950455947322) (lf 50031738740763) (lf 50031738740763)) (node (lf 483381) (lf 8855256909476329340980) (lf 483381) (lf 483381)) (node (lf 122610245001371) (lf 8486529217773582450784) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358887647) (lf 7305676346494193844244) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3195179) (lf 6494001599448057430048) (lf 1597575)) (node (lf 10773348927598900822020) (lf 954846689523875864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165251) (lf 8855392018564662329398) (lf 13893165251) (lf 13893165251)) (node (lf 1603338648727339044) (lf 1103473179177041956) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 81605370723245044590002182) (lf 3408225) (lf 999906881764573252) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 9371756723147742019612) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 1080989262411497530) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 675621309442588680) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 819740903148535836) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 94562295431212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 47834326425623) (lf 9372062994310682837068) (lf 47834326425623) (lf 47834326425623)) (node (lf 1108019663920054450) (lf 7674512144379207122956) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88521223397525) (lf 139647037456448) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216672815) (lf 963869282075672628) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 9372063014101892137072) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 6125012669280108625942) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 101165808025632) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8486421091800106762264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12175256455500754599946) (lf 9150611981338590085174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61029808365607) (lf 1103496269055787046) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 3288604689) (lf 3260783) (lf 891817186803892286) (lf 3288604689)) (node (lf 7449468967) (lf 918820090991345692) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 1144026463994478656) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203907735759) (lf 747685501624123400) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84022336846697872777953286) (lf 98965106720820) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 1026915279751872556) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 8486484176279750525014) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800375) (lf 828753600296828940) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228128799) (lf 1117010364392734806) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 9150539922645040398388) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862875) (lf 134706147213320) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 8781505953182282924068) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 9150566928849641881624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 139646432968762) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108012517094375590) (lf 134702926594110) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678124) (lf 8855401011470265925660) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8855446076609906966672) (lf 1008926169741606976) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792662138928) (lf 91266444738568) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 18143619751945) (lf 1035927978913873974) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 8486529189186280128556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1745049) (lf 9372062999808240975958) (lf 1745049) (lf 1745049)) (node (lf 17249018041) (lf 7453160227091591118868) (lf 17249018041) (lf 17249018041))) (node (node (lf 53330676293657) (lf 1144050653854679160) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 8486529193584326639668) (lf 15235375299) (lf 15235375299)) (node (lf 193520556703776) (lf 134702523645972) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195157) (lf 999900282413105174) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 7674566195271317061658) (lf 155659)) (node (lf 11208532131) (lf 7896017195049270280216) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 954863182198341686) (lf 15369543813) (lf 15369543813)) (node (lf 15504023779) (lf 1103472079396962336) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 3424599) (lf 855777394668585002) (lf 112711552966797)) (node (lf 26941055131685) (lf 8855211860285916020764) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1117010363385823290) (lf 1695823) (lf 1695823)) (node (lf 129757540335786) (lf 1103496271471706186) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 86321931657363) (lf 810731504870522904) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170915) (lf 7896017206044386557996) (lf 12148170915) (lf 12148170915)) (node (lf 186922681647172) (lf 9150548943038434689100) (lf 186922681647172) (lf 186922681647172)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 116557292929088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532525) (lf 918833285130829876) (lf 532525) (lf 532525)) (node (lf 999919527894007962) (lf 9150621011627589025888) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204310257855) (lf 855785094202769428) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 873787397950718084) (lf 3211569) (lf 7453232291282698944544) (lf 873787397950718084)) (node (lf 99517413499043) (lf 1116976278525132824) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503843527) (lf 8486466144289054965814) (lf 15503843527) (lf 15503843527)) (node (lf 125909316706469) (lf 1103486373316771876) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433735) (lf 3375461) (lf 1071965575314260038) (lf 1433735)) (node (lf 1062946280693907596) (lf 9150404801462079504412) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 1117019159478976570) (lf 14966972619) (lf 14966972619)) (node (lf 69826438291535) (lf 855765297221763080) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7822230220957885309074) (lf 85770967187484) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1499191) (lf 981879282807029804) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 9150593983432754987092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007221) (lf 6051207673089068548108) (lf 2007221) (lf 2007221))) (node (node (lf 121506572230797) (lf 981901276059746388) (lf 121506572230797) (lf 121506572230797)) (node (lf 96114251527134608588390430) (lf 1035926877187342388) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034719) (lf 134700912082952) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3309887) (lf 8191210140623480274976) (lf 13221666949)) (node (lf 56628540203047) (lf 8265096191712208519192) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 9150666024534118629430) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 1103478677137915946) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 3375473) (lf 8781650082664010203198) (lf 11879456909)) (node (lf 12819243183) (lf 1008892084880932892) (lf 12819243183) (lf 12819243183)) (node (lf 15101206735) (lf 1026937269984591936) (lf 15101206735) (lf 15101206735)) (node (lf 16040911023) (lf 936836688792256520) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 1008905281637974068) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 1144008871808335916) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 8486511197877514797142) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 882806691430170636) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375596059) (lf 1035947770123173978) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 8412679166894570913844) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612375) (lf 1103472078054785036) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178765) (lf 8191102048734865047574) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106507) (lf 3244363) (lf 882806693175001126) (lf 106507)) (node (lf 12416589989) (lf 8855446045267516456984) (lf 12416589989) (lf 12416589989)) (node (lf 130306155323595) (lf 1026932871938015290) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500755045) (lf 134704134553680) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 8855446047466539712540) (lf 11879702701) (lf 11879702701)) (node (lf 5704933443) (lf 1026943867054456896) (lf 5704933443) (lf 5704933443)) (node (lf 141303419363537) (lf 855780690384781320) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1261025489527668744) (lf 1144014369970962486) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136901614297269) (lf 8855473077860397006892) (lf 136901614297269) (lf 136901614297269)) (node (lf 2039961) (lf 9150593986731289870426) (lf 2039961) (lf 2039961)) (node (lf 2105565) (lf 6125039689778361270292) (lf 2105565) (lf 2105565))) (node (node (lf 87046201075363972919787536) (lf 702645109048705048) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 8855473082258443518004) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 1103503964429336596) (lf 15101321377) (lf 15101321377)) (node (lf 3227927) (lf 7453340372176197894166) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 936849887898239002) (lf 548883)) (node (lf 11476983971) (lf 9371756720948718764056) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1026920777310011446) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 134702523744288) (lf 1892579) (lf 1892579))) (node (node (lf 918828892453707908) (lf 3391835) (lf 999895881279586352) (lf 918828892453707908)) (node (lf 3288703013) (lf 810733699129049116) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 1117012562409111610) (lf 7449747535) (lf 7449747535)) (node (lf 1941709) (lf 1103512764549021776) (lf 1941709) (lf 1941709))) (node (node (lf 117110136283283) (lf 954846692946640920) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8855247897879028072492) (lf 1482805) (lf 1482805)) (node (lf 186922681532436) (lf 9150593979034708475980) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007251) (lf 6124985642184786214924) (lf 2007251) (lf 2007251))) (node (node (lf 14631002258) (lf 123154362794048) (lf 14631002258) (lf 14631002258)) (node (lf 368669) (lf 1008905279020417076) (lf 368669) (lf 368669)) (node (lf 14832853149) (lf 9372063005305799114848) (lf 14832853149) (lf 14832853149)) (node (lf 1153061708849987774) (lf 7231979442191768993812) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 8781397864592202580000) (lf 2483101701)) (node (lf 11611185285) (lf 981868287690801176) (lf 11611185285) (lf 11611185285)) (node (lf 14027382981) (lf 8855419040162426601526) (lf 14027382981) (lf 14027382981)) (node (lf 9003074083391570215076) (lf 134701181108260) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187857) (lf 3359079) (lf 114361558171728) (lf 1187857)) (node (lf 3288719403) (lf 954848888547131420) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1144050653250650170) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143398363182) (lf 720658405899026440) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1237015) (lf 94562295316491) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 1080958476085575724) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 9150611997831264501844) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 828744804203675660) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572181645) (lf 1080980467862077524) (lf 121506572181645) (lf 121506572181645)) (node (lf 17047216310) (lf 7896125296833490157620) (lf 17047216310) (lf 17047216310)) (node (lf 69825498701855) (lf 16443179016) (lf 69825498701855) (lf 69825498701855)) (node (lf 3318163) (lf 720658410730946582) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73735) (lf 3178821) (lf 7674737335355692335136) (lf 73735)) (node (lf 10847144912193109417990) (lf 9371900836136794882072) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698504387) (lf 116553870213178) (lf 14698504387) (lf 14698504387)) (node (lf 127008828350631) (lf 1103486374122078256) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14027202705) (lf 3359091) (lf 8781650087062056714310) (lf 14027202705)) (node (lf 16040452267) (lf 1116978477548437532) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 1144030862041055296) (lf 14027432081) (lf 14027432081)) (node (lf 140203773452463) (lf 792723697592205320) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841239) (lf 8855392013067104190508) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711868629) (lf 8486529212276024311894) (lf 16711868629) (lf 16711868629)) (node (lf 16577781943) (lf 855760901994168332) (lf 16577781943) (lf 16577781943))) (node (node (lf 1318945) (lf 1080987064931844192) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 9371909858729212428340) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479630) (lf 1103486371706159116) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326221) (lf 7305676347593705472022) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155085) (lf 3211601) (lf 999900283486847014) (lf 1155085)) (node (lf 12349391012) (lf 9150611964845915668504) (lf 12349391012) (lf 12349391012)) (node (lf 121509793849485) (lf 1144026463994478650) (lf 121509793849485) (lf 121509793849485)) (node (lf 1621361843598311524) (lf 1103489673596534846) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 8855464061865049227292) (lf 16174686381) (lf 16174686381)) (node (lf 14430150867) (lf 1144037459110920256) (lf 14430150867) (lf 14430150867)) (node (lf 141303419117745) (lf 107764488110088) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780631) (lf 116557292929082) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 9372062976718496792620) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 9150612001129799385178) (lf 52232909840411) (lf 52232909840411)) (node (lf 140753864851676) (lf 7674566191972782178324) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 123705863905425) (lf 8486204919017992585240) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953940561512599404548) (lf 100059853570102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101305041) (lf 1103472078725873686) (lf 15101305041) (lf 15101305041)) (node (lf 3408153) (lf 7674728322658879438870) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7010501426313609642016) (lf 1204357)) (node (lf 1351717) (lf 8264961083723387158552) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 1144014369366474806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859747) (lf 1103492970118201376) (lf 1859747) (lf 1859747))) (node (node (lf 253963) (lf 3277151) (lf 999903583229689918) (lf 253963)) (node (lf 97318390292621) (lf 8412526031313100505116) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1080987063388209210) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 738667307118723080) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516071190661) (lf 1035911486239457304) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 819749694476828716) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295802005) (lf 9150611993433217990732) (lf 14295802005) (lf 14295802005)) (node (lf 2023603) (lf 7010429357724455305228) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 126450682822667) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 1116991671687921716) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 9372026978707803340900) (lf 14832804045) (lf 14832804045)) (node (lf 17249067249) (lf 8191210134026410508308) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 882806692772347936) (lf 4630618117)) (node (lf 15369281669) (lf 1080947480969347096) (lf 15369281669) (lf 15369281669)) (node (lf 13960265924) (lf 9150593966940080570422) (lf 13960265924) (lf 13960265924)) (node (lf 57731273482279) (lf 1103486373450989606) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 5435957261) (lf 3309929) (lf 130854232637544) (lf 5435957261)) (node (lf 3154468903) (lf 1035913683047759900) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 1026932871938015296) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 855766396733407240) (lf 17114734831) (lf 17114734831))) (node (node (lf 47830836387863) (lf 1116987274648551468) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 954857684640202796) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577650887) (lf 9150666041026793046100) (lf 16577650887) (lf 16577650887)) (node (lf 8523800631) (lf 7674521151578461880332) (lf 8523800631) (lf 8523800631))) (node (node (lf 990878240020267148) (lf 1008923973335646294) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592305) (lf 7896161325630509187124) (lf 4362592305) (lf 4362592305)) (node (lf 105784551419033653416149022) (lf 134703730999304) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 6493992586751244533782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3162439) (lf 855785095276511268) (lf 1237127)) (node (lf 12282355879) (lf 8486466127796380549144) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 125351036977210) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 1103496269726875696) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8855392004271011168284) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 1035945568885194816) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 891803990382395400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 963870384875814966) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 9150548925446248644652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761433) (lf 8855473100950141190230) (lf 1761433) (lf 1761433)) (node (lf 206716307161192) (lf 6493929535256949604372) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53328528777233) (lf 1117019160485757030) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 8412724202890844700724) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 1103469879568367636) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260687) (lf 855785094336987158) (lf 3260687) (lf 3260687)))) (node (node (node (lf 86321394720901) (lf 3375445) (lf 7453376409769309945894) (lf 86321394720901)) (node (lf 32438613270563) (lf 9372062965723380514840) (lf 32438613270563) (lf 32438613270563)) (node (lf 130306155323533) (lf 1035944469373550650) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906463915) (lf 134702925938750) (lf 15906463915) (lf 15906463915))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 9150666010240467468316) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1144039658134208576) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107209818288) (lf 12348882952) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12416458905) (lf 123154362794042) (lf 12416458905) (lf 12416458905)) (node (lf 34638576115755) (lf 7822239241346715402292) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610379350219) (lf 9371981937213971415130) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884563640382) (lf 828753600833699860) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 123156108116112) (lf 774702702684110872) (lf 123156108116112) (lf 123156108116112)) (node (lf 14295802051) (lf 981884780365168694) (lf 14295802051) (lf 14295802051)) (node (lf 17248821409) (lf 134702523662358) (lf 17248821409) (lf 17248821409)) (node (lf 3195163) (lf 891795196571336726) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 936831192845123606) (lf 286725)) (node (lf 2886000675) (lf 810731500105793560) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 1116992771199549494) (lf 13758931077) (lf 13758931077)) (node (lf 6778806307) (lf 1103478676064174106) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293049477) (lf 3539285) (lf 999890383721447462) (lf 95118293049477)) (node (lf 11745452195) (lf 7527046286976412385308) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 1026938369496236090) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723248842) (lf 1103503967784779846) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 46732801122309) (lf 117656804573195) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691405331) (lf 810742495222071340) (lf 3691405331) (lf 3691405331)) (node (lf 8043744303020015894674) (lf 1144046255204073536) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974899) (lf 1071961172301299720) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 136348502523962) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483373) (lf 9150404814656219037748) (lf 483373) (lf 483373)) (node (lf 999920078253867210) (lf 8855464099248444571744) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 141304358756543) (lf 7674611227969055965204) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335443) (lf 3244331) (lf 828753601639006240) (lf 1335443)) (node (lf 11611185315) (lf 963853888912834584) (lf 11611185315) (lf 11611185315)) (node (lf 14430036163) (lf 9150539923744552026166) (lf 14430036163) (lf 14430036163)) (node (lf 13134550210374361710628) (lf 1103475378200330276) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187975) (lf 3440993) (lf 936857586492899398) (lf 1187975)) (node (lf 130304007577741) (lf 819740897981153308) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 1117018059967332410) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 747678904554258440) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283269) (lf 85765799510023) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 918828887084318764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 8265105231896812109908) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040053) (lf 8191020978444014092300) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397517) (lf 1008918475777507404) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216672799) (lf 981883680853590068) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034775) (lf 134699569741832) (lf 53332690034775) (lf 53332690034775)) (node (lf 1157564758855909600) (lf 828747003898052630) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 11074117765) (lf 3178813) (lf 1071957877122252832) (lf 11074117765)) (node (lf 1368103) (lf 8855355973274968883224) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 9371972910223507357750) (lf 120410416455883) (lf 120410416455883)) (node (lf 56631493189671) (lf 1103503965637296166) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5436088337) (lf 3285391) (lf 909831585313407038) (lf 5436088337)) (node (lf 7449600047) (lf 954848888547180572) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078755344) (lf 963886874261880896) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203907735727) (lf 101165807435784) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517438318590189256710) (lf 98960341893131) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 1035922479140831276) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 8855419057754612645974) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 7305658327697637818380) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375612447) (lf 1144031962157006934) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 9371900851529957670964) (lf 1597507) (lf 1597507)) (node (lf 140202833862871) (lf 1103463281961631756) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260681) (lf 7231871356900223533078) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1188959098322862084) (lf 3342663) (lf 828755801064947750) (lf 1188959098322862084)) (node (lf 11879637157) (lf 9371927857734559154200) (lf 11879637157) (lf 11879637157)) (node (lf 1495237412451287052) (lf 963882476215304250) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108016365720617126) (lf 134703329247300) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013707411) (lf 3473785) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 9150548916650155622428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1026940568519524416) (lf 1728595) (lf 1728595)) (node (lf 1657386792661942320) (lf 1071947978161569800) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1261025489527685140) (lf 1080963975187660854) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653868811560468630) (lf 8855464070661142249516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711852185) (lf 8412724223781565628506) (lf 16711852185) (lf 16711852185)) (node (lf 1153058410315284664) (lf 7674521155976508391444) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87045020344130017658339344) (lf 6346382606463792283672) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8338874188302428700867) (lf 8855464075059188760628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 1103486372243030036) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227925) (lf 101165136936982) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3178789) (lf 828753601236353050) (lf 286731)) (node (lf 11476967587) (lf 8412526029114077249560) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 963870381587300406) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876195) (lf 1103473178908606496) (lf 1876195) (lf 1876195))) (node (node (lf 774704907479523460) (lf 3490135) (lf 855785096081817648) (lf 774704907479523460)) (node (lf 26941055131661) (lf 9150359765465805717532) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1144031961552699450) (lf 5436465227) (lf 5436465227)) (node (lf 130857051963562) (lf 1103503968053215306) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 99516071190675) (lf 819738704125280280) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 186922681647124) (lf 9371909871923351961676) (lf 186922681647124) (lf 186922681647124)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120407060603027) (lf 117656804573248) (lf 120407060603027) (lf 120407060603027)) (node (lf 532509) (lf 954862082686664756) (lf 532509) (lf 532509)) (node (lf 15101305051) (lf 9371981940512506298464) (lf 15101305051) (lf 15101305051)) (node (lf 140203773386943) (lf 936849887495585812) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3244337) (lf 7674593220167616217120) (lf 1089541)) (node (lf 125905692565667) (lf 1143997876692008984) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909063) (lf 8855401025763917086774) (lf 15503909063) (lf 15503909063)) (node (lf 1099008066820260036) (lf 1103489671851704356) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1695879) (lf 3391845) (lf 936859785516154954) (lf 1695879)) (node (lf 1062944631225090188) (lf 9371765730346996776988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 1144040757645852730) (lf 16040714443) (lf 16040714443)) (node (lf 69826438291503) (lf 891794094777597960) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230218758660702340) (lf 963856091224653852) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307680295) (lf 1008900880973905964) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104422856248573974) (lf 9371954912317672259668) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023543) (lf 6124994649384040972300) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 1008922873824018516) (lf 88521223348365) (lf 88521223348365)) (node (lf 96114251522628260181950494) (lf 1080962874132135988) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701911) (lf 134701180551176) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227907) (lf 7010483406417541988374) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 855771897110446112) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 8412670144302153367576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698520779) (lf 9372026953419035902006) (lf 14698520779) (lf 14698520779)) (node (lf 108203214755541699262988326) (lf 134702523826218) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14026940557) (lf 3408241) (lf 1071961172301643838) (lf 14026940557)) (node (lf 16040468655) (lf 1026906483658850332) (lf 16040468655) (lf 16040468655)) (node (lf 16174948559) (lf 1035944469373550656) (lf 16174948559) (lf 16174948559)) (node (lf 17114718415) (lf 999887084514967560) (lf 17114718415) (lf 17114718415))) (node (node (lf 118209782161559) (lf 1035926877187244039) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 8855446079352376918102) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 909828289194442764) (lf 17114783959) (lf 17114783959))) (node (node (lf 4228112407) (lf 1117012563415990362) (lf 4228112407) (lf 4228112407)) (node (lf 6644342851) (lf 8486466143189543338036) (lf 6644342851) (lf 6644342851)) (node (lf 140202699579599) (lf 1103475376589717516) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195149) (lf 747680008495218710) (lf 3195149) (lf 3195149)))) (node (node (node (lf 221195) (lf 3342667) (lf 891813892429758502) (lf 221195)) (node (lf 101166882275492) (lf 9371954879332323426328) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724082829) (lf 1035940071326974010) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642343) (lf 134705074077790) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 9150593952646429409308) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 1035951066443415616) (lf 5704933395) (lf 5704933395)) (node (lf 141303419363505) (lf 936845484885409800) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929301) (lf 4295442439) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639129) (lf 9150620983040286703660) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867253227672) (lf 9371954915616207143002) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2007277) (lf 828750302298767380) (lf 2007277) (lf 2007277))) (node (node (lf 88521223381137) (lf 7895909108658213191704) (lf 88521223381137) (lf 88521223381137)) (node (lf 55530505150469) (lf 9150620987438333214772) (lf 55530505150469) (lf 55530505150469)) (node (lf 141302345490641) (lf 134700107366420) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277079) (lf 7674701301061115166742) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548899) (lf 3162407) (lf 8191210137324945391642) (lf 548899)) (node (lf 12013887651) (lf 819738698957897752) (lf 12013887651) (lf 12013887651)) (node (lf 56630687883331) (lf 1035927976698970166) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 1103486373048336416) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 3440987) (lf 891817192172601406) (lf 253969)) (node (lf 26941055082509) (lf 7822230220953321111580) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1144034160575987770) (lf 5302214727) (lf 5302214727)) (node (lf 1941677) (lf 134705073422430) (lf 1941677) (lf 1941677))) (node (node (lf 86321931657349) (lf 963853892201398296) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557072917) (lf 9150395803058917769260) (lf 3557072917) (lf 3557072917)) (node (lf 14295916693) (lf 9371954907919625748556) (lf 14295916693) (lf 14295916693)) (node (lf 2007219) (lf 6272559594774731063308) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 123151745286155) (lf 1286173) (lf 1286173)) (node (lf 11658630516849915559964) (lf 1026919677798334516) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15101305045) (lf 8855473108646722584676) (lf 15101305045) (lf 15101305045)) (node (lf 1153061708313116862) (lf 7305766418486741418004) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 7010555469509138186272) (lf 4630585349)) (node (lf 15369347237) (lf 1008889885857677336) (lf 15369347237) (lf 15369347237)) (node (lf 1630405) (lf 9150566945342316298294) (lf 1630405) (lf 1630405)) (node (lf 1099008066820014244) (lf 1103512761596231716) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1140957193) (lf 3457383) (lf 1071971072872398928) (lf 1140957193)) (node (lf 3288719399) (lf 963856087936090140) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 963882476215304256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361578709332299202606) (lf 747680004065902600) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 30238247673875) (lf 954857688062918700) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437260579116744491030) (lf 1116987273641410604) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967038151) (lf 9371972926716181774420) (lf 14967038151) (lf 14967038151)) (node (lf 8121147447) (lf 7231799293808627335180) (lf 8121147447) (lf 8121147447))) (node (node (lf 720662262378037388) (lf 1117009264881107028) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17047216302) (lf 8412634130898297126964) (lf 17047216302) (lf 17047216302)) (node (lf 52232909938767) (lf 134702925594632) (lf 52232909938767) (lf 52232909938767)) (node (lf 3449251) (lf 8781370837496880168982) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3195205) (lf 7674755349754201849888) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8043744270026546003992) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 117653516058682) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135805726941383) (lf 1103489672657010736) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 936845490254913676) (lf 3391859) (lf 1071965570348154950) (lf 936845490254913676)) (node (lf 12819226791) (lf 1144000075715313692) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353741) (lf 981902372551442496) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762097385646) (lf 101166075904008) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7896026202252887867526) (lf 100064618299446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 9371900847131911159852) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843415) (lf 8855464093750886432854) (lf 1843415) (lf 1843415)) (node (lf 16577650871) (lf 5682272796012252938260) (lf 16577650871) (lf 16577650871))) (node (node (lf 35736342749209) (lf 1117015861950873696) (lf 35736342749209) (lf 35736342749209)) (node (lf 13624713411) (lf 8265123228703135580212) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621446862) (lf 1103496267310956556) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162383) (lf 7674611229068567592982) (lf 3162383) (lf 3162383)))) (node (node (node (lf 80999653353768227677749252) (lf 3244369) (lf 101166210678822) (lf 80999653353768227677749252)) (node (lf 12349472934) (lf 9371972893730832941080) (lf 12349472934) (lf 12349472934)) (node (lf 130305886871693) (lf 963886874261880890) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621361844068098150) (lf 1103490773108179006) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 9150611967044938924060) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 1035953265466703936) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837136) (lf 108863999754248) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12416393367) (lf 117656804573242) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 819754092120686644) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275530) (lf 9371972930014716657754) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2089087) (lf 8191075026037589147668) (lf 2089087) (lf 2089087))) (node (node (lf 88521156264080) (lf 8855139800492854706200) (lf 88521156264080) (lf 88521156264080)) (node (lf 11953940565910645915652) (lf 918834384642457654) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101304993) (lf 1103473178237517846) (lf 15101304993) (lf 15101304993)) (node (lf 3490073) (lf 8191237156723686408214) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7305649331493499338784) (lf 1335429)) (node (lf 55528894341157) (lf 8855256894083166552088) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504384708614) (lf 7822338321638029361206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 1103496268653133856) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 3318163) (lf 104465953521726) (lf 385055)) (node (lf 95119232770189) (lf 8486313007608072929308) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1117015860944044090) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 747674506507681800) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136316053) (lf 1080947482513244184) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7822239236948668891180) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 8855473095452583051340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 131950455947328) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 1144013269854797876) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832803997) (lf 9372063007504822370404) (lf 14832803997) (lf 14832803997)) (node (lf 17249067233) (lf 855765300040679444) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 891813892027105312) (lf 2483200005)) (node (lf 99517413499013) (lf 1116976278525181976) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 61029942616135) (lf 1103489671985922086) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 3342697) (lf 7674728344649111994430) (lf 2214731785)) (node (lf 4228243499) (lf 1080949679992553500) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395921) (lf 1035940071326974016) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 891795194289242120) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447000599) (lf 819754097288069172) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503480342) (lf 963864884029161516) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430036119) (lf 9372062998708729348180) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 675616916899020812) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889489035404) (lf 1026938371845161046) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592289) (lf 8265096207105371308084) (lf 4362592289) (lf 4362592289)) (node (lf 105785658228184424664121374) (lf 134704133701640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3383707) (lf 828752501456273430) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3211591) (lf 7305766427282834440228) (lf 1368199)) (node (lf 15503581351) (lf 9150548914451132366872) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 126450682822714) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846534) (lf 1103503966308384816) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 9150539909450900865052) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206673) (lf 1080981565829988416) (lf 15101206673) (lf 15101206673)) (node (lf 62129856716849) (lf 909818389160312840) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768341) (lf 981884783385329718) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 8412724198492798189612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843413) (lf 9371981935014948159574) (lf 1843413) (lf 1843413)) (node (lf 206716307161192) (lf 828744804740546580) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53330676293661) (lf 1144040758250029158) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 8486511179185817124916) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 1103472078591655956) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293455) (lf 882806692101259286) (lf 3293455) (lf 3293455)))) (node (node (node (lf 95117487743109) (lf 3391829) (lf 7674737338654227218470) (lf 95117487743109)) (node (lf 10994466657705893576714) (lf 6641602571436743295004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886822541) (lf 1080980466318344250) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040878283) (lf 1103490773510832196) (lf 16040878283) (lf 16040878283))) (node (node (lf 46731190542357) (lf 83571943604235) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 9372026939125384740892) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1080990361923141696) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731607728) (lf 130854232637448) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 828750302635278484) (lf 125353386082362) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 34638576050203) (lf 7896026217641687826484) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 9150666044325327929434) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884563509310) (lf 7305658332095684329492) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 123156108083344) (lf 774702703086764056) (lf 123156108083344) (lf 123156108083344)) (node (lf 15369543875) (lf 1008906378532044854) (lf 15369543875) (lf 15369543875)) (node (lf 9445746397716005126304) (lf 1103486372377247766) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244315) (lf 8781541974282720559126) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 548869) (lf 3244321) (lf 999881587628425238) (lf 548869)) (node (lf 3422871587) (lf 7527082313574408159256) (lf 3422871587) (lf 3422871587)) (node (lf 15369674949) (lf 1144014369366425654) (lf 15369674949) (lf 15369674949)) (node (lf 6913024067) (lf 134702523695130) (lf 6913024067) (lf 6913024067))) (node (node (lf 112710479093893) (lf 3359063) (lf 8781650069469870669862) (lf 112710479093893)) (node (lf 95669055742114) (lf 7822194192156302082076) (lf 95669055742114) (lf 95669055742114)) (node (lf 8707854107422429315212) (lf 1035945568885194810) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723248810) (lf 134703462809670) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 83417800140907063963435012) (lf 123154362793995) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92484965266054652776169490) (lf 7527082324569524437036) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1744981) (lf 1144050653250650176) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 108858631045128) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 139647037456442) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483357) (lf 9371765743541136310324) (lf 483357) (lf 483357)) (node (lf 999920078253867162) (lf 9150612004428334268512) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204310388959) (lf 7010555462912068419604) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1597587) (lf 3309867) (lf 7231871362397781671968) (lf 1597587)) (node (lf 12148056227) (lf 981868287690752024) (lf 12148056227) (lf 12148056227)) (node (lf 15503777987) (lf 9371900852629469298742) (lf 15503777987) (lf 15503777987)) (node (lf 1603336999258325028) (lf 1103478676735262756) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1433745) (lf 3490145) (lf 999907981276201030) (lf 1433745)) (node (lf 130303739076749) (lf 819740898383806492) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1144039658134208570) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897071) (lf 792714901499052040) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6641530511650192507012) (lf 85770967138332) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1098977826827436180) (lf 954857684640153644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422856248672326) (lf 9150548947436481200212) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007269) (lf 666609717644263436) (lf 2007269) (lf 2007269))) (node (node (lf 121506840682651) (lf 1035940073541779532) (lf 121506840682651) (lf 121506840682651)) (node (lf 96111964126363120197550110) (lf 1008905279020466228) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034767) (lf 134700106678280) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162371) (lf 7305604289999667413014) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3277117) (lf 7305766425083811184672) (lf 13221601413)) (node (lf 56628003266595) (lf 9150503878454858579992) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893214411) (lf 8855473083357955145782) (lf 13893214411) (lf 13893214411)) (node (lf 61029808136231) (lf 134701315325990) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5436219409) (lf 3309935) (lf 936853183077679166) (lf 5436219409)) (node (lf 11879702699) (lf 963856087936139292) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 981901273039798336) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718439) (lf 855771894291628040) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546408279848181766) (lf 954862086109429812) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 1080958476085624876) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 9150566962934502342742) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130775) (lf 8191102043237306908684) (lf 16712130775) (lf 16712130775))) (node (node (lf 2080595991) (lf 1144031961552699403) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8043744285419708792884) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 1103464381473275916) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188963496369373188) (lf 3162443) (lf 828759099599880230) (lf 1188963496369373188)) (node (lf 12416508069) (lf 8412724187497681911832) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082885) (lf 981896874993221690) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 134703463465030) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161191059) (lf 3506553) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 8412724189696705167388) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 1080983764853276736) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792259289136) (lf 792726996127137800) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1261021641035644936) (lf 1080963973643681803) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416639157) (lf 9150611975841031946284) (lf 12416639157) (lf 12416639157)) (node (lf 2040033) (lf 8486511200076538052698) (lf 2040033) (lf 2040033)) (node (lf 2105589) (lf 8191029990041315360788) (lf 2105589) (lf 2105589))) (node (node (lf 87046200935750735069642768) (lf 6641530511643681980440) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 9150611980239078457396) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1103490770289606676) (lf 15101321425) (lf 15101321425)) (node (lf 3162391) (lf 1071957876451164182) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 7305658335394219212826) (lf 548875)) (node (lf 12013838499) (lf 8486313005409049673752) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 981884780365217846) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 1103475377931894816) (lf 15369789635) (lf 15369789635))) (node (node (lf 918820095555379332) (lf 3539287) (lf 855780693203468336) (lf 918820095555379332)) (node (lf 24741897609229) (lf 6715425576528734748700) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1008926169741606970) (lf 5436465223) (lf 5436465223)) (node (lf 1974509) (lf 134703731245130) (lf 1974509) (lf 1974509))) (node (node (lf 99516339626131) (lf 83571943882776) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 8412526040109193527340) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 9150566957436944203852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023669) (lf 5903624713299868942348) (lf 2023669) (lf 2023669))) (node (node (lf 10470252690) (lf 119855827861568) (lf 10470252690) (lf 10470252690)) (node (lf 434221) (lf 963869282075623476) (lf 434221) (lf 434221)) (node (lf 14832853205) (lf 9150666047623862812768) (lf 14832853205) (lf 14832853205)) (node (lf 1153061708850118878) (lf 999900282278887444) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 872488965) (lf 3260721) (lf 8191102054232423186464) (lf 872488965)) (node (lf 125906229436579) (lf 918817891968090136) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 9150548930943806783542) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008066820260004) (lf 1103490771363348516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695919) (lf 3457381) (lf 999910180299456586) (lf 1695919)) (node (lf 1062946280693858444) (lf 85766202408988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 1117024657037197370) (lf 14966972615) (lf 14966972615)) (node (lf 13503584177088541540430) (lf 999880487445102600) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 7822230220957683957892) (lf 1008892087498440732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680279) (lf 1026915279751823404) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038389123694614) (lf 8486529211176512684116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523817079) (lf 6272568601973985820684) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506840682645) (lf 1026937272333533268) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200551833775) (lf 1116991671687970868) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001951) (lf 134701314785288) (lf 53332690001951) (lf 53332690001951)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619)))) (node (node (node (lf 882795696851353733) (lf 3522881) (lf 8781505950983259668512) (lf 882795696851353733)) (node (lf 10847144907794593103878) (lf 8486457120597125791768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198019) (lf 9372062982216054931510) (lf 13893198019) (lf 13893198019)) (node (lf 131407143526599) (lf 134701583761450) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879587985) (lf 3457393) (lf 8191291226307494019142) (lf 11879587985)) (node (lf 11745452199) (lf 1035913683047809052) (lf 11745452199) (lf 11745452199)) (node (lf 15101206733) (lf 1080980466318344256) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 87967909806088) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 1035926879402246196) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 7896161321232462676012) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783927) (lf 936849886958714892) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375596055) (lf 1026943869403299936) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 8855401024664405458996) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 1103478675124649996) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244301) (lf 6494019608349008805910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 352267) (lf 3391821) (lf 909828290939273254) (lf 352267)) (node (lf 101166882275492) (lf 8486529178191163850776) (lf 101166882275492) (lf 101166882275492)) (node (lf 130305886871749) (lf 1080976068271767610) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642341) (lf 16443179112) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 9371954881531346681884) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 1080987063388209216) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 96764002959368) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893333) (lf 9060220986) (lf 10268893333) (lf 10268893333)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 2007261) (lf 7010483405318030360596) (lf 2007261) (lf 2007261))) (node (node (lf 123705863938201) (lf 8264843990133075312664) (lf 123705863938201) (lf 123705863938201)) (node (lf 55531042021381) (lf 9150666023434607001652) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025113761) (lf 1103512760522489876) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293463) (lf 855766399552307222) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 6125057710773940551712) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 819738699360550936) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 1080963973643763766) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 1103489671583268896) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 3162463) (lf 909831590682116158) (lf 385041)) (node (lf 3288702989) (lf 7896017197248293535772) (lf 3288702989) (lf 3288702989)) (node (lf 6375989323) (lf 1026943867054456890) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 134706147213416) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339658901) (lf 1008889888475185176) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 9371756731943835041836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 8486529206778466173004) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 125353386082368) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1035926877187293236) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 9371981942711529554020) (lf 15101305037) (lf 15101305037)) (node (lf 1148553160883421374) (lf 7453340371076686266388) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 8781442900588476366880) (lf 1409392645)) (node (lf 12148056197) (lf 1026904284635594776) (lf 12148056197) (lf 12148056197)) (node (lf 1712327) (lf 8412724203990356328502) (lf 1712327) (lf 1712327)) (node (lf 1892455) (lf 1103478676869480486) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3178857) (lf 122058139566174) (lf 2214731789)) (node (lf 4228259887) (lf 1008892084880883740) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 981896874993221696) (lf 1712209) (lf 1712209)) (node (lf 13503584176538181550126) (lf 792716001010696200) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 47830433718291) (lf 963864887317676076) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578662) (lf 1144008871808286764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716439) (lf 8855473099850629562452) (lf 16577716439) (lf 16577716439)) (node (lf 8523800679) (lf 7305586270103599759372) (lf 8523800679) (lf 8523800679))) (node (node (lf 990879889489084564) (lf 1144030862645379156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 139650796011694) (lf 9150503893848021368884) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825364451415) (lf 134703328296968) (lf 69825364451415) (lf 69825364451415)) (node (lf 3482023) (lf 6125057705276382412822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 3227973) (lf 828753601907441700) (lf 319495)) (node (lf 12282290339) (lf 8265105198911463276568) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 119852807749690) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 1103490772168654896) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1204243) (lf 3424627) (lf 999913473465630800) (lf 1204243)) (node (lf 16040452263) (lf 9150503880653881835548) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556881) (lf 1008923970718318656) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 101166210138120) (lf 1974385) (lf 1974385))) (node (node (lf 963870386017198214) (lf 100064618348598) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505322663) (lf 8043744281021662281772) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950551) (lf 9150611998930776129622) (lf 16711950551) (lf 16711950551)) (node (lf 9372063017957162926262) (lf 5903633724897170210836) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 35736342732825) (lf 1144037459715145824) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 8412697181293080428596) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088654) (lf 134699570495500) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211535) (lf 7305703369191469744150) (lf 3211535) (lf 3211535)))) (node (node (node (lf 81000833945388945089052676) (lf 3293521) (lf 1071957877524906022) (lf 81000833945388945089052676)) (node (lf 12349472932) (lf 8855473066865280729112) (lf 12349472932) (lf 12349472932)) (node (lf 114912724033677) (lf 1008922871206674490) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960203) (lf 1103496270666399806) (lf 16040960203) (lf 16040960203))) (node (node (lf 46730922074131) (lf 3441023) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174686353) (lf 9371972895929856196636) (lf 16174686353) (lf 16174686353)) (node (lf 14295916739) (lf 1080989262411497536) (lf 14295916739) (lf 14295916739)) (node (lf 1153054011731837104) (lf 114361557975048) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805780629) (lf 117653516009483) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424628740248) (lf 819754092523339828) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1558297154224275482) (lf 8855473103149164445786) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 69826438225983) (lf 720657311219318804) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1008894837687255184) (lf 9150287705672744402968) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 11953940565911115702276) (lf 954863182198292534) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17248821457) (lf 1103475377260806166) (lf 17248821457) (lf 17248821457)) (node (lf 3522841) (lf 7674737329858134196246) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 7674584212968361459744) (lf 1597573)) (node (lf 10773132750418740527108) (lf 9371765728147973521432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736550504854511622) (lf 9150503894947532996662) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 57731139018789) (lf 1103503965234642976) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 3342687) (lf 909834889216999492) (lf 647199)) (node (lf 130303739125925) (lf 8855247889082935050268) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 1144037459110920250) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 765688905285599240) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 1116976279532273688) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 9150404810258172526636) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9150621000632472748108) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 2214830101) (lf 136348502523968) (lf 2214830101) (lf 2214830101)) (node (lf 34638576148527) (lf 918833285130879028) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 9372026979807314968678) (lf 14832738461) (lf 14832738461)) (node (lf 17249018097) (lf 8781505944386189901844) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 936849888300892192) (lf 4630683653)) (node (lf 125906229502117) (lf 1143997876692058136) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 8486529194683838267446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616103) (lf 1103490771497566246) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 3162479) (lf 882809987549134910) (lf 3288473609)) (node (lf 7449468971) (lf 1116978477548388380) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 1080976068271767616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175194287) (lf 999881586956746760) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832446984211) (lf 98965106671668) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091763) (lf 981879282807078956) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577650839) (lf 8265123247394833252438) (lf 16577650839) (lf 16577650839)) (node (lf 7986798647) (lf 6125039685380314759180) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 1035945571099918422) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 8486457135990288580660) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 134705073340424) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178761) (lf 7305649325995941199894) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3227975) (lf 7674701308757696561188) (lf 1630343)) (node (lf 15503646887) (lf 9371909843336049639448) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 131948912050234) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846502) (lf 134701986414640) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5570224147) (lf 3408249) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446957) (lf 9371900838335818137628) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948497) (lf 1117010363385823296) (lf 16174948497) (lf 16174948497)) (node (lf 62129454063665) (lf 936839987327189000) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13745439023113) (lf 1008906381149601846) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 9150593961442522431532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950549) (lf 9150666042126304673878) (lf 16711950549) (lf 16711950549)) (node (lf 25233924214) (lf 7231799298206673846292) (lf 25233924214) (lf 25233924214))) (node (node (lf 35736342700049) (lf 1117024657037197319) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235342531) (lf 8855446060660679245876) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818464) (lf 1103473178103300116) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326223) (lf 891813891356016662) (lf 3326223) (lf 3326223)))) (node (node (node (lf 95118293082253) (lf 3424597) (lf 8191246172719034187814) (lf 95118293082253)) (node (lf 10994520702000933650442) (lf 6715389547731715719196) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854109071898132676) (lf 1117009263874179130) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040878251) (lf 1103503967650562116) (lf 16040878251) (lf 16040878251))) (node (node (lf 46730922074117) (lf 100064618266635) (lf 46730922074117) (lf 46730922074117)) (node (lf 3959857203) (lf 9372062967922403770396) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1117019159478976576) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011597390000) (lf 936853181466918920) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1269787) (lf 126452897726522) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 8412535051706494795828) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066955) (lf 9372026973210245202010) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720444884026638398) (lf 8191102047635353419796) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1335331) (lf 9150359763266782461976) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1026920777309962294) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 7674755344256643710998) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p39294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199a127c057049d495e1c28aae8fb71f6c051525581a6494e25180b0a4a3034c927c4a501614936552839d155d492e25880b0a4930bbc05852478aaa07f2922c6dd0981490e1df81e4a4830bc4058523f80de470a91ec85b0f7d48ee1b6835ca4730f3c221519da33a028a91bc2bb22e148d60699230a4672174434c8ed10d148c616380b08fab014c05187d511d61efc032800522e548be17a80b0a45b011c047519f8eee170242fc0a3233e05123ecc0a30faa1f6447588db0f7e217c03180070831481e05187d50fb223ac46d87bf10be481c20c522b86aa0ee2914c05d059202c2911c1c900da488a913c4a50bad4896198917ea4470374910c3312385487e1dd82e6a43b0cac1dc521b805e01e290cc0bf092a1eba8d8c48d00a646c290bc0530835485605f849b0c821eba909c0a30faa23ac43884c0a423014c00380628fbf1f7c051520980a64822907c05302c20512883c5db220d48363e188748f5f014c3d751f1814614948f851e582c24792905c7d5014545a68b482e6a413028c3ea88eb0f7e01928b9d173049d481e003806491ab23bc46a870ca3fb014c8fe52058f8620b2901d16700d1480605e91ff80a601a28fec03300c147ee0b080bd056a45fa8fcc053232d47de029803500c547d61df82e6a34f176c261517f80a6469c44e881d049a0044002917ea34f014c3e387ef234d46768ce8252a313005c05191890f55209e44e8826a3e7016c29c815290af236c42b51f18fbe107c432c84d10c9205640a80a28faf1f5c051518b86fa028c8c58184a20f028c26191070fa91f8e0188053017a065c03187e3020d47be8e381e4a3db014c05a807500c647ae3e187cea3d313bc2d28576a3cf16946c4484391de210a8f2c053017a07040f281430fd6201a3e9c879109a1f4a8dec0cb054646f23d8c89d0f61478e216854ea3c313a48b147b98f72220a8efd1290bbd4776397875c912723bc44948e191c623823eec7dd0145476e44688a911f521f6477887ca3b3135437d51d78e7216b43be51d58cd643e28e9c477012123c647988f122b11f8e3f188ed0f81474625380b0a39f12cc2e951cd80b60d1c0a8482381464624411482191d620828e5c2050c8e09528e4c8db1031471e40387c391b61f0a8e2c16103c9470e02a80a3233e05228d1c82323460b923e6c8ed0f9945ae8b582e4a38343b445551bf8c4645de3869177115546f6022808ca36701bc02b8205236609f440b91bb91da208a8ced19d1031466602b91b2902b1f5447587ca8f67011c04847a9902a20743d487b30f7e218c8cc51b98fb2028a3d7c0a30faa1f643d487af0f7e217c8ccd19900c946de46d885ea36b207444e8862a367081412751b1879e106a8d7c1ad03e946b61e78525084146ae06885f903f946a62f581fca34f01840018142a34b01d417087cd234723b441551a1894202c28cdd19b01451fae46d87eaa33f1fac8cec8db0fb1466e3ed9121028520c63d98830a333001c20d47e791d61f9a8cbc06122cf028c8b387be8fff23143ff519585a20ed28bdd17b1029464e0e38142a32323ac40a47fb91da1fea8c7c0a70769216e475885aa31b028c8c5c7fb231323b43eb518785960ed28c2c80503cd460e06181e50146459c402518181c205423f6c7ed118a206a8bfc14300c245f63f3917b91d61efa8bcc8ed0fc545de47988d2a2eb1ecc40e5173903a028c3d987dca2e30814126516f81d2064a8b6c2e122d7028c8b4c82922cf23ac3ea48cf814e0ee23dbc7b7119d43be877875aa1e71cbc87948418f361b043c847bb8f7621028b2c245066d458e286916191061d7c3dcc7b911cd1ef63de88f0a2bf07642ef515d829a0d828adc08109114566397877c906b23bc41a51578e56455a3dec7bd11ba1d7a8abc309064545561da9153815e17528a7d14f165d4546392879f0ec9453e1c08b42a29b44fc2ef514b8e5e1d7a8a4d11d0055451e0f185dea28b21fc28651438e761df241dc8f3107545062ee913f90fa23bc451513d827a0ce246bc8d70e1921fe471887e8feb1ee43fa513b90f6224647988908f6b1ed441f8338a2731c3444a88e311ad44de43d888791e6221a89ac59f010207c40dc51338e8204f4294513185a20a1a897c6930b22113423f48cb91e223cc465512d8eb644ae2ee912991c2238c4524d218f321d9268fc73b073a0cda68ec4e70a15346e2a4854101e517b61ed85ec9a33346468d86690cde347a68dcd210cd6347268ccd1b1a3219b468b4c6b98d631c43378c6ea24f0b9440a88eb1051449605481f6a2472184890c8c50fd9447e056802aa23b083c1088722a2371bd437f82cd223312cc058511781ce141288ac4a50b9d225e4758896a227038409451118b2e1222887c0a503f544363508772a217033c17c5109897e216c883c8eb10e1441616686d48bdb12a422a45e58bda17943b951038e5608e431a510187aa119c87fc4a108a908be120822f005543f62cf8772a1f7084c14350f98eba188c87bc8df115b23bc45650f58b2e1dca26ec65921bd132e26584dd016143ce3ae90f18ef643be46e90ed91e623c2875c7330ebd43a60788190a1cf1cd43af4abda1ce0e041c68abca1cf2b441c38c5e96a7333c1c58b52a1cb0e341c98b46a1c72b441c58a8aa1c313dc27c802aa1bf084c1678262a1bb169486dc4ef0ae9) (ReplayFast.packedGroup 6 0x12dc2f1534989ea1612917c2ed245d4d1e3878772a68b1b14058534383e202c29a0c123064d4cfe11c832088c701c403584bb08c54cf68f4889511c21d7a99dc4e90af14ce63a68796a66f015c43191b722ea46e4006824ea66b032405853338b221622998c7cd10b94cbe1e7932d883643a691e80648a8312bc2a090e90b0207c42e7532b81a2493a46dc0550a4a236c8918148a653067403a5327806a4c9605f8064a647184c34243a7856e0efc3ee8819074d4c862cc81bca63f00d420d931da47a018a2e4c5c909f6161298dc0e9031d4c663508486a1d3160487453178db218f4359531581de063a989c3bf03860182988c1cd0662050a987c53902b14c3607181a3031d4c2e05d803b08be01e295bc691256d468e1458203234546be06791aea6131bbc17c52658c364992983c02701ca039c21893058c9e195439153038b3a1dca980c43108754bfe16582f8a5fb1d3c3c743dd87be0f7439152fb90ca10628c5c06f057a462a411c06f057a0df441152f98c82019c97bd17b049d4bd60018066a5e722ec44a8574a5e31b0c3c752ef840247f4976d17b049946d68da8250a5d70c2419052e9895e10c2973c19903c94b9624888a8a5c717bc0fe52e1805e117c03192dfa3d601da96ec17103e94b6e349868aa5b31b343c752d78c1a18b296ac68f0d761a22969c05b01611bce37986f18de21dca968c0b5005e018a967c2bf23714b362cd8772a5970df415e87f910424b24008827ea5930df40e48184a58f1f0c03352c585964942961c1290262039419052c1878e106295fc6bd01614af6359884d103d49b602d926ca54f12cc95352bb86b20d4c39152b9856a18fc36d86b2a2330b6488c52b78c1a1a2a8dad1b5083d4ad63098662a38f471c0f352a78f1a4a9a959c45f00ed4ac619583b0a55f1efc03252ad819a06cc23c808ea557001c20c5127856a18fc36d9127049d4aa62928148a30b22a48c252a785b21b52952c02504854a8e087822700554a863c28772a53f0d1c1d8528fa51e0ec294ec3d308614a6e28f863708614a6688e8242a52f01948bd9236a52b00cc0325293a2ea1f1c8ff52918e561c941bb528f85b21e3a946c3c708354a2e3a6878ea5131a54154528781c20542942c4db0dfd4a0e16c924aa503134437f51a38566468c13e527f8d261dca93ec78d05b20eda93dc02501d60c8c12152798a4e223438652778f86018a8e9c0cd23a549d63e191fea4e7087c1c88074a4bb0f641eb8722a4ab0114153847d012148e60e588a8a4471e743a685c50f1d486e05f82b300660a2c101827d2366209290cc8a70bb9469605c8039052a46921b1c36302a5485e03a91b30f9d48560b09192a41f0e0c083520b849a47ee8ba87c700c947d60ad91fe86c71d541ae435b86b61c6c1b151ed84a6472e8da841aa3671f0c032406980a601a28d2c06b234945ce02b9172a33b015c8ce51ad80e248628d3c2b524291ea602c87a8875b015c1d6519f818212fa871c491234d23ce15b91f491df01c491c48ed893e467a475c2c12445238e02c91ca91b7125c8d647e381b61f8a46cc06b23d9235e0e0925c91a7017c92a48d18382483a464c1c123f5231e2479216918b01ac90d48bf857646ca032c05300c9019e029806680c7014c031418580da0612126c057049901e6035807884fb01bc13e418780da061a0c5c06d0315107602c841c8837016420d407580d601d2220c0710881106602c841888430164210441f80b2107a0c4c06d0311094602b825084ab015c12a425380ae094a0a4c0550291051602a8144828f01540a3414380aa050a21fc071087d01de035807688c312ec230427f80de09fa221c071088522f687290e29177238c46b488b91c6222a41fc8e3107d21be477886e802f236c00b481191b620423f2c8db0fc922a6475920a8f4f23ac3d3486791d622fa428c8eb10cd213e428884e8fef21443fb48a79152229a446c8a91119220e4548882916b234445a48af91a222ba419c8f3106522ce47988b2909b2134464489f909a22f244ec84d113d21e6426887890b3213442c489b913a231a42ac89d1175204e44e88128f5b23143d64847918a226a404c8c510110c1e47683068f5723b43d5484591da2152407c8ed101d1c3646c870c9067234c3864395908a0e523d6c84707290c1e4198306802f1eb400b47ab8f56005a3d3c7a7002d018605e805300c149c61be81c9057a0e9a91bc057246d464e06e80552325499e0df92669a431c94690462f8e4e18ba192c72b06490c9e395832689bb017426e426380ba098a0a8c05b02a1055e02d815682b3016c0ac415580b605520a9c05b02a518b6393862c8c6b1c9c31a46318e4e18c2319c7270c651476394851c86471cac19143298e560ca2190c72b06411d963928764a1bf017486f526f8f3a1dca936c2d923a149ae40381e4a4d3016c0b8815080c347bc030518180b605b48c0526780da036c0cb8184a4cb18640155263856e030c1df82e0a22b17bc88a4069817e01a2930c5eb03f110c602f8430a2e31a54155484b8d761e6c3ca4819913a212a1d6c2c103920df48b883ad1032236c424525f8b5a2d5a436c84d10d91fe647587f8903b01ac05c8295007201d23d8c0170f62207292ec0d902ba050a92dc0270821208e411827ea2d31b7c26140a381461b748b45259895e)) (q (ReplayFast.packedGroup 6 0x52a47518101293e3abc3c686648aa7017402d802100323ad40ae813d1d4a26ec2a9812ca933524c2f08f5506e615ac02e80210032250ca5389990ac204b448994992953017c0108019025a244c0808ead9d5a190475854a7a9260dcc3a1894306de178448d8f550ad6017c02e8021003219942b0812d122604047578ea50f1a3a8e02d8021003204b448981011d460cc4755491b92be078c4ab45e19eaa15ac0528743292607f41b783731d9a246c2ac85610bc2529a48dc05f1d923b3c02e8ec30c82016c759890d12360cc4332878d1d8d3d56a4983730ad65284a4983730e860dbc2b08f55294e15ac2ac85e0a94f251ca52c3891315528e10d82db04e117860108019025a02940fe805f00ba17840808f711eee3dac320949f1ebe19922f0c949129624f427385e11ec752248994f5f80ba016c7ba8f571ed61e347b7833112ae0e2449e4f55804215ac00c949306e6158409680a50e8607f4056805f00b602f42ac94a3293e526ca50816102c63d947b08f670872138c2e78f5f08ae00d499780651ec61f042c1846d0f9a3c2c7aa8076a947528402f805d00b605840b18f591ec219047b454a192220e244854f6582c2058c7b2549f93320e244a7549d9376078c4c6549b80be01743608664a933040475254978b261dca489c913135a078c4c551378a5244dc2855495827a258aa49c7431a41524602f805b1fbe3bd40b0903ca6d31a7c11f93690641523e02e805b06120d82a46c05f00ba522e3058662a913221c450548789ce521489b9132a90b04049c552118f8a21849088418a9071a04341865ca9030ad48b9547f8f52093aa3ec71d0e420862a3dc593037951e610094778586093aa3ac4bf236746cc43a485790ae21aa978c79b25e151ce36486130cb948ae16a922aa8e311c4a37c3d508a951b640281e4a8d71d3c3c85469857202e48dc54678ae6062aa32c1c701ba0522a31c055039e1f72a30c4fd28bf0f8c391416d82da054aa2ec5830bd9516e15d82548dfb012c28d84108df31be43b486fc8a8b03b42a28158a8b306a40985457839a0522886c72b221951462aa9450a8ab06e4990945381c6064aa28c73319ba0e04644544f91be22b4310544d8d82512e3a5878ea8931cc43ad54478eaa1c8aa22c709062d510e2cc85fca8830da48ab543f8e0e1424313543d8ee206e40db8043012150ee2268486a8731dac3b48447090950de1868113064d50d62d48574a8671a8404582aaa8630ff4205802aa4b7006c92d542f85b61b8aa16c23106514bde97b8064a85721eca14c8870a513fce07e938a90831d2c4204f359fe63cec22c8f349fe7116c22e8ff2a84f0aec45454258e8a1d92a11c13d1fc5508638688830a15507e34b8772a83b167c242541b8e06177aa0cc3a121e5505e39a91e0a82b13a42864f559eaa3c2c0cc8f56a27b1d0489e54138e8204f407e8529226e1432a08c7710371503e4578620a65f125499747bb8e6a503a3dac7b511ed0ce63dd8338a81f0ce4a06c75f0f771eec474540b9106239c8735409805e018c8f588c4a80f1aec37d5405a2fa050a380c7010e0e149aa01c215042e1c8aa00d0dd0b4a224c45185dea7ff12541e78421246748cc22153fd8bd617529fdc0d309c54fe602b82010f4d4fde24c83cf0c8e10829fac0dd10bd4fce038849711514fc616081d123714fbe100821e8237046c19453ed80864fae065829b01214fa639b877a88df165c2378772a7cf033c05853e5858e0a649f1c20d050d4f8667a838b16c523c647888dca7bf13a42bb50f78cde18a487b875ca7bb437c13853db88b6116478e53d98dc64f5e3db88e4a7ab237c43e850ca7a74c7420c53d18d1a1a4c22a470581a20324791433d891e43a420f4335866a1c1419e53cf805e116c03b53cd8c8e107a9e5c573087d4f26024812ca78f196413153c5838e03740c253c385960ec29e0d20d09814efe2ec84bea77b47ac03a53bb85a202c29dcc5ed276f1a4c34353b58f8a018a9d9c0d901ba3c3223dc47b01221a6c27153b181de064a9d7c0910d3e10429d6c7ab0f814eae018806290bf015442f53a9809a00aa9d3c79d0f1d4e9630a87530e45080e1598203051609f29d1c49d0c7a106a9d0c6dd05cd4e7e0748158a73b0b441d842a5854a4e6e0658090a733167c04581bca72f4e2c2d6939590f643b43bc539387122e729c8d39107020e1c1c2823115054e469c88aaf071608c45405391871a0e4c1188b22a71f2acc1c68c52a71b1804311538b89ce1432455c64b116622aa43fc4e710fd4e2627385ad229a14328dfc601237d4e1e2d691d7270b177c9c1c8a711f521fe8eb850d10fe23da9c0c11706454dfe1188320a6fb045c1b88322a6f70e2462e537989f6161a098c0e3031d04ae098801b02554dde201862ca6eb1a3c3b9537389661b529b8c0cd09c54dbe3cf8772a6db1a5c37f536b819a02429b4c71f0c654d9e2d485dea6cb21f445686210e0e142a9b1c4e710fa142a9b0c4f50a394d7e3aa854ea6bb1d541af535b85fa0e7419c414d8eaa05341af53598e561dca9abc60d0d094d562c8844d0b094d4e45185dca6a3178c894875ea28b01b4038933b09d2451444a499b91be1d7a4c0c99b07022602381c8a3114a21f4470850d0e061d7a9a7c1e30bc54d36308860f00554d2e286850b01ea0f9c0de848903a6) (q (ReplayFast.packedGroup 6 0x54961e3841caa470a2c931547f923651faa90c4b30f1a174aa2dc20528b5547e2e59378aa3b0e0c1c08a04aa371e743c95519809204ba9c7d38f07020e1c562551787020e1c56355158cde19b4650551389ce14aaa88c73d0e661ce46d0550f81960a8c17c48d9805e2362a86c20105820932a85c4f50b0d5426391925d2a0f185c01550ef8e5e43bc3bc55058792116421f529f85a24a7aa81c0410c3e0fca97ec3b525fa0ec2a80c4ab0b06174aa7fc0e9239953f6349861908961a12a15c5990f4650aaa7dc20b04c522ae300938d0d4a22aaa27c7310c02513c3ae54778c8e51daa7cc7a10ee553de2cf81bca9eb166c28e54f38e261c3c2a754f1834a023aa77c59724dd53b6274850aa9d71ef43bc54e9833e079aa73c1eb071a079aa72c5e729c715bc2e754e18d721982a6fc583032153760e080c310bd536e195939ca983070405e8031298153664c694d7871a24b22fbc36d12bd17ce2fb85f30ee553560e785250289534e14a8201056a534c3e7881123924fbc126831306560ddaa69c29500e953461c582e4a44b0ad405f9224a99f073433254cd838202f4a605277a4ee201aa64c19d2991532e03782050f55532605b8076a84f509c3e554c780be01743a88662a98b008400c872b0e52369c0bc812ca9870cc446454c182c252fe8e38062a97b1efc03154bb852a01e2a5cc8e50ec152de195919ca96b080412654b38d4a1922a58c05f00b61c7438b854ea95f1a941ce93e8a95b02ac3ce83b6a95702fc15a88a910be1efc0018062a93b08148b9519985764662912c1cd2449526e47891dc9057203c415542b8d361dcaa11c7010c910826104820710654fd63ad883311b94cb643091b7224246e40058144a433182c317520f8e5643f28a6c869102d199616092248cc3199438b86609d67029475950d19fba058481d5087801e1082842c6f304e93ed60af8f709f5b1cbc3bc4f5f889a1a12766c6a10116122275fc74b29353ace0bd81fc9a43477c3b0493d879e10fa489c1c727e9223690792668f53229c2ef45e1814a056c0fe9000866715642b0833288d70dbc1bad4931d450cce2f083750f5204f4199815f02c202940ad81fd08d612dc02f8021003210ec1f3888d122648644ac491389ce4534287488d82b6008400c921912bd1ea619983750bc2057c0b0846b096e017c4dd8561087626a41f385df227e144a2f0c333014a0dd40ad81fd08d612dc02f85e10f52058c2b0843b12260f9ca4e874109ce50ac28747a9818202b402f805d00b63ec47d98faf1f52175424786410f52246c446824e92370054002932c8bc311ac19980c1014a0dd40ad81fd015a017c02e805b0bc23ec47d98faf1f52175424786410f52094c446c2c305823ed43c68fac8bc3029448d4333814a0dd40ad81fd08d612dc056805f00b60ccc75f8eb3210a1754a4e8d210ac210ec48983e709ce178402d8ec100be3af402e8eb50c8202b475f85d506561d04a1185290cc6199444685ff0f1a1c341968eba866702941ba815b03fa11ac25b805f00ba24f4195813d131a26eca4e85610876421c7678ec31d920f9c842864106620ccca1190d11d8d24f6052837502b607f4056805f00ba008400c94ab1d9a3b3c7618ec9210a17543208d2106e60dbc49e89630ac219944ac812d02023d7aa55c0a506ea246e0ad81fd0042006448d856124334864096836f200117861b7891a86eb0dd4a498ea301560edc05685590ad624442ea8921121a0e7484d437586ea1782a54c6970c59529e1f994a1908a1f02a4fc6010c41400602d9000a9331efc42d8418a6634cc403b542392c626c44df84e7027a44da98fc69f0ee548663a4836b291d43661e3931ea1a7481417250d1a4fa1992842c0ad0e8e4212867c84507e1421e052815b03c607f476650858e861752800cf5d20023aa402d900382ba3ae2800c05b1d8a3d76800816102c63d72800cf6d02be3eaa7fac2550fda0522757c1612081154e02d8ebf1d5e3b32235d21902b6154c05680a50ab215842ea846b200207f47fa5001815a17540ad80210032400c096836b2001400e02d90031d7e3abe0ae8eaea007016c86c81631ecd400605685d5210e056c055805b004200641db891b200243640b190d31ecd400602d8ebf06623c027fac05b1d9a43647d8446b88d648642a980ad0ab21754843805f00ba3a8ca4c8ff5219e434437782749feb02b42ea805b1fe911ae90c8553015a15642ea805b210a11ac75194991feb258ca1189be88d7154c05685590baa4864842856102b61c94052805f00b6008400c8763293e3afc7fc90030872138c7fa803503fa3ec405e8163265e3d9c800812908d643f2a4fc553015a15642ea92190ac2436405685d502b60294010801903fa3b340ae90d31d5d43660ad80a5004200640af816103fa3dd4869c3730259421e0ad80a500ba016c7708fcb02c207f48175085815a02ac02f805d0c6e1b54868908520fe18f484350d1a1b2434431f90d2a1b3190432390d8a19f017c02e90d7219e190484152198ad64862a4cc05f00ba1d1495a4f559eaa1df290cc5530bc23a8c48689170aa62484488839d22863d5690c88fa9d4702ac02e805b076a0d6a2f0c3732941154e2b5949306e652842f08f5529260dbc3a183730ad6017c02e80210032246ca4c81e31296154c2b0812d1226) (ReplayFast.packedGroup 6 0x3d48f055f7914623d4afb5353a6a615d2b41c38b127518c611c8630ad0313f4391567f871624e2b3ec11f04820c9a5abccd507162d5a8a0d14129d957de39c85ad2bed59ee2d69596aab7168c1cb955aacf3597cb3bc047037544ce27785a5226559d61f394ecace7099c3314c1daa8e3072b38c2df0dc559be2058630acdb591c9eb95a6acd712dc2d185dcacd30404a0a56618ea25982b33c2590cc5599621695d8acc71d4cb3046358d2e18d2b30c42d0cc5458639a916129d944ae895875eacbf06dc0dd80c90121587611d8634abc35874af055f199a20e245e14b09abe22c245d0565d8c8e5202b2dc4ab0ba959662d69486acaf1cbc39a87311891595611c832697b30e2c5804b0b96160e2c5d14bc7978e2f642d28bd2978f16b42d48bc696272c4c1c58bacaca702a42e756518ebe1cd43998c0cac9f06dc0dd80c903f959363b48790ac970e3c5af56498ea6097c305865ea4771d4c91d56478d4a19b43705645871e0e245a0457982fe15e2b21c4e9269554263a59508ac8316b48af563f912a222c899563d91162252afdc7992bf558ee0a8854eac730bbc1365637871233d2ae9c5a92ba558d61ce91d6811b010c065808c95eb33e41c68af49a9f16dc2d48d4ea803078ca00563383c658bab18c5b71a9158be8ef875eac5b1844114862eac571d4439156298b1e13d4026962780921472afcd12b23b92c261c58b08abd3139c6a34a7d94fa0e241c895f8a2b7167c8ad4a7dabd229f2b12c38916712c465d5838b1621588e080850cabef1de4afb85dcac3b0e24b0e55e1abc22c52586cb0d174d588617e88d51335587e1f59364ac3b0e3c5a44b0d87162c3258bcb1707120e3c5a54b17962e0e2c5d8561b871233aab0cc38919e5585e07e8a12ac2b1c3c388865cac2712dc37c55e187162eba458d5e1116158462d68778ac1f09ac37f560d916623728eac6010e624752b05c2fd0e7e20cab04c2f70dfd581e3a98360ac0b0e3c5a1560387162c3ab00c79f2bf905ae44287f702d5492617b9248abff134437a55fd8e920dbc3b2523b84be48eaafdc7430f1d57e61c78a82abef12dc35186f494fb29f41c58a92a8bf0f84a2f55f58eca09a437b55f389b61bd2af4c38d2bd157c61c4838f167557be25680b0abdb139428655eb871a0e44af4c3931609579e022808ea89319aca2455e584be198aaf1c0cd011d57864418512abbf1c0c2f155dd894212b437d543fa87e142aaedc3eb1a3957663a8865c9a8313a42738d40abaf1d3439155d583ba075c5335567aace2b32ae9c5ad1a81556e3cc955aaba3158c093535391264d4aac0c3832b01573e013801f025957369a58760ab970e045cb55c997260e045d355c7aafa55fe1c1957eab8b0e241c18c58ab870e241c18c56ab832e441c08ba4ab7f00940c955bd8712333a672c38919c956ee1c48cf8ab730e2468155b785fa0c5aa7cc72529f156d627e802aab6704048f055b185e60abaad7c73b073a1dea9a5c59f11be239c43e88a7269556b606881b8ab5712dc37055a9910622c2acec74b0ccd2a86ace8aa0aaeb19b4acb957511ed569e3369448ab4b0f9c31655a38d4a19b487955a181d20642acfc70b0a1944ee86e913b271556761c8838915a5566e33786e295432a841c68baeab33237c3b0451187ce1442acbc7370d4a1de2acac5a5290d564e13a829904e556463a2865cab1f040c08089f8ab1b13fc3914d4b8b6e352aac5d36511bd56260639212a6df1c949b7558781fa4782ac2c7a30bf9458e2739162ab074584289558187123182abfc38918a555f65c68381174144a6894876091e323c43af557ba2c24e2a8b1c73322c555e620284888f7b1cbc3de91d6aaef0e345d6557591c24772ab9cafb020634eaab8c6a527d127be080810313dd55be32090eeaadb08d431a556b846a18baab4c8df0eb5554eaaa9552aacf076451b556597520e3454d5563952a0e441c48ac4952b2a541c68ba0aac3078c4f3555f886e1982aaec3831915556e3a18792aab30bc415755579b5e0cc46d4555587120e441c18aaeaaa7554c1c683811521554e5498387171151d60609474a8ab1664a2a52a3846e4a8a8c5c1c92315208e0e48822a4f7038493d48ab8cd222aaa27c66b289d52ce39b94b2a4230304908546980d651a29d0c0c727414fc602b93f0a72f1ce49cb5551894a175219ec0c10679236e0e788daa62f127498b530789624c1aa89c7332a25532e06781fca97700e4a5d546780ae532aa1dc1cb28cd16462c8943a88f7033423d554f80664fba9e6c49d27994ace05d92b2aa9b0b2c9f3541389ce504a994c03726514a163d19284a5031a6494052e181764b82871c0c521c523ce06188f291db125447748e383a223b215fc2bf11c51f8e0b187e2aa0b1234a82554b8bf63acaa64c03729913b362cf8eccaa9319a49c653c785ae4f1aaa3c39d2285235e02a88d6918b02d446253578d224d5aa20c117288151363cd944ca55b010c95650fb859e43eaaa2c045048544960b99124aa87191ca3f5541896654fe16980b0aa7b12ec2ee553b87120e0c4b847b98f7243aaa9cc73322c252123ecc7d90002003c9e955379152003c20c553592360942a99c75306c254c638f8662aa5f1834348862ea7a34f44343552d8dce4f5c3b0552b817e51faa94c72106c1549e0b180312625)))) (q (q (ReplayFast.packedGroup 6 0xe244a5579580b6017475a846b0a3e245c2b68fc32f2a058c7598fa8af2b017402d8917014a3d64bc8894b0246264c0fe892f03ae3ea29d6d3ad00c95e4e17e940d067511ae02e805b00420064bc9846b0ad6158448b89ad2f2a0dcc4a5812d02023d62bcac46b00ba016cbc98fc288d711acbca895eaf275e4c235895eaf275e4cbcac559137604f42b58916af270174bc8894b06e609cc118805d04ea02ac052805f00b63f947ef864113a21d14bbe87650dda0be2bc8c38913254f569ea875aaf1f14949e9578d8f3651aabc5c30107320cdabc4c7290e4614541935787937652a41f384071a3a26b2bc2d36311bd5e0e1ce8992af03017c02e805b0ea6184438f8364aeff1d4ca47577d80be0174330577b87ce12dc21d577980be01743308ebf0d4653ac4eb48ab8e6e22aa908c48f24214e8615c93a0ae9b0574bbc573f8b265cfab7ac68f2e995bae04596f4a97702e4a5d45918d261642994c0b72651534e2c996ea845b1a7c116416d81c205b2996c0b529a5466e02a919a874f070c1d3448380aa4cb2240c4830ee212028e5c647239651dabbcc1c12e614f4e0b0921122422344009800327a55dde179823104ed5da63ce858d2ed15dd63a586d30f215dce316962d28615dc61868322aedf1ccc4cd576d81a247429a2c2d907611b0e3619344aed70b349f357698b8617f2bb3c1dd0bbd5d962d49142aec7053c1b0576186be099c1b2575fae225c6abaec14b06c15d6e38c871b01e55d6617786bf0df15d5e0408484ae57164cb954eb782c6057475b5755836a4e7c0be575386b60994317871f0e2e0d7a12bc25704315d463fd87c0ae9f195c3914a1587362852b95c5c9016118463a98662845b1844116862eadd3029c0fe5681837a06e407193c89ad7012c0964d4f8622064a6a3cd4f1a8e35aaa88d72b1a0d400e27e83e49ebb1d54b404241aa225ba2117c241045d2c0e1c08b029d533d7476290031d515d3635c8686ab1b1d44ac6574ba31e07f2ba4c6970c5d56feadf8286ae8f045c0f681bcae8b0e741cd8b18ae875c44a235741822e07f2b9fc10f031a06eab9ec399170d5bae0c696eaa88f13eca23573b858e0b343435739858e0a1ab9bc381166d4ace01d92b2ae6b03a40a8573387aa00aab98c0d902895cbe1f08454ae5b054c1b0565bacb61622489c52512255cae6598399189d57a6a20830906c534a6184944686c70d8c1ad4c0f981e16a460844d789ae57a469443398e5e0ce48a5572980660cf2b91c3850716318a117c22f2e2a5c8ab87c7532e221c8ab80d7012e1d5c9e164865eae4b0acc8d65723821e0c8ab90c6972e324d5ab8fc3612e3b03b4391571b8eaa5632b8cc68b0d7e0a1a307c62f0e3e183c30883272e2f043c015571586160c340155711861e5c428e9c04723a55c4e1a18722ae230c440154f079d82149478350f18e5e43c2a75c72f29d552ae02b94aaae1f31841d08c189a8f16b46a3570d831a1622b85cc6307062ec2b84d437064e0c2c0154d3f8a1653b42738d3eae0f048c19453e98eaa13fc18887229b171dfc9f48d790b52362a8aec75522b95076045941c94cb045c1944a6187360e745fc4a57873228b252aca5514c216dc52b4a5f94ca169452f47d980b21f62b82c7570e455c0e62983a118155c061ce839b18095bfe640838119a55bf667485a919e153e62cc94f8adf703940738722ada71cbcb69538982024e22b7cc0a903f95bde0f680b0adeb167c98c56f38ed606dab78c5930b095bbe306956b8d2a55aa411c20510455bb61cd9570a8ab4d0c058807f28a95bae2818586add31cc46ae56e796ee0e845c456e58e5e1cd462656e3a73e06da5f5c66b0cde2faab70c29511b15b7eb2b875aadbb0e245f856dbad8a0c82a30c4fd28c20f9266ac4e909ce3352b6cc3e7289d5b5e5b7821d17dd5b5639c91db0ef15b4e39c873b185d5b464348872ad9f02a42eb56cd8c8e0cd28bbd1772a91135e27484ef1a4d131e26b84c70161599e3a887232a0f1854a8346178c2e599ab65c42d0c2a198a1ffc3ff0a395b2639c813d2a8e476e8ed8528a71b19ac9c656c790fa57da478c72f11e152e6a5c8622ad8b089c11b802aad871d4c12f8615084e198ab60c5b30b625ae2b5fc3b705b20b5433053a589fa4e92b42c38916fd5136b4283268fa71f4c25f46c18f361b04a2686f7258a1bd23e5c8510f9552e645794b8ad7b167c0d48480ad7717343c747978b461a8c3cb56b9818e1b7415c916aac431cd4b1056b7871e2d6ab5ac2f709be1be25acc38b16b15ace09e8b5a8e1b1d0417e870cac0b13bcb028576ac8b21f49c54b0dac8a2c32b58c1bb02ee06e245dc2fd0e8222ea9c2c17f036d1df69c2877ca54b012495256af84360c9a5b2c38b16c935162d485ad1a8947a66bf91e91ac15ab607a938aad5733ec1c48be8a4bf16a492f56a98e721cec5be4a558b5216b452a56a7871233dab52c389071e2d1ab51c373292558f617c8270ac0b58f4294524b80be492ab01d6050712580ab02d60517515a862d285deac7f13bc2d2963f23d15a7e1ee8430ad3b06dc0dc969b808604b2b4cc73d2d2f139ca10560f8d2e52a431784392c1d5a5605485d4a1e343c43af56938716264a99ec73326795a467b185dcad1f1d2c3c8568d81a207f2b45c4fd2bad5a261c58b60ad0f13f421283e4ad0b) (q (ReplayFast.packedGroup 6 0x27b2563ca3103b22b1a577caef19e628fc0ec8ad495df5efc57781d714d95efe0f181dd13f15ef624f84930bb94e36348938caf77127c35b57b980aa015c19d464d8cd61932bdbc44d26655ed62c685c30b0d5ece0708154af6321f4a4257af823a0ca2bd6c0bf21a601923dcc7b91a3958862ff9620af5712342605625809a090a583d625160d18be1b9823906421c6c38f87650ed218ba192c37106495ea6b8a802b021a0c8abd2c39d21e10c9634b82392c5a440c317832507b2012c086802aaf43048c8ab579f96720e04592416b82d6144abcec4ab08a95e66352866d28315e5e2cd8488abbb184c32f46bdabba1af4342579589b202c2bc8c4530b095e1e33691dca38355c48e09548af0b031c248916caf070134b99537188da4dc2bbcd78522955d46323863f215154ae15a952a8f6b1cec3da9142ad2706c43b9567f8062036c0cb80bd2b4f061cba88062ab0f0b3c058556f892a0f3c20c553381b606fc0c3550b850e085c34254af82e207da954c1cf2551513606684a108da023c00f8454a85f058c0b08f5aa7f31b1cbbe538d8c1a1a1a8c4c6bb0ded3fee35d86869f63163ca854f75862a55227b3c0b5265d24fe49f89429d5f1a8cbbe455380b6154c7578f7502c23d9a757c15f02c63ec24ebc7390f6a475a4eac3811309274e1c4895093a303e44cf83330e861d1c4d189cf8b5a26324e4c9c91327264c4a149c9871224fe1c0893e89e303642788528937726341ce895a935b3f8c7578ef8934b0e244c9c38312dd254e4d1838912a5257e21e868481bf037c06c850c925f239cad343a987060ea248bc6472add241e46a883d067517de49085ad1229178620a8417231111ae4ad85ad12d503e6bcc899308d627542fb89d3120e274433687310eba2374876892f01f226ec49c895f295e275c2a889ad12962724274846b13aa17dc4e9890713a219b4398875d11be21f407c89bb0ab6143448b80f50bc1252e3a6805f00b613ec7fd492f81f226ec49c895f08d6275448389d10bee274c33687310eba264c46e90ed125e1d34a5789d6925f11ac4ea85f713a6241c4e8866d0e621d7446e90ed11be224c43e8371122e03e44dd893912be017c02d8551135a252c9c6854f0b46565c4eb85cb139213a4a7691e12b0e15dc1f380f5125e05fcb2783270ee2167c38f8633134a0fac4e7538d81f226ec49c895f06e211ac4ea894b120e2744398872109f651344e449398eaa4fe22fbc0f9137617dc4af875527f25e622fbc5f701f226ec02e855b1272252c1384ffb8b96153a4a5c21b0656241c4e8846b13aa439c1bb88df047222b49c689ce92730bccb498938920f03e44dd875108d6275402f805d0cc2531ca4686a30bfe52c44e785a32ef2274c33794b90ec2086c47282710f6e50ba07cc46b13aa017c02e873301f2241c4e8979112961984351953312be04f448b837104ea09cc16d8239139e3fec4e9866f2b364f5e9eb875c9ff7241c4e89791129654cc4af8ebf13ae5e0c7fd55338ea64fe61b3948e9ff7017448389d100be1984351846b13aa43c44eb4907af323fec07c890712be04f448b846b13aa017c02e837104e6086c11c90752152273c32294b89ff703e4483895f027a245c23589d500ba19ac4e78ffb129608e41b882729ff703e4483895f027a245c23589d50cd6273c7fd851f0cda274c39982fd0ebe237c46e887d2f0e17fc4194ffb89ce158c4d64907af3a241a4bdc15f02ba3b3a483c0ab014a017413a8273132617dc17c82312f2d17de4c9805d04ea0bccb3f43d180ba016c196c71f0e2e0d82182c2ff106503e607c846b13aa1ccc02f805d0ebe2374876830513a21984351832d12be1d4cbc0948d072e273c3bd866f13ae3afc4e9432d80ba017c18289d10cc21a8c23589d50e661d7c46e90ed07a10c16235851f060a15b44ea87330ebe237444388df10fa03e4bca805f00b619ac336863f0c82273c4e98ffd0a5614b4bc384e509de168c33e832c87a30f44bd0432d9392163c2c2430581f25e5423589d50e661d7c46e88870ac626b4a89864113a20c144af805d00be198435184e721da0cb41e8c74b13ae56bc4c9432d80ba017c33086a321da11ac4ea948d0cc6273c2ff866f1066274c1968ebf0ef6275a182c05f00ba016c1b6953281f35e5423589d50e66016c3ad88dd110e0c142b189ad09ce544c07c85f71fc903e6bd28563135a11ac4ea875b11ba241c02d80511fca0dc40bd81790412252c7d98f692c4202f401880f907a24eb2182c46b13aa1ccc3ad88e9109e239c3fa97950a3e016c48b856d2f3e25ec4e882491ff610549fc832d05fa0c144a589931d82241c02d80512f4e4eb4018816503ae24bc0918f68af4f02fc05e83c2a7f325ec4e88ffb082a5e54322979f049211ac28f856d122e2754399875b11ce1fd446f8835115a016c46a84e509e213bc4e4858f2f4a4fe4bd380bd02ca03d428e843920095e9e483805b00a24abc9d68031006a0c5c312894b139e5e8e11c8fc0a7f3241c02f8051096e5e8c95793ad006a18944e7840708754abe01993f9255d5e9602d8ec0af470304062816892f75e7c23589d500be017433086a32f421d2c4eb941912f55e8602e805f25695e7e4af805b2f3a3f927fdc05f00b63feabcec3672f315e6e24d85bcaf2b017402d8fc32f2a0dc4bccc9932f2f) (ReplayFast.packedGroup 6 0x62a49dd8f15257a4662c56c1d103923c942c18f0cb1571b6c2f6845709824ae443bc89b10ed62a679193171e3e0f6c254805f05b609146e298a91e1a06fc0e381cb1e1e3c2c79285490afe5f14c55815302ae006c309970eb15705c413a58a98b063c940e781c51e163c3c074818f014e5bdca7f8f188c9f3c8c31b82b5314e0b6c6e287d5091e124c2488f1f1e523c9402f98a31e1e035488c8f1b2986193c78558a78002003497b58a580e212343ea58a39d32196478986371b8a628c78d864f1e1610d41988f1d2fc645ec993464f884e10b4327863700be151419597e323221efc8ff806502b600b40a980ed2e1d628e21684af31431e349fe589fa3fe3a622a2c1590a8a03ac982589db1323c6c0e481cd1e1a3c2cc4dc58322dd62663c683b4a9a31dd42ea53a19e4e4c5e98b93a1262e0ae436e80c729a14c5e15c882910ce4c5ac4acf170572031caa18f13312a625e1338f18b12b3c5c15c86dd018e3c4401980650f8e20c4172989387160b9a8e5d1cb1e1e49a40b880e902ae3c340e48f1b248e4c7605383b0a39706fc0e281c31e1a3c9478d91cb1e264a7e16a83b0a3974e7c2a4929f1e2a3c7cb9a8e990a3e056c8e5927d1e51472e8e593cd000e4c72c48d4771e3d623e32383c7093a1082c46c2a323a5622e03f81bcb1131a64a1e5393ae160e049c94d8b8ef61cbc6c557df96925d161c08b34ae031a6c179984eac1b620c1c2838b17111936a24960d0c993126bef8cad07323122600cc4519f60e646534b37966e304c1d08c5a966f0e741cd8bfe8a775f7c1ce839b180114c629d85310e452c865908b1b16460e845a54b21ae8a2c841cc8b3694af285452b8a3ea9f728141c889ea943f53ec13b4a15942a287aa88d7012a21621e60883a118b11936300864ca38b37cc1478dc69f7702f48e24f319f760a3c1458f309f773cac1468fba964f0e045934a539546294ac42c54d0e45620e1c4838f07062c8ac40c59f08fd5476a8e8a210712280a868d0d11de53e86c408fa108ba3c8ac40c45f08b23c82c3fc035236561f615b9208a36703048d997aab0f705840a35879878e4e8a978c5c725e161de74b8e870c8e391ac3ac53d02be37eac39c04d0821502605a9408b0e3010c0975831808e1c9c39483d530615eae22c97aab0df0b0c3ea5617ac2e18fc3208e88ac2f392431e8e3eabbb05e46d9558f8e8a2b6635c95dc953b217c2418a17802610624f9c9f315b2040454e4a15942a285a551d58f2c2e2a8a670c39b073a2ff2613cc2719020e646694c8d991a30c41cc8ce0b0db1a3cb9d86bf0ded61ae12f8274b0d312ec2f1586789d203f4286586586ce455ac31c59924dd61861798242b0bf1e6c26886990de93de6147828d1ef1617617986f6a1fb1a8487e585b8e361c7c32e4ed3a07205847ed4ea182be3e2a74fc4ef2c153a6e74f8ed31d360a2c7504ed3851a0a3c76955318e3654c2c2ccf110c3e3c72773c5d50b1a1622768c19903cd3a7e74f8ed1052a3b9ac02c74b0c266012c2bc4fb0b1518b634e862c94cb08c453258558d364dbac29cad115aa55c45675851855a032c047584f84620aa2945c5cb2515613636f8e20b08b61145e155e58e221c3c21695e4b0971d9c3b686feb0932fac5f1866d17c9611e06c81cf028961161f58bb6b087160c2e75841818202fc72d583fa452197a128c20104a160f625584b30d0960ee4568628b073019c91e956ea5030bcc940583784020ad41275835a47a019ab0dd61b17b560ce2489474b06311c4208582f817655bc22d9330b05b0734b98582b97920e2466b5829818247dac13c20d2f05609622d9474b04717349784aed82062bb288dc7670eda129488d58218e4e1c94394981cb03f19b4538581d9a6634ec3348d38b03705440128262b0331b1437b58158e4e1ca4c0a98178cda19bc69758158e4e1ca4b04cd310cd634da536c7670eda137cb044a5f85de096c13a4a5594aa297c53640a3818e028ac09c75306c9604634a86130d0d603e83a8fe506624272c06c07f055d4c0e3949302b01704c49995569a6ca55a2c04c613300f10b436395d8b00b1b1c32e40938086024ac01c69f047e4862bafd75f00555dae259976aabf71b1cafd5801896612ac99157ff8e961b1c32f57fd89f65cbab49c7272d2611f434f87b2aff71574208482b85c220ac10f41e98bb607a2bfcc053017e0acc3ed51a5877e0adc8d25205a40a47f2bfbc66f15e13eb62d48faca25b1ccc2d2912ca3b7139c39c91d70b5a476abfac38b00e9215e1e4844110ae0fcabf9c04526d55bd630996f4afe311b4021936aafdf038c0738586afdb167428e57eb86ce4baabf4c6b926455f9e169976cafcb1dbc0db57e38582094a8f6c641058247b2bf0c7510c2e5b2c01557df9a0231741d08c14aa871274aa154a7806a0f2422e94a72fbb02d403257db8e1614aa95ad2b50da9472e102849d23954f5e9eb86e6afb300bc03a57d781ba0512beac0dd030d500ea018286afa712ac2c1946eafa315bcbe7c4ab28dd5f360e0816100c15f2e01794ccaf93500c8985205a40a0b82a17c64128fd3ade1e7849508353a9ea178eb71d4d18ae315962481470ae405154f98d2a53e2574cae913e6078c56757c781d2054abe2c4a907b610c2be1c63f28f2207c44f8670af83003cbdfc01522e52b1e56381e303ba))) (q (ReplayFast.packedGroup 6 0x55c0f9848b093e124c7928f23099617520f9c6371e523c340e4806d2f1e00943ee87db11361ffc40486b70eee3c940f984ab322660020f9c15b0392035c01080b10bae17542b785d903e6062c787839b03d5647607680eb1b8a646630987228cb762dc32d591580664822c88c49d31ef3a643d792338c7a3c9a32dc0ed01d600946e2826324663c7c329c6530cb61c8a919cdc501da03ac01282630ca23ca431b80e91e1a5e3c20998f71d3248ccc8881cb1e4a12ac2528f211e4662ecc4a5233893a641479184a1094a3c8479283cf0ae648cc20d59119b8a194474c8f29093a18dc03687aeb1ef3a6401080b10166371407680eb004a098c3288f29093a18dc0748f0d00da5e3c3d78021016206fc787870527ce6252bc7c0251b8a0ac4bc799111e5263dc13199151e1603ac0768650b22b0ac401099111e520094bc798f704c61b2405886c70c6e645478f80a1013a035cc8c98ed1d32646c09e8161083e3c64787886504ce1f24c5f8f10b23753540a28f250a3e17542f585e731ce0352c76d2a902860524792851f0baa17acc768f0eb2330ac4012978f31ee098c31b99151e3e028404b87f1224221943e2841b000e019474c59178e0a3c3c74c816123fd63debc798e71e2e0adcc7b58bb9e3e098c13286371e2262ec74c5915af1e3714c8a8f212e366444794571b804e00949e386590cfa0c44b8d5911b2225e3ac8ad78f322a63dc188978f004e371416282bd1e523c5432c867f2e375c6cc6f5915887a5e3c158802504c64f1c309932332271a3434a8286b2230ae4c75574f8292448cab746518ca25d3ac87c4351e3d5e3e78982b51e2e0ac4c888e9905823c6c010954d1e1e48d479182bb1e2a0b0c79480a1012e009c6e2867f07624654188971b0f1a643c3638f2501da637c785978f1e3d644678982c11e360ac41da82c30d9a3ca291ac2c31e52129c91a590f8f1219fc39158f98f1e1c5c34251cd856212446e294ff068e4734786815701d613fc28f853d0a7e3c7c39198f91e4215ccab78861108e17043ba83b8b1f363e478b867d1e520b0c1348f12b1f30ae415998f8b21b1a0478a58e983a2472c1a38f1aa20f071488358a58c7e0b0c127881f10f22134c525465858614943239464b1bb124c24e8f2311a63c7a424c7751e1e070419580b31e2e058406a8f19068a3c6cc6e83bf075621243e1826731d14ece0b081c101ae000c9d998c700c1474616691d0b217207c8c888650f7e106c0038066b21305cc8d5448389061062c83d17528b564160608e98b20701bc0388f150d023c82c80c063000e106ac7fd3d31d3147b619886410a4a47b400a91b4b0df0b0cc3758fd8c261a0432f58fb817e3a62c7ccf150d023ca2c72c2b931c963dec598f1ab1eb03042489208b1e710dc78f58f190ee3c7ac77c525083d63b60b08e98b1d7639c78b52059d323c6c1df82b7017a625c7888033240a0a2c78a84dd21be3c7c31b8681265e3c82c74d1fd1e21639e1348f18b1cb1b6c1735481806a1ac621a8f1c84ab017c05893bb05aa0b2c78a8f131e2e01bc1028255017e1ac4a4058a58586122c25784a309521ad47928f231e420304c5285b30985638e0609208b1c34ff4c3e80d4b1bf12c421858dd856e0b1478b8f2901a6129c91455358c8254d2c6dc4bb29cd61660ad8143038205ec78757c3819e4b4a941c48d079211027facf1130b25f0a12ac6410c7e3c7c9418f288023073402a83311fea46e48e191c9002209527fac00b001a3fd2c56c2d5315a3c4ac6cc2b105920b2c7898f1b040a0cc4a32c2550fda5192ac4c6dd2b115c760e081c306ab3c2c1aa8f1aa41703acb8e45459d3200cc0698f2301663714050848d091e12442498f211e3e3c9479485492f8a151432c832b24163c4ac6bc15b02c263560a88f0aa743071478793a11d31634e42d98b309ba437c78f8637083d63462a48f24a20f12448834877886e3c8a359c4cb0d66124c79146b3857217642658f230dba130c43b86b2b19f1e3434098cd9dce175ac65cf1904ce3c42c64c6411e4d631e0ca818eb18b070c15b88a8b18701bc15e91b882e305c478c58a38132123c246849109263c7c7908f251e525f14bb598a31e2d63060ba8f18a2f745ec1295235856a0aec78b92351e2961f6253878d0bce17529d4d25d2751606e02e8dc523fa018c788802d041600d4015925d1e394fce78c834b1e154e8602c8f17018e00cc03287bf10b646449d08f13056a0804893824d1e520cac25984ad1e4a3c849f9956f039e072c28f8f0b273e3c329d0cf17018e00cc03287bf10b6122c9d08637312a3ca425984ad1e4a3c84038956f0a3e1494785817330365f1c1aa8f0d1e360724c3e53a1a3623c8425693a11e5162fe3828e99317b00ccc5c58bb80664cbac5cc0c100c945a60639168b16f0d2c78c58b5ad3e3c7ac59c3451e3162c602b87df22e621b400a8442a93b01bca4e58afa73a3c52c56d1271d31624e323849d236e472420d92b9802a51da893c0c7105b0b0caa146b1812a18fc8cc881f109a0e5c36d863f056a4ae4358849f0eea20b41028f1505a262b490e8252905b1b6c31f82b5224e093c8e4882d312562b640f889f11e219d2c55c2b500ae45cc8b581ff040a0a248988f14b0df18fcc53986eb1531b6c31f809f056a3c8c98b8f1f00be12a4c5598ad1e36) (q (ReplayFast.packedGroup 6 0x60c13f8f1705923c4c1638f15040a62440c1827f1e2e0b2478980e91e1a0b2c78d82c71e2a0df407586a3015e009c2188d1b26723c9479387770c7e32b22a6c0e91e1a060c13f8f1705963c6c1638f1506fa0b2478982052f1e153213fc65b1e3e09fc7898183015e009c12e853d0861196e13f8f131d32014c0748f0d03060b5478d82cf1e2a63ec12a80a700da5e3c06b849d0fba462c41881950cb60efc78792dd1e31196ec7d98e51e4d09fec7d827f1e4a127c74c82550a9761bc793427fb1f65e3c00d802504fe124c24e99131e463c7c31b854908663c7474c8f270db64c9c7fa87bf0f8e4644418885504a60b94338832b051218740ab8f1906e2090a13fd8fb1d32095402b80e91e1a01b4bc791b9030602bc013827f31263c7a13fc549086218dc3ea4255830602bc05380e91e1a5e3c0108095013e072c0e48f251e36446416a8f291d323c4c0ed95431e3d076e12a8f268307008432d8f130a9602c405981831e5209fc79086b11e1e0344be18f1703b662a479341db8042152c05886b11e1e1c140c18f292f863c5c36e84930166076c78d865b1e2603a4786806d224a62aa358c6b11e3e060c79480210a9602c4059865b224a1adc24f849331ba644c7928f231e2e184c2a486b32ffe554235bc0e91e1a06fc89281831e5200842a580b10166196c789805700da5e3c3ee889b11de1ada892c6b11e3e09fc79086370a7a5f12477c0e91e1a06fc32d8f1303063ca43ba991d0cb63c4c0748f0d00da5e3c010854b016202cc0ed921d1e351ac60c18f290042152c058865b1e265e3c358427f83063ca4010854b0162196c789978f04fe3c7c358c0b309c3550c74c427f84fe152c07680eb004e371427084310e966462270c27f0eea060c79484990042152c05880b30cb63c4c02b80e91e1a01b4075978f0a3e346c79281cb0ae61f6c42385c084ff076c78d827f029e0ee213fc27f1e3e060c7948499087a00842a580b10166076c78d865b1e2603a478680ed2f1e009c218863725726334792427f83063ca432d8f130c8e52da0c1c0210a9602c405981db1e36196c789805701d23c3403680ed01d65e3c0138dc5239623bc79097bb0d621384391867f07723c54195814f040a48dc40b91c9237621a48dc827f03064492358d1cb03b61ac478d57bb9b8a03ac07681db1e3623bc7908637260a52dc78f48ef8cfa23bc39154b78042152c05880b30cb63c4cbc7849528fe3a6295cc06d0396487690e919ca39700842a580b10166076c78d865b1e26015c0748f0d00da03b4075978f004e37143ba87890f1a1c8c79281cb0cfa3c8424b85730fb61f7c423886d0b82147c892c6130886637c1e78f1e91df1e24358c3590771152e2a599051e463a6405e99091e1d152e0ed8f1b0a963c641a391ca8a97122c32d8f1300ae03a4786806d2f1e1f748dc87df22ea46dc43682e71e52152c2548f1f0c8e4ae4245841a8a9703a4786806d2f1e122c32d8f1300ae1f7c43682e71e423ca4245806d2f1e015c3ef886d237246dc2a585731e4a12bc78f8647079e106a2a5c48b08860f3c1e486b11e3d0b9e24584b1096612b478f8f250a963c820edc65b1e26015c0748f0d00da5e3c0e481db03e60b9c24584b1096612b43ef8f1f1e4a3c84436854b8ae623ba173c1db03e603a478681c90cb63c4c03680ed01d65e3c6e282e70c6e4c1478f8ee71e2a152c3408f251e42126c2b998b09dcf5e3c102837d2332208e40b854da37609fa2a5c67f0d021b1c39187511dce152a173c0210162076c0f980e91e1a196c78980ed01d6009c27082e7224a3c82173c02703b60b9c4178f1f03e603a4786806d2f1e072432d8f1300ae03ac0768021016213843ef886d079e015c6e284430ade152c391867f1045152e3c3854b0bad0b9e0ed81f301d23c34036978f0392196c7898057004e03ac0768021016213843ef886d05ce1ffc06b8dc51e4a52dc790857328760df478a867f0e46110c1e78f1f0a9a637aa5bcf0d224b015c340882390463c52270cdc509c23c9424d84971e3e3c84461d8df0cfa6212270cdc5105e3c7c2478f2309c2125479044e1a24a138433e86bb0e46152c2ea482f8a92637a173c1db03e603a478681c90cb63c4c02b806d01da03acbc78dc50fb6230c79282e7091e123478f8f210a924c14be242e781d603b40ed80e91e1a0724036978f0cb63c4c02b81f30fb6008424580b111863c94417881b1b8a3c8c38292511e1e3c5c1df82e70dae21dc78f84951e42449431b91993219449636a867d0f0e1c8a461c491093663c20f9c0210166641405884a71e45076e0748f0d0392196c789978f01ae008479481f3016664140588f230946129478f8f250c8e1ddc0ed88c32f75076ec828f23094a3c942508f210ae602643ff8847030e16f40ca85d903b6449478741f39e5203a478681c90cb63c4c02b806d2f1e07ccc8991b9236e52dc28f853d1e3e191cbdf8420a96f03a4786806d2f1e072432d8f1300ae644c3ee889b296e3c94c80991d8c7e3c9ac80c7772f1e5eeaa5bd913004e4ba478f865b1e26191c02b80e91e1a01b4bc781c923721f0c8db94b702ae056cc808e98a96f196c789864701d23c34036978f039252dac89c0eb01d2127c24e84991e4a3c7c7908d1b2f8907ce794865b1e26015c0748021323a1c5c3a8874b0ea6) (ReplayFast.packedGroup 6 0x15bcb6785cf0eea17ac1d583bf1e1d09fe2518f1f03063c2c010848b091e02c43828e9929863c3a0c5d8fb057e3ca427f8f1303063c2c0e384a31e3e5e3c06b82d905a63c6c78a833106fa09fc1d3818b0936123c2b78f251e461b3c2f391ce857f13fc78981831e16071c2518f1f2f1e191c24e86b1057e3c5cc7d889b0662449478d42bf8d6202bc2518f1f09fe3c4c32381831e16071c06b82c705963c5478d820531b20df419894650a3e0afc44d8f25102e64143fd8f2329ca062a358c4a31e3e13fc789864703063c2c35888db0a96463619883b11e35236e2518f1f093a13fc789864703063c2c0e3806d00aa5e3c3ee87df22ea219444d94771d3200540028421027a465a44dc4a31e3e12740c18f0b038e5e3c03684ff1e26191c8ce46b189463c7c24e84ff1e26191c0c18f0b038e01b4bc7832b233a152e2518f1f03063c2c06b8021016664140588f23094a128479288db1e4113fe2518f1f03063c2c06b8021004a152c27f80b3320a63ec7918f17059248a48e8925104c612847948f2506563c84793863d11b513fe0bf854b09fe060c78581c700da128c78f978f0d6263dc79447d5894a179c2e746b180da060c78581c72f1e01540bf854b09fe1f6c89087dd10325d6c2518f1f01ae009416b826306560c448e192a901e6147c7928503096663b42e787750f1a17ac78d835f1e1e0eac13483bf1e2d13fe2518f1f03063c2c01080250916127424d848f1e523c9479182d72eda494413180b1062203cc74c850309fe2124b67454d8f1a5b3a2a5c17f0306128c2a587d51e4605fc2a682d50d62060c78581c700da128c78f80552f1e035c01084a72eda02c478799170f7e3a643f388a902c2126cc8d878d1e491f5612f817f0a9a0b54358863703063c2c0e3806d09463c7c02a978f091e64443ef8f2910ca1ebec77927d1e491ac6251818303e6152a1d3c4a31e3e060c785806d038e035cbc791c30a4a3c948cd815b00aa1f5c3fd92c906fa06541d392611e1d15360bf84a31e3e060c78580210a960b5c0f9854d0916123c0588f230e0a645c0698f0f0f7e3c5c74c87e7242a058419592048a9b060c251817f0a960b5c0f9863703063c2c0e3806d09463c7cbc787af1d31152ebad985b0cba1c7407944a383063c2c02a978f1b8a15342a586370d621f5478986591e523c9c8c68f0d00da071c25187dd1062226c8e58f1b31ce3c5c36d98e5073a1ad28e5c54b0faa3c4c12e92b10a99128e2a587d51e26097401080b3320a02c42518f22a31b03bc07886528fab3a642a586370a9a0cac0c18f0b06621f5478d809502724e7478a929323311f560c18f0b0a9a0cc478d978f0a9618dc358912506561f5478b88d31e466414a4e98ae8fab3a64358854b0c6e5e3cc7d98a70fa9449616582d11e2e3c54c7d949c8d63153419581831e1610dc791848d092612447908f291e4a1ac47898ff586623b9e93e8f1a8d6f060c78580210d6d152e2a588768d6f4b140698f1b24520cc4789454b804e1adc218854b1a3714d47924967806a64148d984c11e42115ca2e48ef8f8a47fa2a5d90503063c2c0e784911d32153419581831e1610d478e8035109a3c4c198854b1e364d14794484daf1e437c78a806f24111ade2a6832b03063c2c01280af091612bc25184b104c63c947918f291e26073cc82854b8a963a622a6c1831e160154bc7854d091612bc25484a309623c947908f231e52073c03899050fbe21e421a8f1d1e4e1b64bd5454d8d6e44843e28e99109a3c4c2a68f17086a4c9c78e48c3b1f647fa358cdc509265c6c794454d9b8a153416488d331ba1ac4791484d9d321adc89087c50fde45d4bc7882f109a3c5c04c854c909b5e3c411c82300c920be9928823800a093235bc1831e16009c6e2882f1e36208c04a809f039e07040e38f251e1e3c3407780f11d321adc789853508622134982870503b7076c794484d8a9a3c5cbc780271b8a10c431b930504a63ca440f86dd10f2213426186b50bb2534235bc2d50d6d208e4178f1b03063c2cbc780d7004e00840a481430a3e10c474c863702c210d421b8f0f1e323c747918f272a9a00d4c8298a31e2e208c36f8f13241219641a286f912cd20be0c18f0b2f1e035c0138021039a515c0a1851f086218dc74c8161086a10dc7878f1d1e463c9cc518035320a15344118f171e261b7c32c92090df2097c4b34823b14e46722a6c1831e160154bc780d7004e208c16482cb058e3c4c78d8f15039a01bc2a691b9320a21da3f6c7ed28b5208e0c18f0b2f1e035c01080b10166033c74c8f0f02c207040a1919b224200049da46b7804202c40c18f0b004e37140e781c1038e3c947878f0d0a8203bc329853508611acec738f128d631234794971b1e41196e0678f0f02c245fa2a6c7eb2392052494d945a84ff1ff48e4820504ab0cc41264183af1e035c0138dc501d203ac0768f0d00da060c12a827f1e520b3416c82d305ae3c5c78d8f151e2663ec1be80570a9a196c78f882f1e4a230c790943b092e463232dc18304fe3ca416b8f130cb60b4c78a82052f1e6324127465b830609fc79482d71e2603a478682d91e360b4c78a837d040a5e3c411454d830609fc79482d71e260b4c78a82d91e3603a478686371dcd09fe0c1827f1e2e0b1c1648f151e26153440b865b0c6e466232dc54d102e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e3c1d5814908423ca432380111e360b2c1688f171e2a62b48cc8f23103e21949fb988f1e42440478e4149815e0e9c1ab8f1303e63c942518f1f03063c2c06b8095320a63ec7918f170d6e0b3416381491e523c543f78647320d10861d383571e26060c785978f01ae0b641698f1b1e2a0734198923e87570e9c1ab8f1303e63c940c58f0d03063c2cbc780d70b063c8403883ab08423ca416c8f1b039a4882210c18b1e1a07cc79285831e4215bc1d383571e26128c78f864727fd0eae05783a703e63c940c18f0b01ae0254c8298fb1e463c5c35b81490fd221a421043a786ae3c4c0f98f2509463c7c28f83a7320a63ec1738f231e2e02bc2f386b7059a0b1c2e78f291e2a191ca2d914d08410e9e2518f1f03063c2c28f83571e2607cc792818b1e1a035c01083a7038207340a08f0f1e3617ac2a58e9909fe3ca47908647079e0eac9958f23224e231c78b886127ce4484b7c98591e310eae2f580a7015e173c0c681fa874f0d5c78984a31e3e1fb478d83a705960b4416c8f171e2a3ca403782052cb90e9e28f83a732060eac79443a783063c2c1d3813d00aa5e3c8dc87c3313d0e9e2518f1f0a3e0d5c78983a71e52640cc6486b08fdb060c785851f06ae3c4c02a978f06620e9c794990323721f0c8e488231d311ac6bc78357233a3c4a1d3c3a706ae3c4c2518f1f2f1e191c8ce83ab89463c7c1ab8f130c8e1a8c0f98f2503163c34010806f00e2260478a8f210956160c05896cf0d0656721d3c3571e2607cc792818b1e1a128c78f80af074e01bc0388f151e420b4c2c18f290bae1a0c323959d13010e9e1ab8f1303063c2c02a978f237247241d38f2905a648dc78a43a789463c7cbc7864704a50d5e0f98f2506ae0b3c78a806f2f1e0b2478b98fb03063c2c02a82d51e3607343ef886d084222a440287dd103246e43f580af01ae0e9c78783bf0756234474c43ab839a147c2e785d70bb21dd40f5813d075510860c58f0d09463c7c2b7858311da3c821d3c357059e3c54037978f05923c5cc7d81831e16015416a8f1b039a1f7c43680af03e63c940c58f0d09463c7c1d3851f0bd613fc2e78f210ade23b21d3c35705923c5cc7d81831e160b5478d81cd059e3c5403780a703e63c94bc780d710be056c8d4435783e63c940c58f0d01e203bc0c18f0b2f1e035c0128dc505ce0e9c1ab8f290ca2640c131832b23860734c4c8f1a86af0d5c74c84a31e3e639cc4a43a783e63c94173818b1e1a128c78f81831e165e3c28f83a7027610847948e9902c23c3c2f584ff1e4201c4c88442183063c2c1d3813b027a0d5c25b81f31e4a0b9c0c58f0d01e203bc2518f1f00aa5e3c06b8021004a371432899030966098c45487db01621efc89098ed0f1a1d3cbb0835f1e2209a4c5f80d4874f3a642518f1f03063c2c28f835703e63c94173818b1e1a5e3c06b802508420e9c0e081cd1e1e3c6c2f584ff1e42152c79484a31e3e0d5c0f98f2505ce009479398b3262e62ec78b454b8966628227fc4ab308510860f98f2503163c34013807100023c8403184ab0b0611543e485cf08ae21e49df43a780aa466c3ef91f90656219400382630c6e231a1abc1f31e4a0b9c0c58f0d03063c2c02a978f00423c8c99584a51e1e02c40e08e9902c20d5c28f85e70b9e160c790807111521efcc8b435789463c7cbc787d885cf008405999050162129479141f385ce3c4c0f998fb31d507ce1d381f3065600941738f1305aa098c9ce8f1500de18dc0c18f0b039e128c78f80552f1e47c20f9c2e71e260e9c16a81831e16073c2518f1f0a4a062c78680f101de5e3c06b80251b8a4aa43f8886503e6470c0378071001e3c5479084210c6e098c34183570e4507ce2518f1f03e6152a1d3c2e71e26128c78f8021074e13fc059990531f63c8c78b91d10592152e79492330a9513fe78d84ff09463c7c06b81831e160e9c95487f110ca1fac1738f13039e14940c58f0d01de0154bc780252386630c0078f1508420b3c31b990304c63ca41af935d0e9e1ddc4e344ff874e128c78f80d703063c2c95487f110ca0b9c78981cf0a4a5e3c1348f17083263ec00791c2874f0b9c78981831e16073c2518f1f0a4a5e3c19598e71e2e3c64c7d82671d323c4401980650f92213490488650c6e421a173c3a71e2e128c78f86b11e52191c3f681831e160b9c27f854a8fdb128c78f81831e16035c16382cb1e2a3c6c19887ed25511ac61d38f1703063c2c0e784a31e3e1494bc780d7059a07ccc8191c309ff0cac8c6427f8c8e09fa1d3d8fb05cf060c78581cf09463c7c292978f057f632413fd3372f8210820c5c18b057e3ca427f8f1303063c2c0e3806d09463c7cbc780d700420b340f9827f0162033c0698e991e1e3c8c0b0848f1226466c792832b1fe909fe15f8f2903063c2c0e3806d09463c7c02a978f091612b425987df1e423c9443283cf0a4a10620c5cf1703063c2c27f8f1304fe0cc478d832b03160ec213fcf17031613fc78984a31e3e060c785802104fe122c24780b10e0a3a644648f0e84ff3c5c13f8f1b31f60afc79481831e16071c03684a31e3e5e3c06b80212386147c2928f25096644643c698e084ff062cc7d82bf1e5213fc78981831e16071c03684a31e3e0154bc7802104fe1f5c3ee88eb074e21a440c851f0a4a3c5479282e701621a0479083cf0886) (ReplayFast.packedGroup 6 0x3c7c4318f0b039e346a431c1f310bf14f478f481b90be3c5413f81f31e3e017c0b883551e260ad474c98fb00a6206c8dc80711e4212a405882d31e52218c31b98a690c70d54789991d1301217e13f817106aa3c4c15a8e9931f6014c03791b910373a641d68f230f861fbc78e81f3321d1fbe01a98b8875b07ccc7943438022056c0a883431e3109fe0f98f1f04fe3c94248887684ff07cc78f853510ee3a6404f81f31e3e05c41aa8f13091a3c841d697c483e700443f7809f03e609fc28f8813b182054a3f7c3551e2663240b882b51d3263eca3f47ed865600440ad813931a91ade0ad80110a3e04ec35b427f83e6016c3f6849504fe3c823f6c17106aa3c4c15a98fb057d09fe3f68f23234205c41aa8f13056a3a64c7d95431e523c9c16986411e2a466440f919110ca1efc20e8007264907ce3f68f2302e20d5478982b51d3263ec7858f1903e618dc13f8f2928fe46b424d8f211e4a05242f787ef10263c6c759911890270cc4bf1881b232244843df945700064c923f7c7ed1e4617bc28f911509fe15ec0bd81bb03e909fe74c817106aa3c4c15a98fb2a8507ce785817106aa3c4c15a8e9931f6014c0f98f290c8e127413f898122e646744548005027a52f20f9c7ed1e4605c41aa8f13056a3a647938641235a3c843408f15233246443df932703e51fb60b883551e260ad474c98fb091e6324a3f47af80a622a48dc9209240e1efc8e4800523fe04f412646b782a63c2a1aac355059e3c5416b8f2902e263ec79386db312e468c788435580ba0d5479191a11e421ebc35b8f1e8f5f0d54791805d24a51ade1aa8f2300ba1adc9278f248d6f0d54791805d1e4e05c4c7d8e990162129c794863d057246b4217c8131e310d5602e817105b63a6479380b1085e1fb478f93171e521fbc25984ad04c63c94790832b06aa4fcc292974f2ade000c43287c9317110be74c8f2702e263ec008885f1e3e196425784a9085e3ca47928f2104be09640ac87af0d6d217e31b848b1d3205c436f98fb262e3ca425984ad1e4a3c848d891b710ca21d43e4916921c647fc2ec8f0f02b607f2409d8e90f5f073c78541719e2e05c479343b9896e3e841e498b906af1efc42884408443635c7874205840200ccc5c822110261f1a0b8c6b302e218fc3208f291e3e0b3492541719d3205c402d805d00be3c2c1ab8f131e3e081442f896306623c6c78c826b1e22080401980650f7e216c8c883b9049e3ca405087ae90bf05c474c805d1e260d5c195885f1e2209ac78c485f84a2213601991fa840b3c640b8805f00ba54c41358327139105c6359884d1e523a641618205246202c478a8171233246443df885f1e3e1274a3f485f9d325204032420585863a64057848b10be51fc78f88d31e461b64c5282051e2a4f941008f1090bf0d5c74c484d9d32062c1668f230162641425884ad1e3e3c848d8886322ea4cbc0198f1104ca3c4c8cc93e51e29212615c91b89047123c94647ef85b63ca42568f2109663c940388059320a122c10582131e223c5415987ef0fba209c10147ef815e4e823f6cf170dbe63ec3f6820b04263c448d18f148fdb12a479084af1e4a12c479498fb0022098c1aa86b71d310d560e781d106a91ade02980710572122cac4920927b600b41e9911e8d6310d429a8f1d2f8a00d47908f2731ce3c5c36f91b28c9f1524b8e832b1e2e63ec00898b31e360efc78c834b069a0d04785981b276650122a4c16127e513869878f24894700cc210c0b300c90ee68c8885b28ee00549d143ad896e63ec32743ab82ea054c0a885330a7e5c4a1d3c17302a50d5e05e8f0f06ae05ec78c4357b20a3c8c05e91ab1e1d05c6c7d8f17320a3c8c16682c9058e3ca47898f150c7e466440f886502e23c7c9d183c703e710e478e41719d3263ec78b82c91e260b34794863f058e3c548cc881b108e0b2c78d80bd1e1e0d5c0b8801102a6054428f854906563c943bb88e3075a15bc0f94357817a3c3cc828f231e160d5c0ad91aa86af63ec78b82c91e260b2c78d8331059a3ca431f82c71e2a46648c887bf1036448404a92f502850b9e34a82ae83e7064c786418b81a647420a4cf0f1d32058404c809f0142052402e8f1303163c6c93e832b22fd062e04c809f00ba060e3328f1282930524166925082933c3c74c8f170292122c05881831e26062c78d82e71092179c1958f0f077e3a640a4809f091637142ea85d303e6147c786987b0fde20649388f150cfe511c1a08f1885cf3a640b0920483e7122ca808f21092a3c7c32c84df0da9062e7878e9903063c4c3c6814931660ee20c1c8c929860cac773414985ae0b6478994c31e3500466e2802709463c7c0c58f0d01de03c4008848b093a126c24a848f1e523c947908f230b06115433e87230f0e133ca80401183063c2cbc780d7004207cc79283a7002205247949903096602c41738f230e0a49447878f171d320584a6e42e7802207cc79282e7074e128c78f81831e160d5cc7f8f0e86af00440a48f29320607cc79282e7074e0d5c78984a31e3e060c78580552f1e0084bb58e991e2e481c1d5886310ca45d43e4882f027247fa1d5c4a31e3e052479481f31e4a3a640c18f0b2f1e01541d3801105ce640c903956f313a3c820a4c01103e63c942518f1f06ae3c4c173978f09c100461d383571e26128c78f81831e16)) (q (ReplayFast.packedGroup 6 0x636ca3a414780163c9c0ed8f0b1d320044787816102e202cc0a18f1123fa1efc8c887e705823c6c050809d015237141958349067e051c12895350a3e18dcc5a414380160ad41358f168023002c0b880cf1e2e0adc78d82b31e2a0ae479482b51e2602840ed8f0b00223c7c0a187bf31a6147c292854b1e49050e0b880cf1e2e002c15a8f13317e632a008c00b056e3c6c1598f1505723ca415a8f1331661372005c171014a002c0088f1f02861c14c5184911a35050e005814302e2035400898f282870524005809f03b63c2c0b880b3014e3a6406980cf31ba3c8c7878f290922050c0b08f251e2649f43328f1a8293002c04f81db1e1605c40598e9906560524789865b00160cac0a48f130306124479284b700223c7c0b880a501aa14d4c51418383b63c2c0b88e991e461c140698f0f11923c5a0a4c1711d32050c791870501a6193c787414380223c7c74c849109263c9479486590d6100460ed8f0b02e2123c24e849b1e461c1479481491e49002e0088f130016026e0b880a71e320d141d8401180223c441008171014e002c04d87bf23224ac4126409b80223c4474c803305c900460ed8f0b02e2029474c801101360584787870502861efc3f78f1d0306207c8e48865034e01bc0388f15304e3c820d3ce9902e2076c78581611e1e1c143f78f1d0166014c8dc86b7086a3c7c95598b8830705c40ed8f0b1d32026c0b08f0f0e0a050c3df87ef1e3a060c12687ed027a094cc8741839d320014c5c414380163a640ed8f0b0136058478781710166014c0088dc52322050c45487ed038e073c12692371e1a3c940ff8f15031e44c40d3829f2542463a0a1c06f001a3c54a6d824c8137060c78b800b03b63c2c0b880a71d32026c0a181cf03823c94787870503e61efc3e4919110f2084c78f912731323ca2109c17103b63c2c0e08f0f0e0a073c79281c71e1a02a40528e99002237142a082131e3a259c36f8f26842701341e9802b03fe447412785470c6e4a720f9c1710166627a0a1c14302e1026e0ed8f0b02e202cc74c806f01363c54a6d917e8307002c0ed8f0b02e202cc74c80cf1e1e07048bf832b030601bcc57418383b63c2c0b880cf1e1e07040a1c0b31d32014c901400b83b63c2c0b880b31d323c6c0e6800b1e2e033c7878161030663ac005c17101663a6402981db1e163c6c0e681432372472445487bf00163c4c198882e8017002c0ed8f0b1e36073474c805302e202cc0a188a90f7e07cc78e8213005a00cc788820b02e2029c0528e990022098c31b802b2e660f4c79091ad1e3d084e0ed8f0b1e36073474c805302e202cc0a188a90f7e0d0a0f9ce99006a05c40598e9900221fbc03187050441050e0b88f1b02863c3c3828e99000202cc79386df00ca1f1c418921e82873a640368f0d0002076c785801102c2631c989400b83b63c2c78d81cd02e202cc0528e9900220cac0f98f1304fe01bc038800b1e2a3c8410982bf1e3a5e0c78883ad0e0a3c3c0b08142875b01c4790817100da3c3400580010656076c78584b731ce03541a187bf0fce515c28f84351e3e4aa4792834d8bd613fa1a1ce9905cb10840b84143828645f48fe42bf84fe002c000832b03b63c2c0e6817101663a6415f8f17019e3c3c0b0940500c50afe13f806d1e1a01bc78a800b0656076c78581711d32004415f87051e1e0efcc6391e4857f05c405982bf0f8e20c479386df05ca0d0614490fa857f1fbc74c427f8656076c78581cd02e202cc74c8053115246e43df88050fd60afc13f87ef1e390afe0ed8f0b039a05c474c80111e461c140698f0f1e2e48541df8f0d318e3eea13fc1db1e16073474c8171016602940088dc51e320d041a6827f322a3c4213fc20b275107ce0ed8f0b1e3607340b880b31d32199419581db1e163c6c0e6817101663a640b08f0f0e0a033c78b81f31e3a10d478f87af00020034976932483e700d43f792090f7e00348c8824c83b705c40598e9900a600440ed851f03e6033c787827f10b60d0c15f98d70a923c6478983470a7a3c6c78f81c3058254da1a1c17103e6034c79181db091e1244c688f1e857f0d0c789827f23220afc19592371e2a225c0b881f3019e3c3c0698f2303b6147c0598e9927ca3c4410092ef2a1a151404e82c31e363ca48c7878d0eea3c941aac5db0b7d0d0ec5b82bf83e61acc0ed885f04fe216c0b881f3019e3c3c0698f2303b6147c0598e990022123c9e6956f1e523c843408f1505761f640e284e084ff07cc35987bf02e207cc0678f0f01a63c8c0ed851f01663a6429e85391e3e3c9424781c523fe094c0ad82c11e32473478d41f383b6217c78b81f31e260ad40ed851f04fe1efc42d91913192093c00a841c84ff3a640b880b3002209fc8fa815084ff3a6478b81f31e26076c28f8171016602940088dc506561d5413f8f250a86128c03291ff1e2200d41a1911d27523c7213fc2b51d3205c424d8253038a3c3c38298b9105e001c97d881e84a705c405982be83e70044c6098b702a1076e008881282e305c4c7d81f31e3e206c0ed84af085e3c920edc1f31e3e3a6440d82531e16073478d827f00be073c792911903b5094e43183ad1e4609fc0f98f1f02e20d5478982b51d3200440ac81530656056c43b87bf2322093412980050c6e5f1494e8f2107723c7243bce99118605c2431c81b03e6) (q (ReplayFast.packedGroup 6 0x232c3724f278e4e4c7a497c883125d223e29581690fee223a792c0fd22c53c8e16b82749da73b4c7784efda08a3f9c0b08efc86c70d8c0a84783889a1dac3b4868b0d121c743c185849e435cac22880b09e3f1b1c991868d0d2a43ea78ec74f2e593c6e26d856c9e331134c0585030252012c02185909e2f1a2c34282d30da92d865b08f311e5d3c561b6836702553c4e09e833a9e2340947e181611dad3c3e832837d20d13c361b592ea9e17086c8ea4b3587422cd2773c30111a93a6624784c09b8b015402981689adb094c32f4d698b3a06f26b3c5392f8d3586adc8bee9aa31bf421d4d4385b26262696c967254d349624793d28ddb07040f346e98dda1ba43b94d1b82c659fa68ac53902ad323e38f8311061e50c4a544a838f3e6172368c6d10f1d22ce39e88871166508a540cc8f15060e045404c8f8716495a641c393070e2cd25fecf351fe12d860398f311f720a547e74b5f817600bc99891b096bb00740128128949f029c0fa4a0f863e4f224f9c9f3149e03f40818a0e949f293c07d8bbe96b31d2c3c94b51a51e1e4a1fac61f00ce52841fa4b4d892e4f2a52bd8b9091e5262525d0e92add039e07395b49453010caf14a1581c606424e3c0c91337010c04749678f464dd2489c72b2e2a1c8a476c6bb11d71d343cd879091c7298460648db8d160ab4468c4ad28e12326347869505f1231e6a38d9291871a4c7af489b80520a1c16994fc857f186c15f48778d3662223d4c7392c225b549cb88fb02ba1ea2436c4bb0dc1218e4568835288a188a42fc6990f4643d2424c69b046656c2417c6bb0f21206e3cd82ef3031204ebb9962d269a50c4b0e48038d7e4afa3f6d715064d1f661f58620881f103ca7a47d18c1659ba384c76b09110536184836902991c1617882708d6f097c33046b38ec205943fa88e68d630c241b4915c8ccb0bcc34d92848cb710b4a45464f84625faa319c6a1055d189e62b838715911816013801f024d16fe2df80fd02022a7a2dfcadb01f62f022a5cb6f16be12ec5a6454980ba0b5caf74547895602c22a2c4cf2221150e7f08f8d02be3bda270c4e121ae1b6c848454199120e0c5e744e18db21b7484944dd8b4a358221fcd430b5a359a1d6cd691a8a35fa172c7190e420d7a128c69f0c6505061b89776827f04fc1d682e50ea209446418301074210fc0918140887f1cb438c97ed086a452c87888dd0d4620ec8b2866084a304fc1d682e50e5a1c6431b8251087e28a409e90eb11be239c45688350fea15041f38407192e1374313870909c20ce226ec21b0c6e1c6439682e5075a04fc128843f145204f487588df106a239c3fa854111ba20ec38d84dd0a860c9c5c94543a6b631622a0d7ed01ea048c0b28167172602f417e9793062e0ce4160820100664bda26ec51b027d10fe2b1813e84a30eb417287510e960e842518251087e23c42db84dd07062f5221fc3a114aa23c2128c3ad05ca0e84478813f0b463ec40bf82e5075a0e84180872d0c6e452c46f88dd108620ec1c2837f117e0cda09fc13f087e094463b838516a20e0cc018bbc89c30e7462c425185ca094409f843f0e2e1a44ad29778887f325c1c08cea87df325c1c28b5c86930e0c5ed42518ea2335c09f8d4904a22d620a0c383179104fe396899b075a0b940ca87510e5a210c43e843f09c20d2418083a10a82139c251914b067223c487888d511ba050409f85b70c0a20ec19b82c307064e2cbbc83ef020e1f8441087f904fa061c1bf454186921d441c08cd686931d4417283ad087e1384641887d06922cb443e95db11260b942738c8f18d216dca76857507ce10f4b7543498ea2320caed834918d113866928c770946292c26e83831779137638d937c89470e84180813d067110fe1c2838b18b110be1f39778877310e4bf643ad8ea630441c08bfc86931a4c3a8874b0e320ee49aa4343adc605f2172c74b06862f8417287511aa21cb438d875f11be21f4b2a80f502464e2c69642e58e961d446a8976f0e9636241a48d2d075a2f84172838f16c210bc1f383eb1a2a022c2c8442f90fa1d443a58d511a3a34b21dcd8010ba90eb63a58753187a439c3a58d89069234b417287190ea23544396871b11be0eb46c883b921ee0f9c1f58d15225e55449aa43b98cde139c10d832701ea4f521d6c7510e96354469684e7075a36241f383eb1a2a134489743ad90fa142c69643498e961cb438c871b05ca58645f08123064e086cbf683e721ee3644b1480f90d725bd434797e92d6a08341a4973304621eccb9f42e58e960b945f083438e965862172c74b05ca237c43e834319e61c6c19382312d110d2638c84012fd90d0e6b680f50246505469642e58ea21d2c8758d50857f113496d429f847a0494193427f8d425072129c71f0e2e0d72128c69f046a4862110c49103a222a2109c2d9016107ce0ad812b1d51076e0618848834f285452b839d074228820c1c19d234905c624880bb08b615cc0c388030ffe21b43e8843f000e01da0a4c76b0379051e166930882870314972409b808e5cca008c6d5095a1a2a005c00b00223c4c04d8f1b056e63aa04dc01101363c4a050c18f2262064c2c9988a80233c6400582c11e360b0c7948171014a48d479181db1e163a640088f0f02c2028404e80b302863c4401991fd0f8a1f244048879028e49f479285db21c6) (ReplayFast.packedGroup 6 0x267c3f2892b1d5f0e1c4b7436b86d615544c6436b86d2159c4cf872f0ebe23748768fb906d2159c4cf872f0ebe2374876900913320dac757877a86d70e5cbc0836b12ad402636b8775015a02ac02d86370d4a19b436a90d50a4a402286ac05f21a9484e1f384071a3a262a7ddc99f0e5e1d7c46e90ed1f73565c3bc86a32efa26624e7c6010cd218821b4c99d06d2273c2b3899f0e5e15544c68567133e1d7c46f887d0a23136c02f85690aba24444c584e71f72250c080851108753ee62cc87a30e56217c7dc89892bb6265a4e7c369133a017c02d80f9139e267c39787e5131a1d7c46f88431f76168c2d4898f0b2613ec9bc935f12de05fc4e4895706020e141d0893106fe09e4b804fbb933a273c4cf80f90e5e0da43f2898d0ebe239c45388df10fa15442ad89111d66240402e805b00a223c4a75962f22560e5c16297bd038607849098fbb0a6e25bc1d0895706ca0c241c189429f77262c48880212962154c07a8a0f0a265d241f589968fcb03e40ca8775015a147c2d689c90baa0c4c3f2898b024643ac47388a70b5a53ac3de82c5032a24040288fbb1f425ef406281d3038622a42a9946c939f03e42ac89cf06653eee397912b0b5a15444c6436992560da44c68559133e155407c9313096e156c2a88911131607647dd53138ab2267c397805f0ab615443af89111316237c07e887d0a2610be1f3843a86d326741b4856709b6017c4cf855d087610bc4c5436986d2255c07c85ad0666267c3de836b874225ba1b4c36b11ce229c46f887d125627241b489111fe6262c2ae964101f10dae4e4836b2296267a987c04b2ced4c26399873512b52f56342868b05a6500a5e4c0270042619495197ea978f116c4624a9d8eda1d9c37a4505978e2f245ea44838b1a165428240a38926028a007ca9d001e120a97dc57f09565cba97bc49d083d1ad624982b90dba1ad21f9c7e9108a0fca618c73318614bd6870851ca5df0e8462f4f5d9eba5d7a663c4ef198d3ffe3ce97749e731c8c280c5030a0200aa79acc4b1a060e646574bfd9e6a2ff479c845f1ffd4bb635085449e13124c36e84c29ddf029c2e192fd0f293bb67768eef0dba3c22776c6d90db63bb2972c6950c360a0c34352dda1be1a1a750cea11de1493603291f50062002a91cc50301e5434e036923897c302fc8699326944749345118ac097932f842db8bc8a59b58c46c450bba25e59ac9aa4b6f8e524b325b6d0bb2ea241d25b3cb6716de2dcc8e08b6c9ef31dc43454c838b7e27d40818a10951b320c55f8385151936867bc800a9b3b36846d186691b394b5e5b68b6f0cd22d9a95cd2b903694b2601880bd02c6018a95fc49b25554ae6a3d916ea56301bc15991b8a5574b0401a9834a3131e6c8c452a98e4213dc27c96c5268122c61f588b10fb14a8638d871f0cbd094611a8250a53b12b4a3742578506186c12b529b85060862949c5a32dfa1e4c683528f89761b9a946c6c726452b7e1e38a56954712b422a4a539546294c56f80fb17894a2e38f871d029e03ca941c6cb264549f617282d522c94936511924c955b0894119802a94472ab456a83a1154d280e93e8a23140549f607d80fd171949ee43e9414a4e30e741cd8b74a4d75cf45ce464d8e6219327eec0bd299d3ef67f28fbd0c3e3f72556c39b07322ab25edcf7712f63eca54dcbdb153607745d447eb8fd6551a930d19d0bc5495e0f181d7156d288e5118ab3020227a2511c10301f6288a929ccf7249f0e0465142bd85820af4832524185d64902535ca6b147607744fa4c01873623c259bcb371801492e35d928a9573316c1c68ab8a47f03ac0ac5235892651d21a8c71f0e36197c1a88790831f063c2c452338742475a5adc3a122852b965ad839315c930c639a872f1861313eb698741189d36066a38d80816f06fc05b4f1f8c263c7a68dc1bf1a3509561608254a443126cc77521f8e725842420c06f2ff11af634786bc8d831b04420493d892a24f290ec45925053ca63508f28a40b123c960482f8f3620ba901c2892c19051e069814687ff166c1ff4a6586e22992315c6132ffd0846108862aa3f76054c1051f5805e5f728f8c7512d9547962509370a3bf065ca994ffb8d1e3fea8e8c05d2b0d09063ac8240a32f1a648cb51cd8b1e4d224e3c1ad138d472e0d18a14a3671a4496b51ad8e9a608a8d4c68f2fd14696188971ea3471a3cb8c519d89265ae2360cebf0d81466e05f932ea333006c93d4d298e5634a2120c72f0481465e3cf95fea31f1a1434584b12a7d287e50f8274a31b03249165149819253c2768c049229102de05b8ed0a2ff071cbeb517d851a5f628bac20d2261459638c9528a2bb04840889506a29b0facab45129a252457a893c5dd0aea12dc21e9880a24b1cc43af5101ab161d8287ac7072695435e16e86a70dc5424616d84b70dcd421e30095db0cd256a43ec4f558b5a3d527fac69b26053fc61cc8f309fcf20fc19b47eba7065d9a00bc1c1078e00fc4038805236e1fac00b88a91046235c12486090d4e192a7e7c13d0d653eee07e95de9f731c9ca0f4f5f827a3d7a7d0d1df21d51f9627387330ebe58bc46f88dd11ce21f444388a72716347429484f10bba00fc0e0815d020e03143f2926a9ebf0e8418089d69e630c0489e4f2fa7b21d722bbc4e9282a15dc07a93849e53100cab648cb8ef6)))) (q (q (ReplayFast.packedGroup 6 0x15de0b296450fe5144627880f503a6005c28885770b8b1cd43af88e70fea059409e85a7870225d22bbc0a502b6491a288c0a502b607f42aa84f101ea120c288948f0e9e3a8a2bac21b136224d48ea823f135d1446984895b2af62562278c0a502b607f400b9157064617ac2fd85550e362d44278838112a913c600b80ab076213c4750813d073a3232278c05b07023f6c1ce89868907056c05284830aba07f2241c333002e02b402e805b200252442a8855d024603e40f18fab0906270c09e852512d226b41ad948f0f161752241c05b01f2078c7d59491015a120c278948f0e9e17544d6852529ad13c6984875f11ce229c4ad89230a4a457a241c13d29ad11ae32390f086eb048cbf6872106450dae1ce8ed286670dd400b80ab014a017402d9493076e159c2ac80f9066611ac2b585f703fa078c7888ed306623eaa19fc74f291d005e19f80170156029402e836b04ea0be411889c8867f0cfc4cc805d00be53821b5c01700ba09ca1b4c69b26b10cfe1b4801700ba09cc13a82f3067e017c02e8b6c867f24c4241833e86d30cfc00b805d00b60dac1cb835b12ae09cc13a82f312620da4241c66b132e08e42414369872e0da21b5c36b12ae13c44c9801700b601741ad86a3067e523c3c490f3134513c600b833f00ba13c21b5c33f002e01741b584f18cd609cc13a899705e608e4278436b8656005c48080ab00be017402d805106d60edc3c682750dde144412590b7216642a47f28efb039e149424d80c1240d144602e907486d7005c1b4c05d00b6603a19fc99f0f3e005c2b389d10ec9005e1b489a3002e267475f8999067e26341b5873d0aea03e42b385690aba267c488898b0eb6237c43e85111fe624aa2bac3691346005c4ce8ebf13321acc02f8575132e18042bb96d9087515de2ba8997002e267419f898d21d6237c43e873306d60da44d1879b00ba12dc26889892bb643e44c5912d04361ca44c782710b1e1bc22bac017133a0cfc4c690eb11be21f434b92132ada440c278c93109070e3c4a1436b802e26741b489a31d7e266424180f906d615844cf89c90cd6265c34b84072205120e00b899d06d2268c75f89990f36159c4cf866b132e1834b07436b8d66176419f898d1316139c00b899d06d2268c75f89990f361d64335856d132e0db41b8960f12ae58844a1433f802e26741b489a30ab215542ad8551133e03e4759891113160cfc44188e70ebe1cc475f8998867f005c4ce8559133e0da44d1894b131e53b4b34986707ce250c495833f1d7e266433589970d2e440a19fc3691346252c4c78017133a15644cf874d0f361d8419f85a30d761e3a19fc8e7114e237c44994ed09d215d42bb85dd08b2167c4c4401786d2268c19f84830b5e267c1b58017129617144c780f90ab615443b089111316237c473912910fa224c453892b282a4f7ca9e80f502fe26242cf964e802f0da44d185af133e0dac4c687330eba239c45388dd110e120c19f85a70b86005c27a858f01f213c4a9e8911139226248af84010c91169e4c68733015a263c2e784ef0ad215742948911131656cc8f0813d128603d4c32895686d719b44cc874b06d5120e19f836913463abc4cf8483131a1d3442b866d0b4d3abe2b383328907147c19f873321d623744738887114e120c07c85690aba24444c584e70a5204f44ab83671325120e3ac833f0bb23acc241896f86e227222d3c36b1331120e48884831392457c2d3855289e3158c00bc0f9133e2634399875d11ba221c47288b511be21f44808051131615b427393d52c5e34740ad912b0a52149c27881c1018a12e400b819f03c9215e1b489a31296263c2ad85551d66154448887610aa6262c46f80f524f50cfe19f86b3933e16be1b989c8867f0cfc4cc836913461d2c1b585a300be0174330948b0cc61a8c4cb85ff2962263439990f929463cba1b5c05f00ba19bca458996867f168c1b489a30e6219b43ae88dd1076221c19f86a306d603e43ce92230f1e1e544c6874f072e255c2b4855d1222262c09e96cd2a250dae19f86a7093e1a8c398866d0eba239c45388df10fa21bc3ac85a306d6056c2ad898d0b4a16bc4c786b30fcb230c38e93548d671d7447388a7120201444c4986909764f5c06188a9100a3abc0f2436b8bb2168c488836b131a27242d2898f0906163c27a91cd26aa10f44c4846130d20f9c0ec86498a3a169e091892a890717642b6436b814a07f41b58910867f1cc4336875d11ca1edc46f889310fa22b42d183691346017c02d833f131a1d344a585510ab6153c4c785551316244439094ed282a619cad980f901ea00fc495894310da169c4c483270b3e086cb27954902fe215c99d433f8a3e1cc4336875d11ca1edc45a88df10fa168c1b489a3004600843f280f90ad224443598525027a19244ab85ff0c021d3c4cb951b0e4e1a4419f8723090649ba359c6b30aba262a359c36913461e747f9892b0b321acc4c495db132e1c9c348926e8d67166426786930bfa483c0e9894302021aca3f2c5a310da16944c4898f26aa13d44c58d1d07ce56ac897436b86d2268c010874d129615443c7898f13161daca0a986701ea24ac0c981b686d3017c02d836906d603e43f2898d0ab2267c7dc85a30b52263c27d854f26be1d444ab89992f3225ba7dcc36906d61f944c685591f751f9607c85ad0666) (q (ReplayFast.packedGroup 6 0x5e04b17873512c11e2602e805f0cc21a8c05680ab256a1d4c3a8895b2f4a2712310c05d00be198435180170a6e1d2c3318621123a27042aa894b296203e4a9085a303c65e04b17873512c91886337876111be239445687b70c41192602e805f0cc21a8c87588e50f6e237c45687891d7e1d2ca4686630bfe005c3248621070225f2324c649002d188602f866f0c425dec370478b83c63e823c4c05d00be198435180170f160e5cbc087892f4a0e6c4aa47898f12005a3c5c05d00be1984351801721d623a442788dd110e20ec46f887d0e6618dc29b80ab00b643c4490878b076e25ac09e913d1d760cd47f4870b0a52126ca9583c303c6058c07c938b0aba26da3c5c0df06ce2722378c2392a5d1ace1b389d28c930e044c145f785e617da319c5a52a7917de02e82708b57022c319453792de037a199c8810cd20cca04ac09500c514463ce968e8907502c28941fb871a005a06fc1fb01be0f46241801683f707ec00b8563070225ca1b5c5251f410cce300940e83f7005c19989d501be005c24181fb0ad203e20fdc017134a037c02d81fb0a22074c0ee83d10ab605f41b580f522c50f4602d805d06b60e5c1e89165121634a4a4789150e9e1ef4490451183f60f4402d805d22ca17644d2850701be0ccc288890b1a5215b2288c1fb0bb2156c4e49441291e1cb4b17805f221e40f402d8fab0a4a53620fdc01703f614442ad85a68a2314440fd85d9002e037c052805f00ba016c47e81fd121a3eac81e90251d8a1cd487383312c5e23a424d81cf109e52ac1e1451183f6005c4d280df03a607741b5855b09070e04487436b80b624544a4892d022e05f20fdc5d90a0e0ccc02d851f21d6139c46f887d0a1a03d40fd81d302fa15b20fdc4e721d6237c43e850d1a3a00fc07a88e7114e147c2ec89a50a0e037c19980a500b6120c2f1836b30521f042b6917902fa07ec0ca92e1020e036406d8f33034a3e92278c29b05f1120e984962e88d707140f3436b80be016c75c85251de9037e06f89c8867f0e244a340df8666005c055805d00b6120c2788f112922144406f833f136e11ac4ac83b706d511ae02e805b06b65dfc1cb846b13610cfe29b833f12b114de481805b2922017478890e711ca239c47487b7114e213c29b849b0bee15544a580f91356078c2d58fab1d8a178c19880c10c920f0a2fbd4910936168c481815b00420064800812900b60174788856d13521e74a218525096e136c75c8fab13663f9405e81d5234e61bc372453780b6439c47388a711ba221c39a815b135a14dc2b689a90b8604f44d584ef0a5114de2aa914701f1037e00b851109e2400407a805b09060ccc02e80df135a14dc359835b0bed1ace29b84f100b6037c4d680170a22120c80080f506661e2ca4785f78bee155407c8703228d17de0ad856d2612170c3af91e1137223744ae84e7027a50a229bc4f100b6037c4d6851102b600842418019200204a4a48805d1e221cac1998017015614dc76988f1076e45941e8977f1a5227742b686470b3234b477e453780ba016c1cb835b0f1230041ce895481bf005c0ad80210906006427890010252016c19985a301be15b429b86b3288617dca568ed30de21e264b58399130d1bc6288805b09e2037c0ad8021090600648008129066615b42d186b30bee4c243af88df10fa03d4a2194ad1da64e2c4dd46b382b6120c19980df0ada1cac2f980ab014a017446482748bef3a8c29bc15b0042120c00c84f1200204a419980df0ada16642d1851101ea1cac02e926f0a6e0c2478e45378f3a02ac984875f23c2237c43e85370bee5bc41d886770f2917de9c589b88a6f1c645a840df8b461444278900101ea016ca48805d1e22017ca58853701be1d342a784e50a1a220c47390e70ec2190433189628a6f017c02e805b22ca4d7a06fc4f1002e016c2aa80f903c63b14288900101ea1c0c2f180c11f56073c28f94910936017478880ab076e3b4c160833123da23fc3b091c311be21f406f451189e2400407a805b2922017478884830e56056c1998017015626d42fb831d0a2203e42b681e31f563b1429b85a30936073ca5886b31a52575c4b483b706623b4a359c90900ba016c27291650a1a25a44428331109e0f0cbd38649856a1eba29bd00101ea016c4d691470a6e228c450948f10fa43b44b494152a8e27344a589e28a230ccc2788555138617dc10d8483136a400407a80172716220444288af0fee1444324823913b119263d189e12a92276c324977f29591446199848309e240040ad8021003204a42cc872b0ee614444b389e08a230ccc24189b509e2400407a855513864e2c44287f710f643b40ad80210bee0c7400b805d0a2219241cb86b312d25dfc78e89db2ae2278a359c0170666120c4da84f1200203d49c588850fee21ec44384e71212056c01080190252065402d949100ba3c44028832b0e8204f49ce8eb902ca3ccc2948fd1071602f40ea802f00ea126ca134649a00203d402d805d1e220d6c769896906620ef40b245f789e20ccc00b80ab00b64bac4b483b1130a0e647694511854e5a0a278c15b066602940fe851109e215544e144f18666120c28889b5014a056c0fa84f101ea07f42cc801700ba016c2fb813d12d20d6ca47977f072e1d3c4ed89e30c92220c9c5464991f655c41c589e112761e8c1b445f783a6) (ReplayFast.packedGroup 6 0x3dc398875f11be21f410f8fc9098619b47e6421f8aba017c02e805b1f8e10e426d8fcd1f8a19b4960938b136505a6124801701ee1cc43af88e70fea23943db805d00b6003475a805f1f8e07ec0ca8537014a014400c8fa902ca07f48d585eb006217647e48fcb3172030424787bf0f821f24a3a87cd10f2115c261866d071601d486b8f2d21a645247d140f780ba016c0068eb500be3f1c3108537014a01444c0821f02d23ea446f88e703fa46ac2f5887d0fea15542ae8fc91f9605944df89b10182123c290803101ee246c9d683c70a15087e310805d00b6003475a805f1f8e005c124853701be008400c81e303be07540b180f91eb215542ae8a0f025a26fc4d88fb706ce43ac39984e70066258c46e91e100ca20ec44387bf066a14a444b839d2f3505a631082490a6e029402d8021003243ac87389bf12c615442aa8939136207f4096894f02023d5a006c00d0c42005c1c0897e801b017c02d800d1d7a1904760400d802e05a40f180f90aba15540ea81df03a6037c12487310ebe23943db88df115a14dc02f805b0042058c00682bb043e00cc01a82471ec2283c7df42478aaa016c3228641082e091c3128fc1126e08d44de421f81f215742aa8249002e07ec0ca805b00ca1f043e487cd101e21e412597f5043e0c0c1f4849b082e245c4e289b90b86401a1f4c53701be017c02d802100323d84507812d1f7e0c4c9f7430381f2155412480170e621d7c47287b7014a017c02d80190512024422b84cf048e3fdc249967109890aee398875f11ba221c8f089a9082e16d4296424b849214dc06f805f00b6008400c866b0c823d840968313141e3efc1008222848f191c24d84172ce2245c4e289b91382136cbb4421f80be016c125400d81f2157400b81fb032a017c02d800d043e091c125cf370c823cf2123c0650f821f34bfa421f8a6e037c02d8021006600bc0058a0f1e5500360fd80f90b32157412480170e621d7c47287b711be21f4456862104961914320800d0002001401980350c4a087c1c4838b21ae144c49a89b3128e15d42fb421f84921d6429b80df00b601448dc92072392093419583772f4626bc273850e801b03e42ae81fb0b32092c32086470aaa092400b87310ebe237444380650f7e1f048c88897101e087c904800d120624148a2824d09ce5e942de8528843f03e42ae80df002e14dc02d8021056a091c1c4838b043e3f04507826b1eb5092e0fd853701be02ac052805f00b600846ff8f61141e06a47df8fa7006601b490482b505760b0c7eb8fd31ffa1ba427841698492005c398875f11ce1fd447287b703f6065429b80a500be016c028801902ca05a4018824b1f5e07f48d585eb0bb23fdc7fc80c1092262e4a3a87bf0f821f2422b87cd10f2130c336838b00ea435c79b90d322923e9a125c0df0492005c398875f11ce1fd40b28169006207ec0ca8537014a017c02d802300321904125830303fa46acaa585d9200a10ec060848f317251d43e084570f9a1044b49838b00ea3cf2181c05b1f65092e29b80a500b615740fe8fb28493188429b80df002e029402f805d00b619242d7891f049215742a889c901f207f44e1836703c625a409e8302849314dc06f86210c9216bc48f80170156029402e8577136a040407f80f712a20d9c4b4824b049207f41f4815f1d860cc41d88ec687d3017c02e805b06073ea47d786411f65092600b80df0c4219242d78537123e15dc4da80ff01ee04044a8836712d2092c39f890900be017402d80510aaa270c273813d04923f1c7d48eb5082a46ac7e480c1275a182418189068493037c31086490b5e14dc48f89b50aee04044a8836712d215544e1813d09ce176400b80ff01ee092c39f890900be016c02882490bc23ebc447852b235617ac4448ff71ff221f4060849128ea4eb41f48d1c8bc3037c31086490b5e14dc48f89b50aee04044a8836712d2092409e84e7002e03fc07b824b0e7e242402d8051082a191432087ab0f821784c5c8fb3235640122f0c36712d205a43f98ee71309092e484805f00ba016c028816302ba078c0ef81d51d7a3ad407c8249049615542f089c28b5f16bc06f46498b5e276a2bbc0df0b5e15dc29b80df002e017c02e80210032247c0f180f90aaa270c3248161027a25a41b3812d1d5a3a92324c9b5002e15dc29b891f03c603e42aa89c309ce1cf402e805b0c9212dc26d89e12716220443d87b7110e14ac35986470c7a3f32359c3c10dc919264da80170aee14dc48f81e301f215544e184e70e7a07ec2cc81d30c9221ec87688870a52168cac2944313c21e744f196ed130919262aa938b138515de29b864901f215542b3891f136a270c3598969027a15da359c64901f2037c2b386b3002d192600b85d90c9214dc3fb80de907f0e2caa747f793920dcc2b641fb802e07ec1c089268f131c8428e462180ba017c06f86210cc21a8c29b80170f1216bc48f89c327f2184c4f1861112d20e74ad788f7107e44f418089848f5f08c49a047898c42005c324c55913a9188632480170a6e017c02e86610d46188475f8789298e52c42d194eb124215442aa89b701f2078c2ef962f0e061cd407a895330ca25aa3c4c05d00be198435189c521e20e5cbc089ba8c43017402f86610a6e005c3c4874b0cc617fca468621123226f42aa894b296203e4a9085a303c6))) (q (ReplayFast.packedGroup 6 0x5ae00696da82d3003411396c50c323ce209dc6192f3904e63479188826f1a543b940ff8c261b1c3438769289503e60d181f481ef003408f971681bf00342d582ed05ea02c4264844704fd02b63d195f2815703840a940a5a416054a02fc03515bd01761e383f080b71e24193405182464d0439097ec80471a54343402182c205746d340198b2a49ba00bc58f26c10036006853707a1003602e85550272003402e855d01be04f400b94a50031005e124862100ba155405288df10fa003400b815d271500664ac8367128d005e06f801700ba15740068021027a00644ac8367067d00660068021026e04f412487330032037c310805d0aaa029446f88dd03f61664011805f00a2139c8b1815f020203fc07b872b015a05a41048255102e016c09d87ab082a3b24aa5877301f202ac02f82fb06f60c9c774869527c504ee1b388fe80b7095440b830700be016c09d416981be1884006805d0aaa03dc05680170492008c05288dd11be23a44278021027a458c080815f09ce04dc399805f00b60f0c1c082b50412093440b830702772354321863b0c8a3c1c45940f98c0e235207bc2490042458c080893e804301742aa81388033037c124801700ba15542ae85370042006407a812d01ee0d9c2e2895a81ef092406f800d00ba006429b855d004204b407a813d22c6091a056c9bf06ce5252052c75f21d61cc44df405d8046003400b82490c4214dc05280f903fa078c07b84b700ba154405680f50bc6229438188e1224a26c2056c1690bc6228c452887d11c21d848a590e70c8227744d88963129624e44e59669129d017607b801701f2078c29b80a503fa0034124875903f602b42b681d5077204e40b484f500b903de00b80f903c614dc05281fd001a09243ac81fb01ee075409d816980be3ed4764413b849203e400b81e301ee04e41b5800c8273169c00b40f781ee005c07c81e30a6e02940fe8023001a092431080ab00be147c2a8813b1d963b242478ecf0c8226c420f886102d6211c080894f1272258c39a813922c20cc4b1785c11d8e1dd41da413b8a3e03dc00b80f903c614dc05281fd001a07ec0ca80ad00be057c4d2813b101a203c42d87f90f8247d410f8f7320a641447a0956f035241548059471038e03740b4421f8aa2147c29b80df00be0084c5c80070066077c7b88a0f2039077e2478418827700340af85510a3e005c07c81e30a6e02940fe802301be008409d81df002a00141008a571ee6283c80f41df804603e429b80a503fa005c0f180f70aa200340af813b01be00840ef8223141e3dcc247821f0c823dda111d01f091e087c3209020843f154428f82490c4246d424189b083bf008c41f8016827714dc06f801700be00847b88a0f107e407207bc05f085d01762e785250aa5008e00682490eb207ec29b8017014a017c02e802301f207f40f190291d86057c7b580f7205a04ec8138035078e295c28f81d58ada048c4e4413b8a6e02940fe805d1d86017c81482490eb2037c010851b1ad640c42b68a0f0626147c80b8033317a0cf452b87c10cd60054407822281ef14dc05281fd00ba017c81480f9049212dc21c902701ee1efc42d813b0e624d4209dd52524423e8207bc537014a07f402e8439204e3b0c70681fb015a02ac8fa93271e7e408c0d986f309c64794b7582f88047003412486210a6e017c02e8555004646ac2f384db01ee058481482bb205d03de02f805d1db63b8c7708525137e19b44e04023801a03dc0fd85990aba15542ec82490c42005c02f805d0276074c0ae81d502c23b6c01185a30a4a56144df89a9138224bc125402380ba003409d81610a6e037c010855d02ba3a9400c812d1dbe531400b81df03a603dc0fd85990bb2092405680a500463b842f48773043e3b74181845708aa1a542c1943c8607017431081fb0b323b842f487731dba19dc772805f1db6176425f8875236e0c0c4d3882308de3b62181c05d00be3b6c31e8ee2843f017402f8edb043e12fc43a8873236e21a475b956f127a1cc409e91e1048f0d9c4ac421f814a0174011801908ae116422d8ed9275e3a7209dc00d01ee07ec2cc855d0bb2092429b80df002e0174010824705760c0c0af821f205a3dac8178e0d0182283c2f48773202e00ccc5c87bf0f92216c43c84c307d240acab7813b06690fa605580a500ba19dc81988c90dba408a19ac0711d6e4824398866d05ba1a9c797421f8bb20654056805d004617ac8418f7f034606b48088f47038e037401791f528ea1efc22b845b0ff2087c840430380ba3b0c2f58ee08577003407b855d0aaa176400b82490c42037c0e78525137e26a4398875f11be237443e883b049604044a4836712b65e2c4ba424ba82a16ec44c91b725821064275850e848f17640ca80ad00be0174011907d1db640a40af85eb1efa41fc0d181ad039e403c7a280dd005e47d40b894750f7e41ec22b87f9043f11540b4c56f030d03de02f805d01ee05a424784911db641fc0b085eb205105a602f805d1dbe41f40b0849b205a17ac84140f78a6e017c02e91ab0bce03dc0b09029093640ba07bc05f00ba3b8424d8eda801b005c02f805d00b600347e3816903c603e407b849b091e3f2c2f38fc881ef017402d800d1d6a037c00b816903be14dc01081e301f215740b18f59141e3edc01980650f9221e43df885b0492) (q (ReplayFast.packedGroup 6 0x6194bd08321179205ac07a811f1a6e089c8f084e72bb635dc2878d190a0211241f384cf2d7a4cca35bc0ff0cde15042bac66b1201150607f866f0a8215d435b878b179d1ade08c855d12e615d42a080ff0cde1e2c35b45758722150607f866f0a822b8c66e866f0aea256a2a0c11901fe19bc4b9854112ea2a7c32788bc92eb19bc4fa95390aba2b6a2a0c0ff0cde15d44ba8541175925d608c897501fd25f61c48a3a92eb15743378389147654e466749738ad2046607f866f0cd604644ba839112e525d607f866b0cde04646ad8af919fa03fc337866b21d6237c43e838917d6619407a8123271634da4b9cbeb0c9e0e4c5b54901871233f208cc11901fe19bc1c895770f17193c87246b797823c94508411992e603fc33781190d6e2bac57189f515a216b43c546b78aea03fc337914b11ba43b44be86b70d4625d4677921f19b91ade12f87530d6e197c38e8901086a5fb24bec0ff0cde452c47388a712fa2eb45ef8bcf142216b48a3497d81fe19bc8a588df10fa0e2451d8cdd290a333a4bad0f129d60e6c64d85ad191125ce08c80ff0cde25cc57e866f04be1d4c5688389153e0c241b3915706c2038478e497381fe19bc2ba896a92df56f45e0496b92d625961c4854187022e6208cc0ff0cde04643a9825f06da2594b6182730c422a7c483838f151504663a9825f06da2594b618273120e61ac4b4950f2216150408c8d688a8303fc3a9825f06da2594b618273120e61ac4b4950f05f2442c069836d12ca09cc310866f0a8225ae62f838317591506337836d12ca09cc310854121d6256e1c48bce8a830db44b28273120e18844ad863b0a822d4a4adc36d06c205bc95c454191ba221c08a804d02fa10ec09984132a2615024a9d6dd1a0903fe4a9855501fd2556089802a92a7254c67b895b071a2bca4a9c66d12a6256c578839117c6193c4aa495392b603fc2b4896b12de254c566496f92b603fc2b4896b071255924b5c25f0ea60c241b3896b06c125a63a9896892d7054c070915692d30b2c1668d6c92cb0c44bae495b92b625946aa90eb11be21f4b538be530ca0d9cbd080f5271634c24b2c66d0c21256e07f895b12ca1574665496581fe256c2ae838118f1258e1c48a3692b7258c2ba895b175254e466c495b8aea256a4b1c0ff12c615a451b49638aea258c1c48a0c92c715a407fc0ff24a525860c692388aeb1d4ca20830930ca2f241b397eb04be15d41b091f102a503fe07f895d0cda619432797eb0aea5b0c5b183852a290d46309835092bb253c4adc38907022e524acc1110019253e4a78c5a92af0e145a1495587262d8a4a9c38d07222ea24a8c14f0c41253e1c18ba88a5b104c296494981c20d821f7d1a52e590d4612f9662869316b4a7540ff81fe0d441f7834901fe0d42308ccf5070254521a4cc970c9e0d221a8cab9157a19b44a4861304be0d443088af7159a10b41cd87bd15c10d461c38ab881ff1d3c4a789510c56601436386131e3e43ec9dc80ff0d0e15fc3b4876d06a21c8a4a8cabd0cda25224a7c64f12972ae41c19564929333d41c68af0928f039cb15494389fa232249fc9092fd924ee0ae851292731a649074937827a275a49ac59722190cd62cf833492631b2436580b0925f00cca66492d8d9251cc254932282771e6c35d868f027620ba124c6bb0de904ee124813a83030604b1f422b827a3f9202dc51d00b613e427b823d045600aa495c0a903e9249e2e680b09247248c493845b08b23d2a493d09f08be3d32491cf4f215a117485046d18e9a17343684921832606ea48fd0911d9924760f1846e92335f1cb274917ae6a593a48ac2cd1e45244e5ae8326801b003497a4911801a5502487c00d1e7114060068500921b00347ae490b801a3b42484c00d2551241e0068aac920b00349204903801a463a480c00d22b923fe0068f2091fb003492448e1801a323a3f6c00d0fd9151e006854681cf003407348c9801a599a459c00d1225200e0068802911f00348d0409b801a026a442c00d2751215e0069782831700340c54213801a084a425c00d2e1d211e006934c907f003488d4817801a5f82409c00d2fcd0c960068324901b0034bd446c3801a1b0a3fbc00d2ed51e2600688128e070034b7b460f801a183a374c00d2e651af60069742845f003411746b3801a5c52263c00d098d192600697088c770034b884625801a5152310c00d2d89181e00695088bef0034a1845e1801a48c22e2c00d27cd170600693ba8b6b0034aa645af801a48ba2d3c00d266915e600693428aef00349954575801a4a8a2a9c00d223114de00692c48a43003492840b1801a02c2265c00d099500ae006802a89e3003487044c58c325a2a237c5a51f4111a635d879b10961e3c38b874f085f4e747fd43e98c021cf48bb43d1868e055a1dcc66f05750dee38d871f061620bc8988ffa86d710f48d4433f801a1e6c87e82f328661c4434c86bb0d7a0a04bca86fa866b022cb7581bb087a15e2183c6bb0d321e6c17684690de90c0e350808b05590b4612f862a84930b44a8582492f910bd634d8a8282774b5409d8ffa85db003434786bb0f361bd409c98f90d0a4b1438b882e8577587cacc424bb00a18ac2f68f1e84931c64b9792fb25b1091e3a586c72c9a4a32111d73b01960be210fc00d0a025e4401541fb801a49920eac5c3274d) (ReplayFast.packedGroup 6 0x633a593c03514952b9e22d8b5e93a7030cc624143838a050a1aac1c506a905c60e5817083d307140f4422f845e274a566d7b3122d2a661c78b1a93e32b344f881e315cd281654c8a93140a07645d34a99871a558454c4ac580964b0a4ccd51713322b124fdc38b070227ea4e1c9c307162c9a4f4cb33071a0e044f449eb93d60e4c4fe4b45954e0e4c58d4b3997e60e1c5534b3393d60e1c5104acb95960e1c62c4ac5aa2e3152561cb3b07262b12542ca8515860e4c59c4a8587160e345424b3187022fe2558cab118a20e1c5614ab1871a0e0455840838d42020caac4b2f8be612221ffc72106360ffa4ebc9d719852cb639093152f692c6602584108c9315e40db460795de413228bc40907f650dc39589d90c92145c30349c193822ce2589c087009d2c466138b03ae060e741c08bf691670fe420288b295fb1854b45475386121d4c1b3825f06c21cac0a793a50c41103e11b804b06510ffe1ff830b12aa103c3594af9827a5f6c89e4af7998e3312406c3710d662032579cca90cd6328a55cc66f0451278e60b89ab8702300a19ac3e70669196e32d8ab8928f0e0467e47afac6e61221a8d5ed0e4501463d78051286e0c2c20483508cb70e044d5460b8e06278a11dcae104720c9c11d860b0e4e196c12c8946901b2034012816a95e3366c3358d9e95c75be40584ae18e3e0c2c18685f70c612b7e151939a95b733dc3358cfc95b335543358d5a8fa32b6433697f6847708ec3e84ad995f219ac5794acf81da31043358c46956b10b43a898570a9e156cb9a4aad87d61ee2508c7330e6a30a24bec97d14212a7e5e5838919b12a2e2ce812300b62a2620483fb0462192229bc5370f1d2a0e335853a902f10b440b4a81aba61622079c0f3172929f61c1937a94d31cd43988c3e94bf02144244a59847a01f41574a4985e65c0486f823104e114ee29d8c4894130e045c749b98cd62962475c6c311d526a64d489b893eb0e0466549bb8e6226ea21fc43f0b52352a4f1c371022e156cbaa49e182620c8a4eec38518b1276e09183750646276620483fb0d6524fe091893e93af29246868ff118e527464e98237044e27424eac4fb29a658ea4e9c3210652047c35949d181ee1acc19149cd884e03da4e5d7232e6e2d2a4e4c9c907160e0458c49c997e60e1458d49c5b106480c5818b0493872cec1c28c5293830e1462849138616244a4dfc3eb198526f64cb86f88cb71d4432d49bb8e661cd4615498b8d422dba470c0cd2bcd1e266ba85a51ab11c06609838117fd1b16362838107162cca362cb47070a317a348c389170d08a68a7838b0e0103feb428c1281e70e045d440ed81e61d3c07f87270c1a1a44a9791b32ad658b411d8229004e0c44391890f01da5d84898938d256e1b34201845484531a44306872704511a5e6a783648c5b02a417c4407adf604a21e9c045009206f21cbc277068a09c21a7c3af0d8a5e32085c40d0c5903ce07980ff080e46ca079c0f301fe042c3c488e102b654bc11c898b17822f143368bbf01fe54bc11d91b30c1a1c9c3a9825f2c921a5ca4586a307a643c431d8397069e604a470c78901fe54bc11c88e10cda262c5df8a0906da1a5a4c5c0ff23660f9ca9782390c1a55ac3c4810b162e5de45854697a3661a4430687270ea6097ca4591a507a61a5a470c0ff2a5e08e4306956b01e61e2458948358d3e55b23c4c7890cda03fc1c783890c1a55ac5a289bb23651e2607f860d2ad603ccb52410b81fe1d54393860d0d2254bc8d9810b2ad658b4114c22910ae0f5c5ea4229847608a40154697a43258b411d802a862f1d7c46f887d106a567c18b434f869e0292192c0a7015e138a079c0ff0d2e03cc94282f7100602b2079c0ff0d2e58b43c4801b01e6101c27889bd02225fb2079c0ff2dde03ca0a5c36d04ed03ce3ac80f30ada03fc34b878902171c9c30693e881e726f407f86970f1223841b683250296042c52f855b132e0ed4172975301e61be40c686a3131526f607f96ef01fe29f411c97ea93771d4c12f84352915077657481d703ba29a2192c309064913662d28d8c8993136426480b0935f0e245da4119935e04624d8c9bb13622eaa4ddc389162126e65a2838518b926de1c08ca0936b193c4c349b3959e0e1c62e49b1870631724d7c38d07162a224d5c3871599255e1c08c848e030e1462d463991aa222c31c870081ff03fc4ab49a7994e0e0467d495792ae0e241c08b950c9e0e2c597495798b60e0c5d4864f12ad03fe4d3866b01fe0e24ae5864f13530e041c58b30934f19ac07f8c5d07062eac3278385168926961c48bcc934734041c08cac933f0e341c08aba933b16343b94589a59a35920c7c4f50b1e063c071858884c31d4c1ae835f04c24b4a4ccc38d1569265e26684df0161264e9b188f4931f0f9c68e498d8b0a1dbc391498b962e480c586925f29d526261d780b0930f2a041c68393070e2c8a4c2c38b16592556092895493073f840b08ef692ff14f4a9849758e5e16a489549738ee21dac37b4901871a2a5a07fc0ff0f171d4c12f8ad88d6f0e0463a4119959a0e4c5a140ff823203fc337866b19fa19bc335838917d6193c2a0c38b16d50d461fd802a82330d4407f866b0cde150435b8beb0c9e2dac08c839315f104663ac854101fe1adc5f58367061219bc3358d5b21d6237c43e811928a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1411489c307725e7a4f0c6610fd7051c13a47478e8e51822c3c45307c908fe6958add19a234f43f58c248283261c11f85870ad605042b4858690ff32ac1c08cfe901b3d24778905b212a425c01c8f668dcb61441544141930e161c0a085870236261c37286a1101a4dfc1fc871f0e4234dc1f28423084e3c5a372c9870462367c2c3811b130e1a54406942d01ea08c4bd7937f0e3e1c843d293590b42114c34286e51e2e12cc4f0858a8dcb1a5434286a3084e09dc1f282db07ce156c372865a8e6727d463c46e5958a363443f938f13322ac42898733110221ec3db90ed0dca1dec6b64ac5aa222c4428988810f6e566c55e4ac3ac1234ea08dc2370235282e13b8a0b04e52a1e38b8cc492471a4c96d8cdd0d09181e45e8119150a0ee42faca871585161e4f486071b26159c4c38231158a50b4651804325da32fc9bf872107663674a8885552f663b4c49585f90bd617d4986858708aa248a6cec607130e50b434a85552f660ecc6d18d9d1da5368e2fd85f526b1367630389870d2a4dfc39585f3285a19946c98231158a328c02192ed0aaa5ecc156823f06161c7c59b959308764f1c34285ed133a17ec7518788991f46640aa4af195e2367257fcb372a22475429d4a798d264442465c4250a9d21fe69d8d8f1abe21fc6d148498cd229e2318d0c3209a3c0c7f780bd23fe2dbc3df90c710b610e4a9290be8c0f4e446c983290642244c5628ca30e361c7c0218987109209dc13982eb05e2098c30387650ed224b42f082ac8c0f18c413b82db0ada10b4aec843b0d4612dc303951115fe326c465873b1549181e1d98c8f1d3a3a8c0fc90f30c0d323e0fc8a23166e323c751c66f15793a761d981f913e240e274dd08b211e0a347a94a83966e2a0ca884da18c3235dcb824d93a7220ca42ae85610a32261c6c98d9f85e609da6c9c7a50d2a4d626c6cabd271e35ee1dc8ab0945728f41c08a2a8b1342742c4909a93d71acc44d8d7a93cb27944f54a33946616a451a4cc58d1e468c3424a3983ba28e261cd035209e1b7482443ad875a331460b8c39186650046164d8ba06a1b7c824418f88a6063a6c0c74d0d9a5aea6bdc71f1ae61aca6bcc42730b52bc6578866d0cde365a6bad1e71ae916262c483ac9aef24c43304ad7850e0042491c92318e20e1c56b4aff95fe0e1c6594ca1a3ca10ea57dcd8b11ea22b443e8afb194135ce22592da9a6718643464afb95f655246b994151a65358eb2d85869a8f351c5b94d5d88a217226a3c39315fd34e6337866d1a5e47846b746e38dc634c257dcd79282a34e23c4cefb208605847f245898b122bec33495d30f112bee21f8d7b0b4a35722c4cafb0cd2162257dc43f1b19231e6a388c71b0216946b1418195f6357c53c8c4b195e363c0c08d7c9adb12ec6c94d69894e4fea6b2c71b0e42478a2e9c01f0e3e1c6c39090030a9e54042e985930892597a6add1812ee205425b0c1932821002e74d8b610016137419e815f1b423e0a6a7c3ff064d353602787ec97b72f6c0b181611ed1250e30989428a631d4430985310cc5352e34786fe928756344a1802a8017352c0af800b1f120a347c24d4b9e763f541468fd892f725ec7604d23827a2d82687c48d08b6110253dcd0b1a4616dc6874a6394ba298c2db8a7a9a8b166c2434d3788962032696d8e3241202d47a74d299a5218fc32090aa9a5341b431e90769a4b24c412e93231a1b113c058401180221a1a66ec2d3050d33560fd86869997012c2034cc7a0ae3d0c1479064998b426c7f1833120e532fe013801f0251328e961832886a31cac07a831b06a127fe515838513fd1376018802f00150eb626e83ac93ef27dc1c38a2a99430e146574c9b95f60e1c65743ad9a9a36442db83ac89bb351426e83ac991f410c0d08f5099070c841918049222531d6a449132958b2b141944c5b81fa22c6334860111612ffe3a283730ec92dd63a781d496730e245ba4aa5954a2ce25fbcbf717fe0aec5fa4c4f87022dd24eec8ad26ca27743114b41897621b4c34953d0dce5ef415c81c523050cd6a0a94ed01ea0cd24f0d31513c127761f38b40930b27741c089848b5f16bcc0680b088173ca44e243fd81121014027423f847e4da419083fd08161aca57bccd515ed28a651482ae9683086c48f49dd93ba2d02624cc57070a2cfa605c5a5224d2aa65548c0a93cf53ec1c6838913cd2ef61c48bbc8e0f1c1cae64c4783ae2b425eccccf229a32fa423c1210222211a5a2cecd0dd209fa48fc91f0b5529fe53f8b4495332f6454c8b7698570e3456045bf990616fc5284c2986022e22613d14d13832704592c38107162c9249cc79b12710da63cd8368931f263c41a4aa9871a2aa2600c38916f92f661c48bd894170b24131469f8712282a307c69f0c1d2b8603f80b08c1f2b843074a87871a0e2c543460facfa183a5efcb77179b0e0c5f94bc9871e27f2552c38d07022a9253fc38d071629fa5e0c389071a2a3a5d5c3e7127d2e9e1c48a0893cb0e341c589e495d71e6c7fa4ad195a2078c57549f193e25754ab38cea92d30b244b44b99818e3c22399c733189d2e5605a917c86ab12441aa41e9818a07a25b7c0bd1a492db6165910a96d71e6c925483f815220fa5b1c0d125c52d7e1a9923e96bb016490348db91b61a1a5a9c05327592d2e017932c87eb00cc1fa4b338966) (ReplayFast.packedGroup 6 0x33120becf9b209640543f18f008283184c94193e30d15046e08d83a1073a314208dcbf50736302208bc141023616643958967022d05a61ee911f2d3d045e08d856702821e24191811708462744087875702460c8411c80f5046e086c9bf872b24ba517c0b48589065223240be4329865254423c4c14113a2046c2cc801f11021e24185830d043e045c0a089d1003e08c44f5831d023627842f5932093c32b7c50f80909103045c406c30b14150ca6b2b8a8306511e8660c8a3d1692348c66f4789863a08c4328c30d13d6064cb2f464987f21a4c22584cf3101045e0a0811713a118561c2838b18c1045e2138116884b2ae43624343aa222cdc40683298eb6220446f41178282045c9bf811b065207c42fc8d77126210ec87d83d51a650ca608d83430846050408b832302464e0430a933f01ea4dfc1908c8f076617640ca872b065243ec1328d730c9234cc21283d5034e10ecbf98ef120723f6cbe58f488c9343ec351865107ae10ecbf9842513fe069c1d98add1d3643cc500442587661e245588ed286530ecc31b819504ea19844f082db059a1a8c21d950f07ce0f5421281a71de2425484c909715ce3d2208bc11b084605042cc81170282274421387a10652046c21181412a620994a98985b05ae0c340aa83b30c6e166436485790c923aa40d3819308a63bc47c59095211a425c018919a95af3c0c8268fef29823e723d0c4270f412ac6a888b37101b19bc36247a1863a09dc211830d2a620504091811b0686616c16b86c90af203d431b87a10d2a0bc469247a185b654bc351815507660be40a380cb08760f9c1ea8425034e203227ecf03218a430c8638ae71ea510961d984fd1da50d0e3d08bfe822f045c0f783428847155408d43ad815e0eda137cccf19a2568c66641b5a3d2364208dc14113a2046c0a081b52d6a007c013802929fa1a3c30c868519aa114c1d6937f04620bcc1408d7904c609ba1d6c0912e7225cc1d64375adf24ff20dac11b29fa0dd41ef84250282046c0da8423003e009c01486851a661dc434a8287014e02441d685d5043d287e0538a1e922b430430f906286eb046c30c83750d0a1a5469990fb00525ce413a43ad83262484ba081b886eb050408d861906ea56441ea80290876282c11883ac86eb050408d8375005224541188a0a93c7340c1c08cae922b05041ea811b06ea0eb421d48e39ea6431c22f90be9193595c3818d390d89220643e8b371622587ca0a8cb718ce0e6c6884703adbe237c11489c32c3e27021d6c44f08a61864013802923ca0c942718ad701a22d821bac3d506ea18646bc95d9270215b208dc14113a2050408d81b500520f7c9e383ad198a08c4179826e875b046c01493c70962109c8828274836b0f6c4e8411b8282046c0da83ac8c5f3e1c7ca8f811d565c947cb43ad875a1626b75840f93a218641ecc89b1ae50eb61fc89d0836b046c0a0844b13a1046e0da811b075a454438d871726fe0c841138cc4875b046c31781b50282276c1d6840f08220f5c1ec870304621624118872b17fe1d143b48bd48e07046c317814113b606d41d6840f08220f641eb80290e560c8438d87650ed2282c13b8bd505e224c22fbcc9f19e60e6461e43ad8bee0c841918227046e043c0fd83ad0e321d943b4937f0c5b18b43318f17015e2b5a316d0fb0d1508ee05380a90da9046e0a0823b27021c7c53281b50616331408d417d96ce1b1411489a923825c8a08dc23b036a156c0a093810e3e1c6c390811714ca046c3958bd502fa1dc49cf965e82fb16240be953104ba1b24381460b8c3233122fbc7210e3e0eb61f289d084770ecc0da86a302822744014802704764dfc118942d0e421c7cb8380f507ca0f9c2fb8a0b04ee5ddc31b82db0f4a1a541d6829b101a13f659b95111622144c44088830f6e239cacd90e713c508ee0a089db0ada13f40da823b0052182c1ec8cc48c1718641f2423b8476162648a86d50c5a287a11dc01f004e0ecc0da86a302821cac31b861513b615b411d851f09fa23243a88bd50ee2162418e89170a9e168c8e7856f07c2182c3f58ea115b91fae7f593ff1fd1182e86193ff218916260a089db0ada13f400f8027076609dc15281510a9e168c40683e1aa222b144fa41b5828206d49c08a6513a20f5400f84ad07c2162421d814709be152413a458987aa12b436a832508750f865329531087609749b5860a836b0f840da937f0e3608c40a08681095a1d943b482ad055201fc17580b087c306d40a086812e0250b411886810f4a1a541d6c2ad03664d620dac14113a20f541ba872b036a0c84191823901ea517c1f0815700520f542b687450b120eb23a3c8e31919162635f843b04c61faa1d6c4ad087a0ecc36a82d708a617542c483b3034e2cdc588853b075a22c44e043e18e5619f40a089d1036a517c19180f5064208e41ea837507c21d441ea87470d7e10ec0a38a1e8e8f086c35184530e8e2a0c57890f115f62d9a3a3c3b315fe42721f0c3d50e8d06d60a089d1003e0f84a808ab126d62d8c0a38277063a06d256ec9fb0d8a08a43378a3c8eff1dfc562d4eb2a210f8638d814113a20f541ba83e1003e12b4558936b028e2b142a7856d22a21d9413b84e3063a03440a44ac59ab64ae418e827694c31cec3bd8fe711ed238e47183a114c23152558c14113a20f5421d49f5ae46)) (q (ReplayFast.packedGroup 6 0x1984aaf872d084e10ac21a862112c211549e893e3014e024403d9511166e2c442128c2680f719241d98425219a108c362401f847e045c1b983710e56002c1138319011a08dc4a1856d0b32176413581950c26115c49184cf24fe11342fd85e9264206dc04084712e6a24c403d83b315ae0a141eb842506861b12005c08d047e0c9c00589d9127d002e046823f064e0c3438d87210c2612d40ca8637022e0dcc1b8801f0d66109c6bc866328e61a8c365826921f6002c0aa856d0bb216642bc86512642114c9b583e507ce024c1d986070b2a2b7436283239b161b7c753400b864e1acc1e2830d0e360ecc0ca83130a3e1554191843907aa1a2c3b88651122e15bc47f89d50b461074064800a883b0ecc1f083290fd60704317815d01b25d343f487f122f22194083841d007a4172191c1510ba5007e046823f064e045c1b983710b2e1b2c364801f0ada15e42c4932080f754440d384250f11007e11f808d064e0c2c08b837306e2165c36582870d92007c38d8613096a0ecc0ca86370a3e10b42aa866304d201ec21c80470a9615bc2c989d5261e245ca80800b86462c8400581a6864713f43f584250d8a26144e08a2b09760c8c7cc407b809e10ec03d84e28b2f1c6c309865f30b609742158435009e162603d80b08a970c342c484551ef112d6193830d0616167c1ec89ff162600aa11fc08d130e08c434a83270e3624b411f89d9120a0b9c50f82810162033403e843b084e1fb211fc9870d2a08c404683270e361c84309811706e60dc4395854b047e15b42f984b50cb210ec45985968b433d9477f44b5930e045c1b98231011a0c9c186830b0c2654c4213802b096a165e23c85318a620e041c38ad288f3220455e423f8a961a8c4c3869504620234193871b0e42184c31b811706e60dc428f842d0aaa198c3d2826926b20b9c50f868108f216842b78ab50b46345449880cd08760f9c11f9511034e288c58894eb01fa17dc577941a847f07e41d987eb06522bbc878877f047e23d44fb887d127511e645984790875152e4c3869504620234193871b125a0c341858613022e604432f8d79050209a40158a59016114c655f838d18c113861c0838d157d12d6193871b0e4222cc044804e8283198427884350a3a005c2f687710281101e3098751085a185c331892304ce101c202843b08da013a203c72b13d6250a078c72b084e4c140788620868713841a18a6287af430478290cb219200fcc1943439872058c77642859d563e647cf8f93006a48d2046c117063e0c6c04682850d2a278407b834304d20b9c03f8d248687023408b837306e21cac18d811f063e0a144f086951286048c2b68599021e4d642f4821f01ee109c33086cb0d921892142c4b5011a043c08f8123022e0c6c18f837106e61cac142825904d209744e682870a96048c087811f032a03d421d936b07ae5ecc2b685d90b32179c2fc821f06861e841c5974486870ecc6188343084a16521ebc72b12850a1625a811706e60234091810f023e0c6c18f83710e5609c4298856d0b320a1420883d7086a00a46d0866103e2032c35181b90326087c2d183dd29d627d2142c08d022e0dcc1b881230e560c6c298856d0bb20c7c2038271096a10ec21380f72f662ae4091819506360c7c07a861304320a149f6910b0b2e195434086532a222c44618875f11be21f41a846538b2a1094324c9c9138228ac30a96b317f9165e32f872d0b2e5444588957b0e8d165e2cb85948c0f417c77f8fed125e41222cbc6c50452270c48a89c08b2b3c0c8269061125e3fba2a5c4110cae4972203c2710d1a034c213840701ed12d6046811706360c7c30983730e56167c93f87a5099e192407b825904320a144f084070d26167c0409135090a1134adf4423a18e1b74847408d8e56045c1b984b50119101e309825904320a14b1e408d822e0dc42038373011a1cac211856c880f045c18f861306e21cac3a8842d080e198c02182690b29023608b808d06e61cac25ac55d0a321e942a5408d822e0c7c309837306e21cac65f808d0096332c20887510d263c644c3808311b60a0421a856d126a17a40588931088e12d2049cb110e8e1ee4a88408d822e0dc465f837306360c7c395843b085610b42b6808d0d2a024c2cb858d133a17a4bf78129008624141734597a22e17b4982932281271cac897911712f5023608b837306e210ec216856d197e0c6c18f872b011a024c30395111a8e22f454240938e56045c18f831b06e232fc21d842d06e615b404680930766165ca8888e31509165e3958117063e0c6c1b88cbf087610b41b9856d0c0e02368978597222e02343298270917b104c08b831b063e184c1b983710e562794329930504e22ae445e81190bea245648a83eb0db242f24f2d6d30e32279453f85f506a221ec41d888715f22b9255cc8cf25fd18c63188f0302c23fba558d735036d1656173898680b7165402d4a1f8d2a613a500c4b30bad27fe186830b0e3e248c226858893c3184c12c929a92f7194c4828270919333441c08c7e8d1b232413846578c26096487d86570dd21a32464c1470cc122069c78d7b0cb5108e21185f28b2f165c3498b2e8f132f6c4bd8eb08b13194402389208a971dcc211c695130d0f7630a97de86533b1c824901b2e52411a191c00b02be152c77f423988765f14c6f802907be) (q (ReplayFast.packedGroup 6 0x43c43de914b0b6616a447388e90fea229c42781ab00fe06d40f18dc50bc60f0c8ce897911fe25da0daca2711fe28920d5c38d070207e44f48929124a078c930903481e3045c1b8801f00160bcc11882e7012601cc0788cfb1986318c60d838721ce2b5446f886f0282513c232836b1a0105061f383eb127e334a078c00b003e0bcc11882e72e020a0447887bd02822a9460680f1181d050608b8371003e002c1799701050208c417388f10f7a05048a588e7114e237441d88df108616a42d9872f21e209e414483b30dae0c4c0d5819500fe06d4180833906fe0cdc09a82c3030e1ff4400881110620b8c82c954f1dd506d662a88ff18ad06ae0fc81ab06020cdc122827083572abc4b8896d03b240d405185e2828327a45188a3301e301fc47f409385120ecc04581f913d22a9487388dd11ce43b4453809307020e340f189291582249481a85df0bc65b04878409381e223c487897650b461a8c3f28626803f045c1b9800b06e2261c00f81412a22069c0bf89c91396024c39a90e72dea1ae40be88dd21f61d1c4438661027a16b4296417f8bee3384c434141822e0dcc0a083dc82fb1ae430996648283007c4c3800b1396261447890f10f7a168c2d486a301265bd430990fb2cca19845ab84270856534c31088fd04e1024e11489a90cd6513c5d58702803f045c1b983dd003e2c8459b898700161a3c2cf80932cae14ec3af91d5289e237c10d83e710fa24fc58884d1310244bc244844b010e1acc19380f5282a0e2c624409380165bd48d486b90c2643ecc7e966509a24a8439687472eb21d7c9f188df268212d443e96ad1621007e114811700160ecc4c3801f2cae1d7c46e88e921da213c26889c91352272c4c2866b289e23c48789765218e0f9c35185db225e1be462482db0785007e1b883732dea1ae430990fb2cca1344950975927c6007a046c69909a21004bcb401fa68215b2005c6f1022e0dcc00f800b07ba08c402885308017007c005808d0462014455e809301e20e0461540f198c60e1c56a40938512024c33686a52f0e55d487988e503a22cdc51187b72b360e1cb23838d056e25b44b897848127267c4d9401f8016045c1b980f10462024c43f801f2a22278cab888f511f222b43db8141070222b46528c7f0c0219a4a4f838d0fb20f9c55f891f18e105066688cf918c21804334949f070e1f641f38ad3123e3302049c0f10462045c1b9800b2cae024c57889a3028232c41c08d0482831d7447287b711be05041c08c81194e513c8a6838d07ce31cc48f8ac0828322b46318cfb19a60e1c3008ad50fb2277466140938016595c0788231022e0dcc1898093028205f40bf866b249d05fe0d5875d11be493c456817e83570e6c1ce8c0282ff0e0487986a325ca18041188c7d0fb231bc55e94fd293e022c07b83e71a9905f656d8c1718be333c67b875d28320e84180860111ba1a8ca4d883317b2168c27487e519cd05064a38ca88127595c14480930cda5e1c35288e521e622d43db8b372b364754300944f056e59b4020864b018e0eec100882a8127024c3378610812714ecb2b875d11be239446e87b721da024c4db838d070231ec55d914d220204fc636409399ea333462e8093070e4d94c29813f87ce247a078c11706e60f74046c00b011a272a049c26f229a32f2046c0932cae1d7446f88e511ba22b445a87b721da1b1411489a9011a5522049c0930cde19ac2a08ada81274f843368b6515b5023630095750d4a52ccb23957103a2566c325805905820a4c1dd89332f0901ee652838119f1007e65983811a0d002e08b837306e2023411f800b04620c9c02887210e36007c0499511166e2c44078800b01262cdc08b823f011a08c419387210e360dcc1b880511622544403d86a305f61a54309872b085a155433187a5048a09a49ac949705ce287c0d880850d021fb41f283e7027e04cc880866f2dca1d7c46f88dd10fa20eca76833b186504fe59b81a72a2235943c485a3158a19bc2fb96e52c663412049c117047e02340058231064e01ec365871b0d2a24b41b9837100a2024c2b685991b46622c0584093822e08fc046800b04620c9c03d86a307661c8438d801f0d2a24b41b9837105f6184c31b872b0626147c21685550cc61e94122826926b2525c17381b1035601fc2718329012604cc68a817d027e4a4c515838103c6327209fc3b321e204fc3dd908f0782306a049c42d0a3e0bec1d986370c6204fc4f18093145504fe878813f0e6a503419b413f8e0219bc62640f18e8e30c43af88df11ba21f441d95db0236275c610407b861a0c2c38d82310c26197c6bc826900560214173401f8462184c2cf85ab0606022c459826931fa4c62005c08d047e184c31b811706e20dcc395800b0436089c11b82670632250c00f855d127e167448487a5159a0f9c1fd84012cf21c8c0a087730c4205fc39686a30d9219e44b085d700f6544459b8747027e43dc1a4933d1afd01ee1d9807b118e422483c8615117d01ee3af90f111be224c0da90f70451007e395800b044e045c18c808d047e08dc4a1826b032a0dcc1b8856d0bb2166400f81572cbe01ec35186cb0d9203c42bc93212fe610ec92d8193043e168c1f083b315ae2b7436280939b160c8c2d0407b847e045c1b983710e56002c1138319011a08dc4a1801f02ae099c13586130cbe) (ReplayFast.packedGroup 6 0x287c03f808505021fb409280b08233007c327800b0e561a5402d98630eb20dc408c856c824b113c366868482332a2c00f405b803e193c34a800b0462016c08c86bb0f360bcc51486fa82330464049847882331cac00f864f00161a5400c837100b608c409286e5050625540c78051137603d4049814d0ebe23744438118826b1e04686868482332a944f489991f9e046456581d922662b2208cc38124ad016e00f864f001608c4193871b0e3e04640498479003e08c4193871f0e36193c005805b023310bc417405b86e2007c327811900b607e41188327061a024c2a88155026a05363e88387028104d63c489e882332a2400f410d803e193c11893dd143d024eb77801f8de2007c0d580930d1e1b043c58116812704640868247046e089c12780930612007c3958135121a18640a6895522ad0536120840f04b6053209ac119048e08dc1138093003e04d4142811322ad04d608c810d03561d64395885f0ad9046609a801f0126091c08c8239048308dc11383090e561d5448683610c32254211cc1ab048e089c11b82e3021a1d64347856d1e3608e40564119826a1cac123823701260c24113824f0232243430c825b021a007c4e8814d8612320c08ec3b526b904660d5824704ca04343ac868f250a15b2086c1190126091c00f8237044e455c08682848233024c127814d003e047408c414d829a1ac412d83b48233093c0499441048203b43ad88df023217d4b0f8a84862714042c342e3a4b6104442b860a850b07ec1ec802a84f307ec486424f83561a3c049872b0e9e0d3c35d879b0f1e091c37a93e309924b5409d857b26e9091ebf580938356093c00586bb30be09e4113800b0e5604ec12387170c16024c7fd427980161e6c35d872b26ea09bc7fd92d50e2e15ec3c7426f8d1e206c9f1424f8356002c00f837b0641091e347879b0d76091c09d86fb0e2e5ce47fd4247827643fc543411d823a455a11fc4b31e2d06ae00f8987026a103c0d5422980161d2c363861304522744333802907b634cc89882468453184c363874b21f61a1c94f964c836b31043368c3e828354545794135803e276c4c340938d1e1e6c35d81390dea5ce401490fe80a313cc395831b02260494028401f803e0d9c0058987127e04d40498516826b007c4c3893f07ce08a4a2789a8823724fc09183fb13b21884193405183f6575a00fc36700160dc400f814100a206d4347879b0e56261ca4b813b0e361cb43a6832701ea04d457b811b0ebe237c43e83850a1a314a09ac75f11be21f41c0838b130a04d44fd891d165504ee3cd86bb02761e3a0dac3670016007c49c898680a3014400fc3670016007c39586c50452270c0bf83b91381007e1b38371130e06ac3628425130a08a44e489c30ec21cd488088df11ba239c1f3887d1126221c45381b5070a0e0418089fd047e312408d9133003e03d459e8601080e26a211fc69306ce002c90787832176226c38c871d0a060d4431084b4836b44041f3836713921a4c0058371036a2884591823f18925054274913301ea573462a8407010e26a44f596af23a908fe349844d225e4a3425b89a92a5a0a4c8ea41b58b3e1a4c1b8838b13f6078c2f184b7225e11fc2448b2b087a021ca0a90dd13d603d45948407064e3c2c4d441ab884a08a44e182bb138105fe34994ee828309ac09c413596ae50545a7411b96362cfca0b8b3a81e31e04a7e409384ce18aa005c6f10015007e27493f48017002c00f8665001601464c385990e56259a00fc11706e6002c00f823105e65c0414082e70126544459b817f01e2237c47388a702360ef41c0838d0bc6177c51184b70b5601fc09a8c7300a21be458886b91506587a09ac39d26ce16b409a8bfa8237045c0058373003e08c417982e70126544459b80f111be21bc039811b18c60e1c51185ab19860504a27846506d614ea08dc11706e2002c1b9801f04620bcc1739701012654440bf828106261cbc08d83a1154a01fc0d594eb22561a8cb0941ab82fe16b4607813591fe1d1a08dd51102fe069c07888e7114e06d41448bf312e225b409a83a3074a06542d587ad072a046c3ed81e1035506d6bde85b129d506ae2f185df097a088209acbf3074a0e8c4b689712a221cbc59b817f034e03c447388a703f2288c0ec964122be178c9b387470b461ddcbc28c57206e13ec35c868126aa2a0c8e6811b229a2c42078c75f2cae05f46184093822e0dcc04980f1193a0e0467840f18126002c00f82f304620b9c039970104f20a0408b837101e20e041c68c97193e2adc8a585ab11be31a44378135289e11941b58c98826b0f9c1f5893f18ed03c6173807319d633cc62c8c11132a264451a8acb094616ac03f8cd7197223fc67183010e5e23c4878914b0672237c46e8135108621bc41d837f066e15c42b982c31dce082423286010c06093c1f687b08127002c00f82f304620b9cb808281022e0dcc1b88093145603c41c0838d03c630146598abf0e7601fc3be85ad0b52322c47f8c9281e328ac1738c191a0e31841808387126e2b4c66f807f11fe33a4b7e87b518325d9447a887d0e761df40ae941500a23342049c11706e2007c00582f304620b9c049970105020ecc0788381071a06ac5168c731582329c60381e321ce237c47388a70bc612dc02886f92dfe1ae4b0f866b195906ae1c0828911e2)))) (q (q (ReplayFast.packedGroup 6 0x134c8ad410d8a8e0432123c0e31ad50906070969c8473239c45388e50f6e237c4378463168108de35d985e829b3eb40a6943484531e6c11442318f3a1d3c02d878f28d6171c4c442298d1e501a113c613109508662b785ec836b03b40da41ab94260e444fc418f862209820c0c00b253105fe062910682d71e7477741698e723d520aac19514050536351895e82772ecc1c18c64826b139c1824131815e0ed2092c71d108e5fb208fd16f0d2d046e2ce801b02422482089c00b138903de47287b711be21bc07b410f8016554a07bc46110da10f4351935681cf1dcc0de81ef0f49024e03f95ac80b71b3c36680b0803f011456f40198d3616ba005c01900b6007c5ff879900161d4c786401f803e016c00c83090e560d9c12f9607274a053c0b5401f8226007c005812501ce274203ec751085a275200fc00b0032016c00f872b00fa0c6c57e8531021e047c07b8259102d01f600c805b0016024c11883270e3e0c340928151085a3594b3295310b9a1b4c1348ae105cd016e00c805b06e62ffc3a2879900160c2412f960722ae03840b7972c80b701f402d8125012629942b64113803e049453283dc81cf006436382291af24dfa02dc05b13b6049203ec07d0032002c04980838d8e604428882810761016e092805b0106007c02d812506ce002c39598630d420f7202dc093046200641b3800b0e961a54363981104964c8cc7e845108a6016a00cc0e706e6006408d81130c9e103a08dc9b50227039cb51800a81cf007c08980e6822f10e413f40e781ce002a089c12500321cac0bf8083812608c4532808280fb193c049407b85b20ed200cc07d00321cac03d8113022e0c24c3297eb023e043c11382788227006409a864f04624dfc00c880c81cf193c1ee407b80fa006400f872b00f6045c327830930ca5fac08f810f044e07ec4e880e72c020f72073c3dd0e9257f4a2f81690ed218b203dc07d00321cac073879b0d1e525c089837b00f60c82073c131003e1bc4b5180e70702046a09ac01f2d460f72098c07d0032276a03ec01900fa26d408b411b9956322c6388ca5195e421c63f410d895a1e3a078c3130055039e6818cf919fe330466f908719a101f6b51812480f704ec13782468033039c1b3800b00321d34395810d0b9601f418d84c5023601ec3b58b5080fb0434073823100320d9c1b88327061a01f42c981511aba2414078407d803e039c118952f06e60d9c0058019021a2dac1b8855100f90436073801906ce002c395810d063613140a6811b863608c408f810f01ee07ec14181ab043104360738695046200641b3800b06e20dcc00f872b064e1c7c18681130a62618c0a8818f01e308c4193872100161d3450f82e7050201fc042892711961fb203dc1312a3d006600c810d02460c7c07a836700160dcc00f80e70c1e01ec179823880f701ec4f1823701e1043600c837106e6039c1188327061a043408d856c82270bcc09c410d8032039c1b3800b0e561a54c314019803203d4086815504620dcc00f952f03021a5418d823106ce002c395829f02261b940fd828321be0a0427889550e461c1409a851926b1060627080f080330434118832706ce002c0aa8019165a0dc41b9856d13b2005a0aac367149100661b9810d0462007c1b38371064e0c340aa871f2ad6002c3958695003207e40c082410f1228aa00cc71f2ad6006403e42478e2e3fea078c0f11a05090603d866910fd08e61b4869b03660aba11bc381195631c44588c7e80fb01f464d414d86e6049600f853080fb2bd4270807c82331e6c9ba410d803e0dcc54640f199f233fc66088b119a1039e1b98093803e0f72044c409002d01f65698a3d19fe330462d8cd080a31a1c344861908a9007e00f823100fa193c34a800b00a21d2c315892d04ee0bc4914407d803e193c00580510d8e4b94309874b0d2a08c4395807d29fa18ac13482af01121fb4b7d802a80fb007c327869500160144946874b046218acc02892d04960f6c02dc05b04d20b9a02dc6c725ca184c3a5872b00b60c6c021890e80b71b1cc0887ed00fa4742028c01f04620144190830b0c9e282a028c05b01ce0dc4049805081cf007c327800b060e0da2049c72b003e193c34a800b29de08c4041c083011616ac18182eb0506024c07b844b07f25baa049cae329ed014600f864f0016024c34a805b06e203c43a6823100a2043404182eb124e0464073801b011210141568151024a05343b04125846e1c7409284370a9d08de46f887d06a24e3a073c01f0c9e002c02d837101e21d341188051021a020c1758927023232fc489802b01ce03842a784290161049614d8683090104661fe811880a301446a740f18e56007c32786950016016ca7783710eb215b400f864f0016016c118943707fe0a7c0fd812504d24a6c0784125803e016c32783ff053e002c1188a1f050603c208cc3270fda1c7c22583f92d0d03c64c5943707fe07ec01580f12f11016e00f864f0462016c406832080b7007c327800b00b60da435d82f312e5016e02d801f0c9e002c118872b0232049418d811f021e13140fd80f72bae0a0ca3e81ab84d2287a092c11900b6007c327800b0e561a54c318231064e1c7c186812505d60bc447f818f8d2a063c14d88db0d1617b4650418f92421dac6c08904824b007c11883270e3e193c0058695055e) (q (ReplayFast.packedGroup 6 0x537a0a2c14f20ee034481280cd1e86034c8338351052e3dec21b8144852f1f043e6829726510d460e281c3038241cc8348fc30a7261f20a2d06d0f8a20243df87e70422053c83b8ed700a6034481280cd1e86034c83380b306a212541dd906f0bce108428f85391f8645fc0a2900d01ae5404a6f878d032a490c83444218bce61f427f9069201a0efc97343518f7e216c3e1806b13a602e4834906506a2147cc3e907308123f0c0b780aa86a355bc10bc68120dd084676b8053019a3d0c017806b01a2409406990671c72056c78881630a263dec05580e10a3e14f429c906d077641cc0e284210f7e1f0c42d89d301724b0420c906920ca41ac1e28351042e012c015414f9dae03347a1802f01a24094059814f20e6084403184d382b63c440b185390639084621b906d093a053c83980d320ce0ae476b8053019a3d0c03580d1204a02cc3df8211115206fc806414f829e41ac06990671dae014c0668f4301a2409424f81c528d21f0c99342118f821f343df814f20d6034c83382b91dae014c0668f43005e01ac06890250166084445481c11f8603a424c845d313641ba24cd8c700ed084624e849920da41bc269945c829f10cc836849d01a6419c15c8ed700a603347a1802f00d6034481280b3029e0844a3487c323f24b240ad8f11063b02ac7bd421181a2409406680d31c7207140e181bf038241cc834900d1f861f549cf8d670afa160495d816f26365d1cc45821104d9053e0689025029e07140e0907303af14e47e1414f886641b424e80d320ce0ae476b8053019a3d0c017806b01a240940598e3928d21f5c45487c30f9a20a48fc92c902b63c4428981d71ef614cc29f814f20ae146c88e8885063a35aa289d0251dae3c440b192871ef5144698e85c085cf37b43b9407d8ab601f213fc08b0b22140c22686a111864b94344871d0e3e1c4438b828104fe221417345018a025c340154503831a140cbdb42e58d2a0abc944808505c9143e4958a4f016109be1378a6a83bb077451c427f8b3e09fc290858489fb02f48c244fb85ae437c00844f39436286425d8a1c89e3160cbce44e1879211745a687cb00ed137625280b0899f146c6b544cda6da10e431a44c9868a437a18dc31b17cd131600583428983002c9c944bd8eb203b41bb4005893a191cc859477002a0014c1a841a80df01bc96744b5817a47bc90044a38db21302240c56f0ba111e625b935288cb078c9c4446389ba018a230cb35163d11560a986bd02a1112e9f286f6883b126c20e442f8c1a52a220ac0c529cd101602c8071092a46e20ebc0c3052a20740eb82e086f71da43844369a5d635aa0eec15b15d207740ec8cec84df2b440ec8c4719dd09763c5800b0d725bd43ac856306ee09bc12e90fb05e626f2137c6b92dea557c13786f8849310145408d58829313341b4404586f609240228049041a0a1c9f290fb082a029c3d1814903fa05ec13a437ba36610e410693e506f61be220ac20d050e4f9435f868f0ded0926106800b048504e635d879b0d1e0bb409c824901a612842f08ffb0e2e14dc41743f389ce1cdc2d6921f06325b5447a88f711f621f444588a72716149c2ef803f11ae10541f944278b5a139c3d442a7afe60a9c2f24425808a0334470847b09c61e6ca4b442388be4424411414d91be237444990ed029902e605c92b0883b02fc15a942e881f123422c919e88131f9c42d85250936285ca6a4407806a018cc1480bd205910165408d74847708ec0fe42ad85020ab21ffd4cb03790ff602980591de90fbe30281270c7625221f6c1cd24110f9676a861f1de50f860b1904087b3129c36a43d78ed65a7212bc71904ad0f0e2599258877b009400d8242877741b424d9072872b03b48794233a4fa08ca193c755064d0d0e1a1958117350e1e2538f1686ff1c941bf4247848e3b321bfc79921f90dee33f86812e410dce2ee93832b2d0dc65d481e314190dae12196252c4d0da634788030de90d9e9c5913f2c810d4629992ba86870e041c18bae865302ac48c432786225d8a191c3cf14ad089618782248643048420497ec810f101404385908113048404442578e3a1c841f741fbaf8e095a078c017024204440fd80f086372fbc3348bec8633264c90f43139106143a151c2a304e5095e2c78312844b089412b431389ea358a11fc69326aa113411f430d8092090a185c931276d0c1e5a286eb29f90b96141821e8237021408d4233876a0b92027c08504661024090804e822f045c2688113022e043c179943304fe1a0437c42498f360922182d20d23fd091e045859f2732091c0dc429f8b3e021cabc4117822e1574087811702260c140058569053d0c162fc827f088e15e4482828128650a7e045859f273206e40718d6b25d909be9f28272847f08fc34241178016045c337896a84c3112c0154117821e27140458261089a045c2c8426184c2043c4e2875906ee1a4c2cf826f260610043d296eb1d9a112c171829f086e6012171c22504662564483426f8eb21d84130810f138a022c1bb869305c60a7c10d826f23aa52e4abe90f517b90b8e3098e6f21fa15b4c0387a4853f0c0c1418a0a84f347ac8fa426f81160e241c1957f2b8a590c62b4261821e09844e2817b02f24e62130c15b08ae043c4e2828901163beca048f50849f0faca1f8512843f164ca69821e8497) (ReplayFast.packedGroup 6 0x41c40598b5f01d60564834830f08aa3dec018843500c641b43df848f0312032c04d906720de01c44e944558002017c075816f02a5080e0bf805f00021c7c38d8e3902b60294788417f80be000438f871b015238e476b817f20d6080c0ad80a51f86057c9fe85eb1ef6146c1f6d4930ad9080e0bf906b0152029c2e290670b4e3d0c76b80010e361c840a290711c724b443df882108aa115c22d906f07aa13c480683ed11b2066c7bd80e5009600ac485821520ae080c8324455a5a21f043e68001014e5024a5d828908a905fe05380a90b4e3d0c76b85c520ce00040bf849985120a5422ac28d20ae4194107828682ff0514838845f02fd07b62b781ec87db000438d8721014e38e4144828d07d907b6a82906e80bf147c0f6906b028a41c476b853500be41b20f6c14520e207b42478423886a41b21f6d40320c90c769008ed683db147c000814520e20c7429a853920da3f0c1f68ed70422484481291210bd645fc8069315276207b42e5974a87db056c00080a71dae057c7bd80e50096146c0968309076104be0ca800b025d0da676b802f00d602cc904431da0d202a40538369204a171483382b7063a3d0c76b802f00d602cc29c83ed1f850da676b8145042241c218ec14520e2032476b9025042314d4211906c83431234837414f829e3dea06aca152019000600083690152029c06a906d031240942e2827483133d0c76b802f028a41c424780b303a60c74211827d0f9e1ff4403886b10ea06848358189097e02dc22b845b03cb4034be9906e8313051483880b30bb2594c2b7821108b641bc2c1900d033206fc0f283810311084605994c900ee24f410841a183424b821b4c00101923b5c812827d24020514838800101aa41b476b80c9204a108c0659067091e02cc05487bf0f8e1f24433883110f20da426185d920ea23cc83485d50eea1e3483b8d290d69108e28f853916de3f0a1b4c0cb20ce05142a0907086ab032481280cb20ce3b5c0a2907120da123c02c80b3006a436403186370f7e1f243e1885110f20d5436b86dd20ee4a9c83481c33186487410b906486ab0514838885b240a147c06490250196419c247805901665eac261906f0bb213fc806806d037e076c958852084fb40942698ed681ab03542968f4281ab38e4054800120ea10d48358535028a41c4059845f01aa419c0678ed706aa0d6483b827d2f8a5a7c83787872f561b5c88243598926128a13ed06b028a41c422f8073000202cc71c930504fa41bc24684bf0bb21b1cb4a4355a04a21d443987c30f9a14fa13ec57f25f629e4b2940d5800210d4835814520e2117c0398e39015241d429a82db0dbe3b5c06a827d0bd6173cc3f849320de41dcbe2857f260909f60a29071016641d48fa86df278100060008279828a41c483985db204a033c13a417f84f22312000d073000241b42968f4306aa409405c852720dd02e676b802f02fe0514838849128ea033c8338ed700d601640a29071092202cc0548e3908ae117c340867d20d641941ea946f056602e441291bb104e1f0c3eb946325a2145c0e58fc302b6013480680e908a902e614682b300b209f410181ff20ae215c29b80b90396073c80680e91f850d5676b829182fe05148388491016600bc18e87cf10ea12fc22d906f0d02419414881a100e90c760e9814520e238e48db87c325a2056c78881630a263dec07080ab0a3e1d54299920503be41ac1e2851b12160da20bfc14520e21244059817f20de0f3c22d84bf10e621a4220417fa0ee0d648338ed7019e409402c814520e205fc21190e310ea21c43e18499112e4b44356835502b63c440b1851f0639108e1ac9067019e40940e28ed7028a41c424880b301521a9c354842320d6126443a8899097e16f422b856f28dd12668db87c325ee4884968851f1f86056c0b1831c82ff409483b806b028a41c40bf86d920e90d660358059028a41c424880b3015238e415c8b9910ea21cc43887c30f9a22a411090d30a2e073c834900d1dae149c7e1802f25a241bc074849902b6115c22f81512f8e41ac1ac97fd223a215a2a0c6df20e914b606582748a2f3b5cc5e9056800341cc000852d20de145c7a180cb0a81145e83980010a2e3b5a2a0d06705720acc290d0770d02419228bc09d028a41c424880b30a42419c06790250a2e3dec0b1819d0a77471c96845218a4221d429bc7c323e9145e0a29071092202cc29b87c910f2145a29bc53b25a114b60a29071092214b443a88730f861f3429b90670196033c7a190251dae116c29fd4c925a23dec29dc15b1e2214f40554537856e0acc83485371e8647d476b4537a0ca05148388ed7317a415c14e91748a5b051483880b3097e116c7a180cb0a5a419a000c14520e241cc24882971e86032c06490670a5a3b5c0299025028a41c424880b310e20004869815b1e22403429e97c68003014c43a88710f86050c00080628a4305142969070852f05148389073092202cc03582971f8601540e788a90a410a5e0a2907120e6124405980a9014e0a5c81297c31dae419c01780650f9214c643c852da2d241d2293ced7005e0514838849130490a5e035814520e241cc2488527052e050a293c14520e202cc290c8710a2f12fc22f8421886a41aa14bc0531dad08467bd814f20dd05160668f431dae08440a292d0829f06540cc900d01c6))) (q (ReplayFast.packedGroup 6 0x108202fc53d1e8601e4812815b03d64a1c7bd80372e6a40340cd827501de147c05d906d00b2017cc17906e80bf01e4812815b250e3dec01b9735201a066c0a880d7004a000410b90690392462c83282c700bd085e16585b529960eb43a6879d021907ae28f82751e8601e481281eb1ef600dc101819504da16d4214821684db3d0c13a81eb040606547bd8037064e147c03c902502b60d8c0ac8217a0ea0004836982f20de3b5c19e8d29041f0b3425692d2840701e481281ed82b600040fa41eb828a41ac0ad81e98016054e07084ce829f00bcc5c87c10f9a02ec03b9475032a17640fb41459e863b5c22f87ef0f821f349598393118904be1d38fc281df124c24890770fee41ca03cc0791dad03ae16380b985360a1a03cc1d302b6058c7888f7b01c201e429e81528143002c095407983a609f41dd906d02c63dec78880e1017a056c0a9851f0016133c835803521d24b0202fc06b050e1a04144907700ea0b1440a400180021c6c03c902501723d0c76b80a1032a017c0ad81630a263dec184804307dd017e05c8f431dae014c065906700be41cc03c9025038a051483885db01de124400080b324021efc3e287c9101221e49d881eb21c6403416e90d281ab014c0e2849125621f0c90040a181723d0c065906700be41cc03c9025028a41c42ed8491014214c440540a181723d0c05080cb20ce017c8398079204a07140a290710bb6000405981e903ce0efc0ad906906a6144a05cc05f20e601e4812814520e2176c24880b3017212fc43987cd01aa01dc0178ed681ab03ac7bd8079204a03bc0ca819901a902e60a2907108be02e483540eb828a41c402f907300f240942ed8491016600dc0ce817f20d602e43e98076817303bc0a290710152115c22d946f20dd01e600080a9014e169c0678f4320ce126405c87cf014e02a42d38f431dae00bc077814520e202cc9858bc700f241ac837845728dd02e60978f7b014e02a42d38f431dae017c8398001236e1f0c968815f1f8603ac1d381590a3e41b413c956f017104be077805f20e6472c80681cb000204bc10780a70152169c7a1806b1dae00bc0679067028a41c402f9073092247d469687c105720acc3e6907720ca0a1c3408289178e41ba097c0a70152169c7a1806b1dae00bc0679067028a41c402f90730922415c8fa8d2d052a1f0415c82b30f9a41dc8328bc7042d03be2b780ef029e40340f68f430332066c8128f7b019e04bc024826c825f00042b780ef029e40340f68f4303363dec072805f1f6204ba0f6c05f00021c842b7814f1f62162c80680ef032a032481281971ef60394021987108a61aca0a7c0ef032a4c5400040ef829e03ba0c4c15f1ef50566075853d074d053e02f827881df03bc812814f1e86017c8398159013a0a5c293906d017302e4837415981660514838805f20e612440a78f4301de409476b80cf20ce05640bf906b000216ec28f81891f862d7c83482b706d1056629b889881df053c7a1814520e2017c8398491000202cc0e985db038a056483480ef1f8605fc83581890b7622744058f1103cd062602f90730a4a108a0bfc45f0fa64aca0acc05f20e607140a290710bb6074c0a78f43000202cc0ac81e702b63b5c78880eb02a614f4148906c82b3017c83981c5028a41c42ed806b092202cc402880b112e21e42de84bf0eee116c83b906f0d020af414b88a900b241b20a7c14520e2017c8398491000202cc06580c91dae419c81280530bb6071405080ef20d20efc15b81e9100a225c11090d30b762654806851f0ad25f1a077c0eb038a2d7c1a9851f02a216ec0ad889d1016079a050c14520e2017c83980c9204a176c0598fc31e221bb4040c8070f860c7202fc001028a41c4059805f02fe40940c480a120d63b5c1018407006a1efc3e087c50ff21f3440480ef201a0204959806103ce3d0c2ec80cb2ca6419c2b783bf030e41a406e815881030284835814502fe080c76b84070f9221e43e288090002017c812818920e202cc0a78f430196419c04096530bb22e640f59077077e15348344081829e3d0c0bf902501de40340cb8f7b0086000407280a120d6080c1aa81451dae101c3df8851010241c42b7950520de0f6c35995d130e103be050906b028a05fc1018ed7080e1efc4288081000241c4077819129be07b20a7c0a120d605140bf82031dae101c3df88510102409400090710332053c806906f01de0644187c56f2a090206040900d032a0284835800100be05fc8128189028a41c40598ed70406101c01a92e10f7e1f140308f430ff2202406581e720ce17641df965320d215bc5af8215830e03747e14081832a0284835800100be05fc81281890e361c840a290710166029c71c8ed70406014c20392e10f863d0c065835500fe0204833940328ba4194837848d256102860508ed68313070c0e0906902b32d7c7e1414f833a053a050c17f204a05647e181c10406014c000814520e202cc21a906d091e0624065906724021f0c9589065042a0284038806d20de4034077809a814300040bf9025086a41b40c480cb20ce014c0ac8fc303820514838848f0166080c90087c32562419410a805f0e420c3c83481db20ee2ccc077945901410c3e0bf9025086a41b40c480cb20ce0514838848f0406014c4e987bf06390566101805302fe409402f8001028a) (q (ReplayFast.packedGroup 6 0x6540a28f4325a202d422e92de828b0464070816f003e002cb4d41199f8604648374143a0ae187ca53411980f241ac025805f086e3b5c83684952556012c21b906d092a3b5c038807920d6007c28f852520e6129408c902502ee0fb42ea4119894a015402f8001017a07048fb87bf022b22a405bc2b10161019e76b805f00cd01e621c804a80c3031402f802f25a21f043e287cd101201dc9e780b708ae079202ec0c500be0c12025d07100be01742ad817702de409476b8fc3009641b421a906b20ea60a43df885100f241cc08a8061201901e602f98290f9221e43e28809018a176c24886ed233e065403c4115895e13fc837830f0b9d018602f98290f8221143df87e7006a41b40e08053018a000471c806d01ba45fc90a874100c2050c45490730926123483b906f0aa64c1c1ed9069065e04643d581ff0056012408a905700f2540a08cc3cb079a49e2030c05f30521f1440481c100020ac420a85db20e612bc058404b80ba05dc812816f1f86070476b805320e203142ad805f091e2dbc2929073028a012c0c4900d00da063c8dc81a720ce04647a1802f033223641c58060834f00040ed82b720ee154c834411980ba3b5c0bb902502de3f0c0e09071018a156c5b7852520e605140258189201a063c3fe805f04e607048de8195023212d20c7ced700be49d20c4d0751dae014c02f84ff20de49d4247800110ea101415880b1096641dc1ac806f0572115c22d906520ce4fac7a14145882610ea02ed071028a3b5c02e818880f3000422b845f13363d0a02ec05f031e41acc1487c910f21f1440487bf0ff21f9c81280c5003e03d4000819525c23d0c0d481b3201a01b40df81e70bb641cc10880ab0ada3f0c02e917f2faa01e452897ab2275063e8128189031e07a47e1418f886a41b476b80c5003e017c5b7851f0a4a15b4839949311de17442b781c1032a007c02f87ff2faa403407191551ad657a40d390688313007c0504145a0e200040a2906b086a07d48388ed7018241b402f8195035a068c7a1900d005e4b443df87c10ff21f3403b93cf08ae41bc1ea86fd045e133c0a980d71f86071c20481872fa241ca0a2ced703f2017c0ca81ad25c23d0a03cc0c500be3b5c0298035305201843df87c51012079c25c88a905620b74833950f04e5017643b936e803f007c83885070a361454835855100f2115c02e8ed681230244c0f8a72812319ac424405d80be38e4060803530521f043e4884510f201741f883f720da0f141e4906f20ea5f141ac861f20ee415c9838655121501e603c851b20d6007c838805f0002158c2a88a4108be3d0c4cd81230d3e28c203cc51b20d6007c838850700be147c048906d078e051476b803500f260a20a2c51b20d6158c000845f1e86271c4cd9025032a06a48068ed7037e147c02f8035305201843df87f901563f0c08cc381278902462b085630a3641ac28a850700be000471c8ed720ea030401a98290f7e1f043e487f9108a21e4048845f08b23d0c83789c70086266c2f683db2f8a40940ca81a9022215bc113900d02a206fc10a409180be291c1fb83590cd619bc83b8a430d72291203cd0cf0f81007e28d906b023241bc1e480790a0e017c2b185510ac23b5c83a83f520ae02448d9907520de0bb43158d1904ea117400f8f4281230244aa891cc8233146c03c805f000238e425084e30a32158c2a884370ac210bc83a906d031243fca708145023207ec7e185250baa41ca0c4ced700be141c28d906b00f200042509075086e41b41e383f520ae138c21785510ac6146428a83e30052114c048800b1ff6564c1b5409180be174452a907280f3115c03c80912049051652d89b914b90246283851b1dae41ac05e803500be10dc031906d0f82211402e407988ae141c02f84010aa241ac0b68fc3086e3b5c83a906d006a0174429885910b610243e4987920e601a483b87f720cd017e02f907100f240940ad80010bf207dc0ca8079204a017c83885f901223d0c76b802f016a38e40a281af087241ac842843723ea41d413a906d0f7e1f041e3885b0f9a4e8c03b907708ae35a20a2c079204a3b5c7bd815f1f86017cc8490708123017c8388079204a080c0d68f7b1dae057cc848fc280bf080c03c902502b600040fe805f00f2409476b80c1034a40340d8814520da123c02c80011c7217ac2fd90730ee6072c0c4906b008e495423e82a50122145c83382a10f864ac4832418980be01e481281a5201a06b47bd8ed70bd641cc0e585d90062051406d806d20da0f1c060848f00ca4824a3a8b530f920ac422c891b10f2169c83784c3095a1a9c83b414fa0da55bc20f906f11a234a20a2c05f00f240940a28f7b035a07b20a2ced7086a41ac0608079204a056c0af8fc30a7a0e9cbe38027201a41d40a292e92f8a637c839906f20ee15cc22c95052da20d620a2c15b00f2409476b815f1f8614f40ab83a7000210ac0c780f98b6a09d202fc14520d609d402f814f1f8601547a180bb00f240940ad80011c723b5c0af8f7b278641a40fa94cb01f206540d785eb0bf640343b9907301ba12440b8918b20de19ec832414f9f86056c71c832d0016053c3a791a5099e062476b414fa30e0d6a02fced703d601e4812805f1e86056c13a80ef02ae000483a80ed029e41bc1078d290cc221fc2b394ca829f116c0a741eb828a) (ReplayFast.packedGroup 6 0x7c01b8f7b00aa40340cd8ed720d600fc02f811911b2115c14481b080ab00dc835801f1ef6017c0268fc301b20d348398055086e41b41dd806080ab01347e1834d20e6073c00f8f7b01b20154035803720d600fc02f800120e202ec04d849120da12a405882b122ce019a04dc48f00c3535429287f110ca4b0201bc01f1ef6017c01b8f4303b610d4836843920e2002405d819d033640948068ed708c61efc0268fc308120d34839404d81d20e9a01bc3d5003e3dec02f8001029e11c4023808f032a3b5c018843920e2030403187c122f200dc20885070ac6042406c80db1f865f1c8064037808e0004238808f0f6608b404d804d28e2164c01b404d809a10e4838814f086a41b476b80c1031e23042479075008e0004238808f095612b483994d320ee34a433086d9087e1aba01bc00108e21ecc116809b00be007c7bd8ed7006210e483880c100c61efc023808f28e2534c0c68036809b011c00084710f660f54b7797fa806f1a540ca92fb0956403400f80011c7206dc09b85470be20a0483292cb20d2154c3c2868719aa01446b1928b0765004e25783db0bda000497486130162173c2eb830b0b823ffa004c27503660a2476b81a70026013400f8f7b0342036c80680d91f86002406b812920e202ec01b805f00020464968845708b61f0c83783d50dd213c4106907320ca12440309025041e2db483b906903a201ba009c01303673b5c02f88d8802706cc76b801f1ef6068406c8fc30026035c0d39071017600dc039805f0002331c2f080630f7e1f0442d87cd279e41bc25484ab20da41cc0ef80610a3e0e9c81241a19dae41c405d801f1ef600dc039805f08c6068446c41a7a0e241ac02f92e11dad04a636b90710176007c7bd803700be3b5c970906b25a204643df87c908ae116c3fc887920de076c21a906d091e130c2ec81a720e613fcbe7900d0ade477c0949024834f017c8718409204a3f0c1d380e9034d079600f8f7b00be147c29e98471f8506ce76b905700be5b84833414f886a41b40238471000248b43d983d50a3e007c7bd805f0872154476b907120ea104401880c1091e08b4031818f01361efc43a80d710b606cc0a78fc30a72534a0edc3d50a3e017c000806b086a10e48368ed707fa41c483a80c125a2123c0c787bf10ea216c20c841f002634a40d984ad1f8614e483981db25a5018600f8f7b033a176c03041db84260ac411090688367017c9089121091e007c7bd800122fe60b4a6a900d20d241cc2a384f10aa60b2c22b9077248a419a094c01f1ef6066c06d87bf0f821fe43e68129030d06c600f8f7b201a066c76b803100a6036c036805f000241ac9709071094210dc2fc84e320da0f1c46c92d120ea1efc3e0885b0ff21e9c3e693a303fe04a483b81850cfa1bac13d986d050e4192094c01f1ef6066c00081cb039241cc83484ab0b8216d409441a78176007c7bd900d0336036c01b805f1dae236403181a18f8245e41c7810683331e7ca1241899dae0664836801f1ef6017c0d087bf0f8a216c4048189032a06747a1944d0b0641cc204931b1f850626000843920d641d4c3c907706a2062444741a1803e4b247bd4199803e3dec02f8ed7006202f493b8ed7017a007c7bd8031201a065c02f80630f86000444784a1003e3dec3fe92670332419c2f082cb1e1d06660df8001111e062483b8199086e41b20ccc1bf00da016424e81da8313017c16682d920ce41a40bbc0c3248505164b48274814360a4906840e809312bcbe285830c56175a00fc01f0aba01242b480a08287201c3e18081b0523b5a024c08120d601247a181ad204a06a480681bf003e06542ec805f1dae00d405e94be810301247a181ad204a06a480681bf032a007c04084331dae176402f80bd03ce201c40487c3028647f482b4143a3a611dc71c988d053a0a9c833906507762102040c0491e8606b481281a9201a06fc0ca801f0bb2017c83880c50102079a025c45708e2068425f4049803e06542ec804920d63b5c0259025028641c4030c0b500be4b4403087c520e620242354143809210e48354129a0ca2e54833404b809241ac0ca801f034640340258fc30aaa05b2025c5f91dae1764838804b20e901e60e3805f0fce1fe44549193278a0ac41cf832b076241a2025c1c7005e02d402f811925a2115c22d87bf0f9241bc3fc88792faa15bca37929d091641dc36c84c28093012405a8ed68093007c0258fc3032a176402f8ed725c241c42fc902500921bb2025c01f032a176402f80e102de47cc8398ed725c241c42fc9025038a14ea024c807008b1f0c968401f80be012c03c906b0092007c0ca804508ae11b47a1803b1dae046696880b525bd011683a804b0092128400084e302323d0c00f819500f241ac02f843720da0f1c76b92d111b21efc144885b274641dc3779067052a0a3482b804520c9046636b804b0092128403c906b1c72010c95697f108f60a243b986f30dd6419c83b82b917c23b5a00fc0490096000400f846d1335007e76b8f43009601242508079003e000408c80250036038c8068273001609d4095812909c610bcc30412980be4b443e087cd016a01e4835803b08ae01dc0cc81772049046600f827300165462024c07920d6007c837811901c23b5c0b79075028a04a4021804902863d0a0a2c07920d63b5c01a906f00be))))) (q (q (q (ReplayFast.packedGroup 6 0x16c3ca408f83e2043a011d34503aa1c5c9ce8023022502062b084c480f331d4b5040738ac601c6005951c8087164427a801700865eda037ca2f0712281a036ca01244e1bea035c68f08964e32033c16f02a5018e47a863911ed01860058b7c80bf042c206812480bb312c3348c4280ab168c10f404d89d20532025c40d2365010e02180e30352049a024c4e906690116c24831a803f007c664403787360e5200fc00b1779004e2bc800f8b86075416c951a8013029c166983e80033b5c000800f20de017c21b843520e2012c83540019dae007c7bd80310002003c837906d00be60e2000c03700124094009800102e6143a01bc51f00124094009800f20de007c7bd805f032a3b5c018817300d6013480680370bd617e48399071039615cc06095a6806f0024812800103f9004e7e1906d001e41bc00f8f7b00be3b5c0188013009255ba009c0551dae004c7e1906d0a3e1494839801f1ef600c4007906f20da0f3c24a805f006e41c4060835700c500de8368009204a003c837805f222a00dc2b78477127a3d0c022886a80ab007c7bd8ed70062004c7e180d9001e41bc83684950012409402f906b00c200fc839851f00aa41c488a856f127a4b1c4354055801e41bc02f804bb0521efc428921c806f002481285eb20da003c8378001094a4454aa884e30ade41d449e886b0d8646dc6948eb68027007c7bd8fc301b2003c837906d092a0024812805f000238e422b801320e200dc835845d1e863b5c0309073094a17bc2bb84e3007e147c2e79551084a58e201fc03f25820126430886522421f2404a9730806f3f0c009843920e1004e22b800f20de0024812845b08b23d0c8358047231a45240ca900d0026030476b4013803e3dec007906f20da125402c807100be3b5c018806300f21efa004c013001241aa009c00f20de004c02590710bb6017c01b4009809600247a1801320e2176c06281c500be00040c7880710ea01240f3404b80260714007906f003e3dec02f843920d600fc02584371dae41b405e80630f861012025ced7012e007c7bd843920d600fc007906f0026125c02f80630f7e10dc83690d908123f0c025907520ce062c694404b80020adc15c906924da41da024c195009648b2009c01320e5006e47989d31051002600f8f7b033a0022009c01b002500de0508ed68037003c837801b20da0f3c24a8059003e3dec02f8001087241c476b9075018a00c4031818f0f7e216c20d8d290aa641a40e198c312224192009c00f20de006c836849500b201c402f800120d6004c2528ed720ea02f486c91f71a521efc1a88114802741ac007906f003641b41e7849500be004c838401b801e41bc02f843520d60f2421b9071091a004e22c8ed706ae60a2007c01f1ef60154812800f1e8606740338008801f006c236907100aa409400790730bb61244062845700b9003e007906d00aa409400f8f7b0a6a00dc8068ed71a3615bc00940378a6a0122007c055204a006c2369071018a007c7bd803720d600fc02f8059091e003c806806d01b606fc0cb806f11521f6c3f087ff111901be0378001016d003e039806f003611b4838848f00aa4094062847508e6017c0008e3901620ac43b985e909fe147c29c8fc30382003a039c01b08da41c42478055204a031422b90730bb6017625f805d1dad01be00d846d20e2123c02a9025018a115c00f8f7b00be12ac222907300de07142ed81e7097e06540cb8871201a1024ad08fc280370154812803720d6007c7bd805f0002019c83880c500e6122c25484ab095a41b4839806f20ee07142ed81e7032a065c047900d1dae006cc1490d900ba06443df90e30ade225c35285bc80e7019c8388055204a00dc835801f1ef601cc040851f0a6a14e48368fc3091e4b04891974c810301cc02a9025003e3dec040906d0bda51742b7900d1a363b5a040ced700ce41c4247803720d60f1c02c80730b46015481280c5003e3dec01f843d00be60a486c87bf10b61fe4902873d0102176427f900d00da036c0df81970fc6061c93387a721b613bc17f86092271020602f806720e2123c02c807300aa409400f8f7b000202c41588081201a160c27880270325020603681bf032e13f2039c055204a019c83880c5003e3dec02f9073038a176ca74806f806e41ac02f814280cf015481284370311015600f8f7b006e41ac01f800100aa3d0c03384a108da17e421b84e320da41d4401907730f23b5c02f983480cf000402f907100ce01bc83684a92f8a01cc7e1803720d63b5cc1487c320e23b5c0608053000203e483481cd04ea03bc2f098c320c901ce0b98157028a4b4a037c05f006e41ac76b98290f9221e43df885b0f860304029806700aa3d0c000882300e63f0c1d38173009a055c00d900d00da01bc0e581c920e641a42558547075e4ff2037c48f000246e415880b1095a41dc03786a70572419474c906708ae4faa039c48f00ce01ac02f803720d63b5cc1487bf0fce1f0c06080530002535483985eb09fe151c80682b100da071c8dc406b803e3dec06b80d9025d019e01b906b00be019c3df808080cf147c01b906b10b61f9c902906d0a6a0794839405580aa01cc01b906b00be3b5c05a80670a6a41cc0f291210f8a47da033ced70a3e00dc835801f1ef6017c83684630f7e216c3f392c1013e0eecb9881d680ab) (q (ReplayFast.packedGroup 6 0x1d3c5c2874b10fe1cb438b956b17ce180494098452d2e0c045cd427b97360c042738601210e0fa47739421176e086c55088cd027d0206040856c837b06e4a2981bc826b1cf409a427982765b7a01bc0ed21de57242d48ba5006e2e42136ccdb00162692009c0130225093e3a0813d1076221c89e955b0a5108f62d296908113097c91d97c73025006e044801a845f02245ae422181120882116c08931c5089e04498f481470224051421f81122d4a10bc0892411085604492ae842302248ce420f81124fc2101c0890fbd07fe04488a883ef02243ee41ed811245ca0f5c08922d507a6044916c83cf12cc3c685d483cb4bbc68241df99f626fc66940a7814e02a431241dbab86002cae041d783ae0a3c14a8e4a83af38941468e2683ab5a7409541cb8656042a0e3ca0f063e4a920e0c195021d03a6074817507565f1c29e8e56837f1d0c1ee4191a16e1904853406b8d761e6c035405b80b61d5a0a7c36105aa0d7a09dc0ed0ec1046e080801e814311b49b54089801654ec4a28381128101f60f1936680ab13e427a84f7029e046c0154017802e0154050811700fa2ab4629838300162e8202ac017022e043c3ac80550ac6042c62889db07062e7a02ac01700325944087875900aa158c08589db02d5015605080170032043c09d818f0226239c45388dd110e20ec87687590d2a4c0c2b1810b02ae276c5bb951d246604f48998f3127262e941bc879b01123f444b5828300aa54f209dc0a10032005c3ac838317e6158c085807102ae04f47f283830cd619bc53e825d18bd028600c8017007b31541c1800b1745005e01e8019021e1d6400b83810ac6042c4ed8389171d005e1c0803d021e1d6400b85630216276c59c401780460284087803d003206343ac8017027619bc2b1810b13b60e244b2825d172d04ee3ac8563021601c40ab822a802f43ac46e90ed2c6a239c4538887021e19aca2783e70ac601c40f1913330d23f3c07a8017165632545758c908143045c1c0800b07122e2a01ec019022e028401e8191001604ea0c8d0eb11ba43b41c08117031a5e7c34a866b0c3a1d645fa802318d631b4b1a86c118e500f6337866b007a2ab40da403d8d6e0e041f581910d2a2fe44bb8c8719121cd401e800b0d824e4a0c8c3890f7204660058b0a8143002c1c08389022e2e2c15d95c6803300642a880a1057606d2050c0190aa20464050817d03410466a2783eb036902862a880a1003206440df83eb071204620dfc4c1037e0e240058b80837f2604b2b8389023200f6241914b2f4a237c46e88ad10fa20ec127850b007a1c2c27684eb1a3e5ee4a3c82010f6102862a880190322028466982bb0cd619bc680817d1a09028605081b58016571a050c01907d6513c0508ced02fa0ee467740a187d6513c39782bb0cde452c46f88dd2b0622b443e90ed1076093c28583150e16063c0508c1502fa305a050c0a10b622d6a050c3a10ef60cdc16192bd28f1006608b801900fb31441c1800b173d00662a880a10322045c03e8019070231ca00cc1171382045c00c838117e9021697281b28033452c46e90ed021e045c1ce97a52a8e5d9435185a325ca0e241c08c670b26357410f8c6d17160214ad1823d018a006463741b38b260b941e9821e80fb045c592817d0142064408b810f070231cc03e81a18cde04a203ec6950c26477446e90ed00fa16a40268c1c80fb0e041c4807d00162de203ec39d2286168c03e8c668323045c0c881970aa2602400581a103660e0c08b8197036a314c15d866b0cde33f20dac00b022e065c1c481b397d60aecabe41a1822e002c0d081b1973e0e045c541a7871230220d0c11703370e0c1c48c50832f1aec8d68b6b11da014628880508323063408b800b30121a5458389b10cd60aec2a88b08831f002c5c4418d8016480a0c4c6e10f2e17720bfc6a5084d05de34c91d8829f00a434a861b0506053a0b9d03b2086187c80c416bab8a57220a9cea900e1053e3438aa30d1505366f18772828716b4acb86a506e623d425d88ad1eea0fca094c00b12d503ee07d800b008a56ec43f866913c503ee07d809100160114080812901ea050c0a2cacf0cde06d20a1c5510286051456c866d1aa505160a1800b008a05143369636828b15440a1800b008a0bf4048812f01da26ec6ca810b01da055c2ae8d850ebe11bc46e8d711076005c19d84350c823f7a0a1c00b008a19bc2ba412f828619bc0978ace8287050c0da813d1aa5050e335866d036a04be09e8ad881f702440058045020204a407d80f501021f440e980ed025e0244754800b097904be2ce8ab082532b0cc0b981c8123024453b8a6f0cde21fa093c6c301621e4416586fa824b0e24ae4411980162efa08ad24707a1042e0058376821346b41a780b081f3220c386409b8d72026a077c1c302ed031634a82ac817724dc38596c8802708d4009406b80d654ba05bc87d11260122050c3810045026e3a2879f2b1e1a3cafa402380162e4c1c48c5880271e7c17984cc801f170c3ce858d001e1c6438787430e9e16149a3800b0b861e742c684690cee04dc3ca816b25fa4bfc16a856906ee09d2007c0132ed2003c265401380461d3c04d8013021d026e01186cd16e9025605d817e811f03b4022808f012a21fa04bc0b5277a493204ac1010121023e076981c8047008c04785c30f3a) (ReplayFast.packedGroup 6 0x21fc0388135043609cc94882f30c8218fc03d834711fa20fc08480330a7a3a2473a8e85028e0b040e882271d0504266dc84b11b8501ee392811f10fe18fc32080f70ab60bdc0388135043609cc948870f0e2a0d9403d8e890aa653ca03dc2ef0ece1db403d88d30de901ee07b87150e1e156c392811f10fe01c409a821b04e64a441b282f7021201ea09ac2f3024e04d41358e230c8218fc7178e35096223f209ac76f0e4e1d9c394876d0e5609cc6d98001077a19049e48e6730ea053208fc0f70e4a156c17782f30e221db408f8127026a03b4377810b0d0e4f8c139413585ee200c54e41279c6609ac737411f8ab603dc10d8273252203b4723832b05e6147c08f86ef1d2e0b0ca5a881f10ca10dc9e68e86823f3704394800f0e562a7474886a301824a543df91912a1a43cc58b411d8e561c94af040f78ab609a4164876f0ece1ca43b6872b1b6603dc131801d004a04b40a681511bf6057c03840f784d20bcc3928db304ca38a40198e6f05ee0b2428f80ed10fe03dc29e8e670c7a39c40a385491cd60c8c73440f782121c5408e408981ee02243878715024e047c1b241278e1e1c54134835f023f1554055408981ee0bcc34a87112e761dbc39387670e4a1ca4395808903e215e40938011053606ec08f8269029a023c737411f8e1e1c541b2811f11fe5f1a093c70f1259022617986950e225cec3b78715264206dc14d80110aaa022207bc2f30d2a1c44b9d871503de03dc990829b2476004207bc70f0e2a0db40b7835e81e70a04b9d91708107164c350808b08920fe4243406b81fa0d9a007c00f021d012600b8a690ebd003e08996ef001e012400b805180162572024c04902260cfc035800b0105012600580490816002cae38049001e002c3498051043604ec47287b701da25744e2896b027e4402028c13b11be22b4076816b12ba2714311808b0e0d01260058051036a002c00780f302d603b402482bb12ba04ec47388a711ca1edc076800b12d612eca9e986910da4a3c0c485a303a61a8c16d83af271a1e3c9f1820d053a1dac0d981bc81e7002ca978082814f002c0284085935e32ea041c95d00b703b4ae382bb00a3066c0d8400f821e044c007810f0226014402d879d0b3204dc3ac8569021639ba02dc79d0b3204dc0418f270eb215542b4810b0122055c0978dfa801f003c053823080a3043c024805102260d3c02492f1001e1892028d2f1001e1aec417868f00a21a4c3ce86bb09aa05dc17b8126809301243ce870f0226043c2cc8136809306d43a78049002e1d2c3a6872d0016016c07986d70ebe239447387b7114e03dc09a98492b922f2c5d48bb510da4a3ca9e98690d460b6c16f85a30b4a074c54d81db010a2c3a09ac00b00921d3c00b80f72c3601243a7801701ee0e0c3a68c8500921d3c00b80f7072203cc396875f00b604d41c186d72a7205045fb88dd10760bf4bdc81be82831d2c0a041bf871208e209ac389197503de005872d0e960124079875f00b61c5c09a95c9037e03dc0d841bf8cda55ac4d840f7837e03da09ac05b0092002c396874b01e61d7c46f887d0e9a04d428581bf87ce46ca09ad52f0436139c13683170cda1424c15838901ee32d2079c74f0092005c09a800b12d601ac079413580921d3c00b8389026a04e467b413580d60e0c62f405b8e9e01243498297002e002c3a6872d00b61d7c46f88e710fa224c45381351a82142c1f381bf153e302c4a541bf8e9e012400b800b19ca2f5a09ac72d00921d7c46f887d052e46cc1f394ed03b5016e024874f052e1d34396800b0ebe237c43e8d3f07ce04d4005871700b504d600b961a80b70944586404980920a5c13d87430e9e1c5c02d8c25183e04d41438c42826b1d343a1874f185e1d2c43f86012bb621ec09a8c0480b7012413d805b0f361d0c3878389072206fc34d949715a5016e02d827b0e861d2c43f800b051e08dc27383831ac209f465242378e86232202dc2a504f5012613d87430e9621fc3a7874d0e5a135c024805b1a4e30bc17e800b046e50843008d572dde5ada11bcd0b07ce0fac6ab88352bc1016e02487430e9a135c3a7805b184a30ec61a8c1f0b4a08dc285887b10fa224445190dd2a7a10f41768c4a846f0f9c1f591b31885016e0ed87430e9621fc11b860100b609ec17e80490e9a135c005872d0b4a3a7c97988a104960e242ee8d6109763302125c43d05d908de13d8743051e56ea02dc27b00921d0c3a684d70e9621fc396801f1a26016c3008d870e8609ecb77964a80b70bf4a1083e707d646cc6c340498e2e1a4c9bb80490d261d0c3a684d704f61d2c43f874f0e5a1c5c15382371b1e312c6af8d991afa0bf430085a50e1a5084979888307ce10f49c586852ae6092c02d42a780921d0c11b8d3a80931d0c00595f104f60124152c74d0e865572150d1bf10f60c5428640498e861d3c3a5887f04f61d3426b80490d2609ec38b93770e8656ea024c6010522076c1f383dd009216941c8827d15565bac766843d08f109f630082fd0e1a0fa444183152715012661d88bb0e1a2254441850d00922bb213dc7430e96002c5e1827d12d60a3c022827b2bc10a5e38b871911861e1c9aa427b8e861d2c43f874d00162f445f3874f170a1cb413d429186663472147c717050f55ac0df427d80161d0caf0879b0e86002c5e1874d17a2))) (q (ReplayFast.packedGroup 6 0x1c94394876d0e5606540128dab015e5f1c6d4802101c606a42b684cf1b4a15142ec80b91b6e10ec6de85fd012a51742468dba815f022413480251b5e004402680cf007200243b787110e1e1d9c39287290e565f940dc95cf015e032c6d4856d017217f4069865f07860b3405840d38e4a1cac9748db90c8212f443f40b99b5e1c9c388870f0e4a10dc26d810d1b71009602680110112033c01c826b04d200243b787270e221c3c39287290e5602e47058e0d021202bc6f8856d01a65a740dc802501d6030470e843709b63864086c6630c8204bc43f40eb80661c94085832b252e03ac70740d380121c94394856d015e37c439595cf006608040ca876f0ece1db407181a9099e37242a28e1723ea02d430f94a70f7e1f0470d91910f9a13c412a80750bfa385414480d309b64bfa084c76f1bb606dc0af97c71be102e60268011019e00243b7816102c602e40db97c71bb102e602680110112033c0b080bd032a09ac13480090e521cac0578df300664a543e087cd0172038c0d4812d1b8e007403a8289238a5ce46fb40b99bea02f43b7870f0e2a1c94394872b2d3a06e4012810b06560d9494b82cb017237da057c76f0e521cacbe38240807300243b787670e521db43958e211b8200e40b18e0305ce5f1c05740cf8e565472057c0e103a90226008804d001201260388e130ede1d9c3b68db30092058c055814c80231c443b6973b0e4a1cac02680111cde033c004876f0e4e1c3c3b38729016205244968177021205bc07d80911cda39ac0a691af261a05b409595cf1ba2381c6fd819501ba04bc0b88e69088e043453d8b1908be3992008c0cf009a1c4438787670e4a1db4085808929965cec11880110af1022606781f48023052449682f90022465404440a982b61dbc3b3876d1b8238846eb8e6f11b205e40ce82e6809b1c443b68151015201342548902809b1ca4026800f02a202a4057876f0e4e1c4438787670eda24b40a4817700220be40b7829b021210ec0be848524b6043c0c996b082fb10ec0bb816f0ede1c9c394844f088e354492d8921021d042605480af0e221db4084404d82a215a40bb804c8213062c08441778e221db4c1e404d8ece0524387876d125a0024392816f009a3a5496c88c6829302a40a4416f8e221c3c38a871308a22632026c7270e4a1cac02295bb0e4a013443f4151920a051e39589c4828b005cb0141278e4e1c94652839919f103de393872501ed047e3938725027e398a07bc8c7002e0922024c11f1bf500e60b08dc0801301240be80f7009218dc28f8711024e002417c80cb085a598413482651cd636cc6e88e291cce00e419e40098e221c3c0578008824f1c4438780d303165c9c17c40f7824e01243b380f705d6241436883b681ef03dc024871104d2598209fd511026b005c59b40f785d60bc40248767026a049c73187252a22398c39380f7166d04d64938b58824f5794024411f9b660584709407b8e565782026c72b0cd23582024c72500921cac1a1404980f6012408f804d0aaa1cac4b58017027623943db813f1c8e0b6cacd86e70586051c00b404d80f6012408f8729001e0b6c39387110eda1c4c6cb8d2f1b2a09e447287b70aaa360c026928f1ade08fc68b411f8e4e01ec07680f70e561eba024c7110e52003c03d876d2e7600443938725023e049c336814501da2bc486f80490d0a585c25481351c92000435686ab04d6388c6d7803302a208b421b8e4282a30e9405888cf1c7504d603d863f026a0542024c72700f61ca4007872515e203b4b0487110eda5cec3b786d5095a17242aa8d711b0a013402441518e561c9cc248e711d2609ac71a8dc3071e081209ac7110e52003c03d876d2e76004407690df07b210dcb0b4127823e1c44394800f00f61db4b9d8011026a1a0474b813f1c8e191c74384371d221ca400786811d2e0b0c39387310eba23740a8816f024e190c39387290e5608040bb86a517ca34c4b0584eb09da3704060821482ef1c9c394872b17d234d4b058dc109d613b40608033043d05be62286a51881054674881478656049ca5a8dc1232200cc3df98b8827f09a473741358e4e1ca4007807b023e1cc4388876d2e76147c16d8f171d1e1a1424586a307b212c47488e87079e04fc3ad885d11be2394434887d0f6e110c90e94ed0dc5047e3888729001e01ec3b6973b0022147c33581351d2e0f6436a84b1095a3a442458e871d1e0f3c09f885d10d2110422d8dd70536047a09fd56f1d0d04d633587310e221ca4007807b0eda5cec00882db0ede1cac09a944911be239445687b7027e050435293d7139e2f1468484b707ce0e3c244829b16a90506395896a827f1ca43958555003e4a3c4b741358cd61cc48a6866b0e52003c09a88df04f104d6335876d0e221ca4007973b002204fc14d82991bae04d4719413f915a19ac395811f1bae25acaa48135807219ac6e080b500ca1f043e681c100ed047e388876d04450426447868481ef155400b407b81ee1c942ad811f10fe01c409a821b04e64a4403d8e471b8200cc6e082ef05e61c4c47e848b107e3a5409f8e8726be191c1a38e971cf6051c16081d1045a3a4203dc55b01ee1c9408f887f00e204d4177807b1b5e00cc08488fd027f234c2588a9c82130bcc28f8e3f2c2e051c72180c11496390425688fc80f7156c07b8725023e) (q (ReplayFast.packedGroup 6 0x1db4026805d094e0b5c00e8095055d00966d6861f1b6d007621b804d0082017400e8637000a10e401280090e221c3c38a8713005a520cc02898d00f6028412f809681430134020805d003a0014004856904ee097c94840978e4a03dc13b855b021501ee0048dbf1d0a39748cd8e8c805b0134020805d003a0b5c25386a3000a01ec0168075012b0334058402d805a1c9c04a80ed012e2da43378b70812f2c8487840958e4a09143958b73162a097c58f82fd08c2298203dc7250e52003c03d4075801201d200ec2d7005a001400487270e221c3c3b387250e521db41ec8277001e1e4c1a290df04c60aa4345801d25ae028403ac1d71b9e02e46e5405d808210dc026800500121c4438787250e521db4389865d04ee017403a82a921be052c1a5935f099615b203ac04d0e221db403a405d8e221db404a4041809a00142f3804100b90256167868680bb1c443b6805d00eb43ec343405d80121c443b682af23ca1a12020c5e7086e013439287291a860b5c020856d00ba6014aa8405d85ae00b400280090e4e1c4439287290eda0f6413b814b001e437c43f82a90d164b5c02e91e503ae374a026c005012d01062ad84a50e4a002401680050eda1cac05880cd055e09dc94880ed2bc100b60028009005a10dc21c80251d02370472f8e87264a1efc42d80410a3e549496086370936127474a92a71d2d01066e08005087200940048e5f1c664c943df885b017e10dc743802d0e4a1ca402085e730fa15b474b882d1c8e0b542bb84dd019a02a414a8dd6808310dc74384391d020f1c39287291d2a126c20d84190a4a380c02082d9099615b40ba8e6e80831c3c3b3804d0f1e48aa016cdc1005a18dc00487110e1e010421b84390cc63a1cb0a8e811cbe0b5c1e380bf252a1efc3e3885b1062106c24d8e950aee02547104041800a38ca016c005005a370471980331cf617e47108437008100b63b3870f00ea1e4c00280090eda051c15791e5005902e66d2921b1b9902be00480bf016a373a04bc00904e101d625285a3000a002403a80251d02370472f8e331cf602fc15b809701a217bc271845700ca1efc3e087c310b621443e694bb1bae479474784371d0e10145938eb7127a07340e4873d2c09025e0048e5f1b82001471980bf00ea009471080650f8e20c413880958012397c73d952324c60d0472740418386002472f82b7017e3a1c03282170f8e127424a88311d2e3a3ca9186811c9d00960128db7008236b2049c21d175d01d621980050012370472f8e331cf63a1c05f803300ea15dc2f7832500ca115c23b87c11bae1f34a5d40759b8200cc0048e5f056e1dbc39387670e521db471081c300ea1254747983107aa119c6eb8b1903060b9a03acdc10012397c05f821680bb0db4057400588720012026d61730ed00b6388876d070e1a12002c00500ea00b41b680930e52003c39385690269001603a802d06da025c049804d02b6001439387110e1e1c94395843702ea05ec331804523f621fc081805d012a555a02ec7270e4a0172057c7270e4a3cd433481271885025e133802c812700b41338075005a05d403a80050126056c0048e371c7a36bc6fa8e3b00d21efc42d80af086e38fc20498791c8a4a9c7244093809a01d400287110e1e024c04b80091bf20ad46d4803102b61c9421b8dff0c824be443f8049040e1eea057c7110e1e025a049c7110e1e024c04bc4370cc5024e0268075000a00b439387250e521cac02291fb06da10dc0bd855b0ad2024c43f826d001e005c57887bd1b05024e08181050012190472b8db91c320f04be6404d805a099c03a804d0125025600480951bf238447ee8e36812b02fc03487c5101203bc6f894cf1c19024e0ad800902f205d46d38de11bbe37949128dd8809b01d4016804d02f2369a026c02d009a099c03a800901264a9c21b81791bce37846ef8def017e20b2049c075005a00141338009086e05e46f38de11bbe10746f5404d805a10dc0264075805a1c4438784372ce600b40028437012a1c94394872b04ce025c076887f0126283c09580e100e9025e948802c812b1c9c392804d01f5024e6f386411bbd01d6076876f0e4e1c4438787150e4a1ca41338a0f038e198c1b280e3012621fcb0b84a70425001621b802d00121dbc3b3876d1b82397c7408e87006a0f1c03a82e7000a380c0ba8267012a1f0499240958012397c05f8e870ede1ca43958e47105a3a5c04a8e4f252e519c19580d724d25cd4b4e810e812b204c710808982c601c203ac0091cbe02fc39387290e56099c0bc81c70256391c5078289032a4c9406b87c128ce1f347278075053a375a002ce87009a00141338e46800b057c0048e5f017e4eac3df84091d2a1f9c06c800526223a5c9538e7a809b1c443879672805b00b421c8e6480930ad48bd9324805b00b40048e511b6639c473793270f7e216cc3c8039886e399a016c00904ea1c9c388876d0e56082c0169545053a1a2c8f285550ad217e4024402d85ae082c21b80090e4e1cac01c804d04861a04186802d1ca236cc6e88e4d051a57ac04b404d80121db434082aa807300e41318637001239446d98e671cd200d48cd403987ce1dbc3b684870e4e1c9412f8e6f1ba239a422e8d18804b00d40198e2c8043058ca8e401187125f32004c10f009a004404480cf007209a4004876f0ece) (ReplayFast.packedGroup 6 0x4ac46fe84c91bed00763b787670eda3a1c7408e03003a0b9a010c0091caa395c6fc8de1003b126c292803e803700540088005003a39b40108e1309be002472880530dae1d9c3b684370dee399c24d926d0036398a010c0113212007600e8e6d1bf600440108525007100860028011002a00840ad84370872399c95f8e6480431c943948f1a802b36fc00a8da9039e004400287250e52008478d815b086e10e46dc8db70a4a126c960886122425cc40224021802a0076008843729e500566df80091b62004400287670e4a1ca43b680151e36147c29e8db900b2126c26f84390dee36dc960926d10ca36d415b81d10406030cc848daa802b05d46d94011800a0024c25400580ea00540bd8009003a09c40108075002a00142b4836d0282004400e821b004a0f0439387110e4a1ca439581b5005a33e45d78c192b6e20dc41c88af110655249c5887f2cc2337a016c729036a1c9c395800f002e33ec5d4872f062d008603a8015000a15a41b6815b02820104008801d0e4e1ca43958031004a00840078017005a06d467d8ba91826040c17e95272f9a0ce2016c3c10049008601280093082047414483c100410096c268e1c804347fc3e388310e4a1ca439581b5175e0b84081809d056a12d47064015828200140208011002a0094395802d0dbe0084710402d81123872012c01500ea0504004800500826104008801d0e521cac012802d1c3a37a49e480e11c0201260b08070805b1dbc39387670e521db439586df0dba38841738e471d2e04ac9e481c72d02038414e807f1c06393ca61816101aa39ec2a98e94804b002400e8270802b01d40208011003a001439287290e56005472180251bd204ac0248195035a38c45a58dd4804b009400280150e4e1c9407d8e90804b001400e80151c8601d402080110c6e0094024802d1bd1012600498410e4e1ca4395812b038e06540d6828900ba3752016c7250062072c02440158022050436e86df00ea00240028041308200743b787670e521db43958e471d2e00543df91f500ca375c018802d05cd005615a8053002a3a54248822121a607fc73d8e09039e53fc701401590a2464415a84b325220cac91b824d1c9e005416986810b4e3a3c6878dd680eb002400e827480bb00bc90b4045abba369a020c0051b7a00440a086df1b8100b60d6812a802300140048e5b1b62610400e8e3700820044728817900e100460048de1000a396c6d8801d1c6e6104022810f000a002472d8db1003a38dcc208041001239440ca8031005a1f048bc81751bf20364083817b00223842022c071008300b43e087cd0f861efc02980090ede056c72880411bc2058c0af8e111bf2011402e80c9022a394c16082211cba07d42f5964e80bb1dbc0dd810e808b002438894ff01d2359c729848f041e3972020c15b00121c9c394872b2b9e04ac0ca80411b9e00bc95980771caa115c58c404182b61ca4395812b00125a6c0d680e11c2205846fc402d80121c9c394872b0fde395494a91f500ca47fc7138dcf0062056c6f08e51038e573c095808b1631009600e8005001236f47218e5b1c6261044269836803b00b400280090e4e1c94395805d1cb63a44022801d0082009410e8d9905be33e2012c009000a0094c20802d0e4e1c9402e8e9100ea010494a87c71062099c72d87290eda1cac04a82af0552437c1cb836d011e39dc6f49263025606b470e4075800a39ac02ec02d00ba01ec14490fb00121c9c392872b0122011400e80751c4e1b7cadc4075803a0e2c03a40918012397c719828b1c9d01ee049805d001200140129841005a1c9c39287290eda1cac04b90df072e0db41a580a1008a007404a808f01220abc05486df00f6340c6ee8e2b077e3c540d68e0a815300243948de11bf23c540d681611c2101eec5e87c710621b7c03d40a180120014c2080531cbe38cc73d8e0300660adc0e682111d2e1a04747848d042d025e004802d0eda017415480951cbe393c012921b1c6502563938725003a4b5a049c05d001209da03dc38905d101d639387250e56024c67c405d805a00241338e5104ce39bc00e86df0e561c946b04025804a099c6d94025805a370400e87250e4e00246d880051b7a1b7c6cc89df0e560114063876d04ee36b401296d7043a0abc154983121be36ec1cb834b091a36d46d482b7039a07aa016c02d1b820024002807b00ba00b431b876d1d22025c74b86591d0e10ec737826700e901ee02e802d000a01ec04a86591d223a5c04bc0971c66099c737409780661b7415c82932f590256002807b04b2017401686370e4e1cac7439615087658947198033264a1efc42d8eb71d1e1a0490d8e4e80f700b46e04075855e38ccc188033264a3a3c91e91b080bb00b40048e5e805b0174004802d04ce394202ec075001200b46d880051cb618dc71398bd0f8e097c13b885500b901d6004802d1b62001472d80c10c6e1b6473086591cae10ec247807b04ce246c71398bd00661f0499787cd101e3964c188dcf0d0201d4939407b80123944016c637000a00b40a086db0dbe3a4c32c80051d0610ec0049841008200cc94a932f0f823a2c3e698311baa070440e405d8cea19c439580170ad212f2026c89f0f9201a40ad810a808338c41338e6a805b1cac0028dbd0dbe25aa00ec7110e521db400780ed09f64b72002c0050012)))) (q (q (ReplayFast.packedGroup 6 0x21e0058ef702b607e4095903f02c63e32029c00d0876002ca4985670ab23bdc0ad80831fc2019c7c68163207e5be4b7493fd02ae0e9cbe190b1002261ac0294083801a06542b0800b1dee056c09981610a8640fc0d695cf1aa23d3c22b80b5005e4b7cbee4081801a056c0b189831f1a1564bd9407f8ace003203ec36f001901ce2df807280b31a9402c405b80b60f8477c407b82365722039c00b03f209bc0958f6c80db2f3c5d68bf100862e0a031cd311aaa33dc5f284651b3501762d285a917a5016e7c780ab1359016639c93952715015e27387391065015689f914680a709b42db84d880a313bc11e404d885651ca021c5ad073a02ea01dc56f032500de2c981da80631cf4031402b80761382011c5590019005e2b0800d801600341a14015801a19ca008d4d303b5003608996ef0019003e1c4803c801b0144087800f0022003402a81128023004402e800e8023005c0878113001e167402782250276239c45388dd21da03b42a8800b0642158c039855d2b920044575825d05e6008c02b81db0a0a17449c989751a42424c01b807d22b2070c0514011802a002cae4813b11ce229c47287b701da044c14487590f4a04a4168953d097621b49478057093e4d3c0084017821e044c007801500e6157400b40238aba044c2a88aeb04ba07ec01880f107f6146c31d89610055005e09d88e7114e23943db80ed0aa2002c144838307123154011896d00a625ac57582f327260d242d686a32c2657e2007c015036a0aec007810f0226005c02181a0802b0034053400f8016016c006c05900da003400781170276237c07681130d421d642cf808b002a01ec10d804d09a23b341f3983a80f7167c04586a101be013200ac00d002a045c09d88df00da21f407a855b071200f403bd38b036901b60068015022e04ec46f80ed00e201b44318075820206d2036c1170276237c076811300b2003400a8383115a01d4397807111ca1edc10d83030b5601b4ad981db010e01da036c113001e0bcc0368c7c80ef020c1418503005501d600a81170276237c0898059070601c4006800f0b3e21f46408101282a076c0438083089a01d42804029805201c202cd5550029015e02b80590c9a253203ac283057d005600595530226045c112800b0276237c03a8129002a01dc28181db016e55f203bc2f30b56297c0208307120d01d608b813b11ca1edc46f88ad01da01b4006800e80db1b5c08980410116167c3ac87a500da086c2d580c505b6566c37386a3096e09fca1c8579037901b604586a10c4618a42ff83e701e6131c76640698b0a076a02fc313107101762ae801680a754f4436928f093e004615c8010800b001412b404f800a04da026c00501cd012e0028180808b00140524043800a50aa020c00521f900fe002969e807300143b9402982aa2acc0808a90801b158400640258e823c4a006c04b001a15740148017004a196a014c00b154200962ae805f0b361004014851d09ca01cc01c81db001a1544012801714221a4c3af88df11ba239c449883b114e00fc605895719b100fe0118ceb1a923fc461b40258ac60092014c03f005210042cd804105060b8c18140418246271201fc12102221004020803f04c2351201fc6a102461a7401f4041811604840888284807f00340a295e08073158c200800b008500c6be291cd095e1752016c00b02d500362cd84010016044c1129553009e5bac006811104c100962a88080802354f4c348011038a07a2010c7490ec90076306956b0225006e27380f929090066b6395da802b022c0464011818e07842f14009803e27bcae440058022005400280090ece1db4c258a6d094a084c37b40118022001400d87110e1e007433186d700121c943b680211b6a394c73a8e3b250a09d473d864110fe03b400c804d0ce1008638a802d00220014387801d002a00243b7876d250a0094a8f853906ca0082012c0050eda002494287670dee00548e7800500121d9c3b686ff09be23ac008c0050e1e00c44178005004a0042018c015000a004426d80090ece1db40f386f6805b005400280090ece1db401685830062005401680050eda00e426f84db09a21374a80834f032d00e60168015000a00242aa82292a0100c627f806d09b608a2016c02d002a001400487670eda1bfc37b84df05a61372016c7110eda1a2a00ec0050e221db400e802d0d82437c7fd402d803a004401680050022136c26f8015094a00243b3876d0ab61bdc1099291023d00b6002802589b6554400a40218e4e1c9409f401d800a004426f8015094a096c058401b886e004200ac01b002a004400286d700121d9c39287290eda137c21b84390dee007472e8e7f264e1f1c418802129e63c6c0bd8e1f11e600b473c4021801239749368e7911e6642470f401d80121db43b386f7087210dc26884db09be1b5c3928729003a3c6c28f94f324da008472a8e571ca600d41e3849b03a2106442e88650ff61f2403280bd015e3844a578813138e06540d28e4b1bc238141be80db03090086010849b004a39cc960923d264d009624d80bf03a20adc11740219cfa39d415b818d17c10076004876d0ece1bdc21c84370dae056c0ba817902f6008400e80690f8e20c435c80251c3223cc73a802d85b2265a012c0690f8e20c43e187bf017e014c24d841d081237d46f881c511e6) (q (ReplayFast.packedGroup 6 0x7940108023007a139c46a883d004a027400389fc801b0e3c35286a30712003467b809d1685003600996ef168d00060408000800b00145cf400980fa00060468000800b12ec5d6400180fe001c008800104be61ac8c3801101120d6c1ae825312fe0112000c023000e00040068005007600040068031000a05cc01380491f790016002821b002202643b580890062009c05080170002002c13a824504b600241e981532b9e007a004c00b025601cc0f9802b115606aa002c01101321dac018801700021874132800500120044044800b07a65a04036804a80770f9477d4031adf2003401880110112028411d800d002202643b491ab08765f141ef8684806310c48d5843a804f003401397c70012004400b800b01321dac12096f2804f5be4c8483a7004e4c02004c0110112028400b8001001604ac039802b0cd23e4400b8011011202840058073000204ac015866903f2294c821800b0012004419581b5140a050c563400d8022022405080170002002c1f3800d0ed600c4033891903f201cc015866920863bec7c8819f2ac6058c14889ec805707e400589f3005500c600882330022002c01896e900760c44267815280770044044814e8063004400687690872005c000861d011200c402a803b07aa011c14f801f8c76007a023c011001a1dac2089873008e0ffc13b4055802e002c0fc81f313cd00ee0188011001a1dacb27803b2df2054a01dc017002200343b587690872000430e85d5016201a4bab925b007500c60088089002e002c6b580e5003f0ed41af400389764502000c01d00162a7c00080170022022405080970016168c1ba80af2d560044195800b003e000cb3d86a511ea411443e8371006229340a1938a806352140da4001801600044d385ad2c35000600b800b000229d46c48cfb0e662fa402a9484803f007c533807b00b23612001c06314e1000600880970006429c39e8089014200340c890b70ed6000431e90b90ef20b5c36a823b208227c41948fe30a4600c417d813106bd000e00580112f8a10dc21a800d215e000c85187690ed6116423f8084812f002c1368be31b0633d46cb8a6f08ca005c69740118046001c008406d854609d2008c157002101ae39c84e70b5a44da008c01100d608d4089406baa5e00460038010805b2c2c1c68097006e2a5a008c023002100ae0ee8f6c802301fc00b802d0022002c038802b00d600f40da801b1ebe59640c7401bab9233b46758601003501ae005807f024a00b4015804300d500ae03f8017005a0044005802b014a049403f8011005a005c0528b3100161dd41c48b8116f605fc03640a5807a305c60a8c1102fe06d2015c017005a01fc005802b007a30440da8b77084e0e3c351809d163500ae016807f00160e24ae48b7d03c600ac9c3406f8c02020c01e8a35036a139cb4c88d507d657dc34c8a2e805b00b4005808d00de027e1c08b9c80df0e24016c02d00b7008c01e402d805a02340038a3e805b00b40468c1a805b0044046800b1a022ec467d86010036008600b81b48023002c04680112e1600440058015004600b404680b30d22078c03f8007011a04f47d580ab1fb60e2400580208023005400b8023005a004402d806b80162e9a02dc1e3270e2c0c00584650055004600a8011002e008c01680a5011a002c0da805b007a305cb2c806c80b7005c0da8023007a109c35185ad00d6016c21b8613013d016e0058017000e008c046807f00061b6405c90b7154e2a641ba8246802b002c00a4011811a002c03f80a5005a008c003801700de000c21b96bf2d1a554421c80711da6016c868801101760082008cea9001607cc3bb85a91dfa00440c593c904ed02ee1c481de80df02ec25d806f097602fc0608389198503060d38389007a59640da40bf97662ee45bc8043173d02ee05d806d2a3902ee4a980bb182e30b42798465184502ee1c4803d036a596451d402d80fe00b205cc023045600f205ac4e71ec6451a059c00b07122f4a057d15326e502ae46781fc815300ac010d26b17610036010800c814f093c006409b81360032009c013001902960cc800c81470dfc00640a1a2a2003204fd5910019027617a800c813357f40064097b0aa003204ad5fb0019024ea7c800c8123155c006408fa32e0032046d4930019022e3cc800c81131d2400640878e860032041c79f001902063b1800c80a71594006403f8abe0032017c07f2b9100ae93896e6802b001ca8e4003800e000c03840078ad60032001c00d00163bdc0ad85590ace524c001801503f25be42ea8195000e42c401f8fe10a86073c0d181ad20263d3c2b0843501ba00bcae790a12fba10c401587bf0e8a42b43fc8765030e0dec10c403f801a5ba4b7c81572f861d24c358159007d0056006855900163bdc0ad903f02c6260c0408f8d2f8e1584afe80e107ae04aa001c00b1dee10ec001903f02c6260c0338f8c8007003485290b3000618f485a864100020b5c31b85670ac2021ca49815b2df208ec3cf80131a96020cbe18fe0800f3bdc0ad8088800700342b38561010e42948598ef702b6014c30e8015116e227c42d87c90006106c0038065011302cc05e81fd207d000e00690b30ace158404380530c3a005444f87c911721fec21d8403032a4294a4985591dee027c04c849b092a019485890ad00061204be981872025) (ReplayFast.packedGroup 5 0x59c05e81ec8027005c1c481b52b8a596402d40038046005400180130712005c17e803d036a5214273801a802700241c48bcc8007005c00180150116008c03f8009001657240098b8316ee2df45bd81e3271621f4451838b30d22c045bc80411781004e00b800b000600540118013007a06d49c584e710f630a405340138016008c03f8a09002e57240f1813d02ca1fcc43e80768007005c00f8013002a01fc005807b0006001c0118027152a03f454983810051009e00b808b001600dc013803d036a063c2738301014e21ec08980411e4e2e7caed8ba8804f005c004800b0116021c1c08b8d171e02d42d18b50803f004c0058009189e2dda009c01700ea0052001c00b000e5474001808b004601fc0058013024a078c00f8079071204640208900803f005c0f1800900163004b5088a310fa0e2c00f8aa901462c7200fc0090016022c1c48ff3160201045474013802e01fc004800b007a06d427780132b923044b1182fd0037029c43d40138012002c5ef80170b4a06d489994872826222454980b700232c141c2818e8007005c0038009004601fc005800312fa004401e81b5175a305caca8cee802301fc00581250016078c008807912b5004600489aa8007001c011800b0006547401e807f0012002c00880052b91004600b84ef036a01fc004962310f621f444388a3002218cc60882fd014d0046004807f181244cc65c400380fe002c0928003000e008c005951d002e002400581e300225a8445188a510fa222c899838b07122c044c78b7a8023078c0058389002e2eec5d998691616228c41a887d2ce9000e0038009004601fc005801300225474ae4800503c60e045c780170b4a5a84452888b22662dec0018b78800b00f45bb800500a1004600b8023000e004c004807f00160e2401e81b5003e28d460880110035007e00b81b50b4a000c51794871811000e1f58002802701fc005961b0016004c2d28a9e8027005c39980090016004ca8e8b7f179602d45d44013802e1ccc0048389007a28dca438c128023008c03f8087009a538c04a400d8022003435286a30012002c60b809d153100360058011001a1a943518bad01061a3c01180ad007a1bd4ae484b706561dd4054816880231a8c352800b138a02744b2400d87120044323800d0c020bf439b801f0eee0cc400988d5111214bc02d401f8712004431f800d003e20f447a82fd004e06d402d860105fa1cdc27380570541009e2a8803d227a475c029803f1469007e1c4800d0c020bf439b801e80230e24006860105fa1cdc0088337107a007e46a8013802e06d4273805a802300341c7860105fa1a9439b87750d46))) (q (ReplayFast.packedGroup 4 0x5474ae4800900862dec213838b0d4602745804005805e005c00e8ba9000e54740da800507d62e7c001808f0272008c3518bb1084e00f2002c003000e547409c8bb10046005c0da803d002a01aa001c00700e2002c00b800300ea0012001c01300060042009c02300260014001807f2b92006c5048043013d006e00b81b51762006c01e4013800601fc00480128037476c0ae9386802757245c38b7703c64e1c0118b7c8023002405440058026000c005800900220ecc054801f004e0014000804f006e008cae4805d09023e6a002c0130022007c005800300120ecc05480270052006cae480010046013c01b800500ba12040f1904a80371a5400d40298026002c0018009076602a400f8027002200040204027802e57240ad812b03f23dbc0f181d91525007e008800b0126554a00dc1af000200e200ac00b00122ddc09e803c8023002c01180130022002454c8013161600540098043005d00560018b1680270e2400980091799004e00b800305fa0e240da80131342008c01e813d0e82139cbd887f3107a22240b28167227a0094294852b038a02f4160849b03ee20641d44013802621ec00b8389036a4e2c02d4013802e1cec1c481b505fa20ec4438013012200f402b813d227a009427397b10a520e941d182090a561fcc2dc864502ca) (q (ReplayFast.packedGroup 3 0x3402004c1390005001e0088009000a003400b800300461cfc17e8139000e0e2451f806f0cca2f22006c02300120014010800d001d004600b8009003a001c002802312c6003c0da800d82021cfc17e84e7027a5ec43f9883d1112059c0b2913d004a14a429580bd082e083c3e18065006600d402f95b68013002400e80ff002e06d40018083001200349408a98801b00141c78003000a004400983eb0019004e09c80090712306a006c003000a00341c4802300122c6c01e866506323042008c009034d001600280030272008c03f809f000a001ca8e95c903c60024b54801100c20e743be85a90059004600b8005000e) (ReplayFast.packedGroup 1 0xb003a00141c48003000e27140009280800f000c00b8001004600f44a7807f001206d400389c50d36026c65e8ced0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39294 : (runProg 6 (evenMask 217) (s39294,get4 s39294 0) p39294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h68 h69 h79 h84 h93 h96 h100 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3447,Z7280,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4783,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),(R Z5426 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2509 57),Z6214,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z3712,Z7620,Z288⟩,⟨(R u117 Z1053 117),(R Z4923 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1972,(R Z5550 u93 93),Z1972,Z1972⟩,⟨(R u117 Z2761 117),(R Z6622 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z456,(R Z3923 u96 96),Z456,Z456⟩,⟨(R u57 Z1248 57),Z5193,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z5646 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),(R Z6853 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,(R Z4403 u93 93),Z609,Z609⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5322,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2334,Z5837,Z2334,Z2334⟩,⟨Z3242,Z7109,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7409 u116 116),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R (R Z4813 u93 93) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,Z5463,Z1791,Z1791⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6342 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3758,(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨Z1112,Z4950,Z1112,Z1112⟩,⟨(R u71 Z2007 71),(R Z5572 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),(R Z6720 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z484,Z4046,Z484,Z484⟩,⟨(R Z1336 u94 94),Z5221,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2200,Z5750,Z2200,Z2200⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4465 u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1566,(R Z5342 u96 96),Z1566,Z1566⟩,⟨Z2396,Z5868,Z2396,Z2396⟩,⟨(R u126 Z3302 126),Z7158,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7450 u28 28),(R u1 Z45 1)⟩,⟨Z910,Z4850,Z910,Z910⟩,⟨(R Z1894 u53 53),Z5496,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2623,Z6426,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z341 7),Z3821,Z7775,(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z4978 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u36 36),(R Z5606 u96 96),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2856,(R (R Z6762 u68 68) u116 116),Z2856,Z2856⟩⟩,⟨⟨Z512,(R Z4259 u93 93),Z512,Z512⟩,⟨Z1369,(R Z5240 u96 96),Z1369,Z1369⟩,⟨Z2226,Z5790,Z2226,Z2226⟩,⟨(R u57 Z3034 57),Z6941,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4610,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1620 30),Z5379,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2427,(R (R Z6022 u68 68) u116 116),Z2427,Z2427⟩,⟨Z3352,(R Z7213 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3647,(R Z7537 u116 116),(R Z162 u20 20)⟩,⟨Z961,Z4876,Z961,Z961⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5519 u93 93) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2662 u116 116),Z6530,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u20 20),Z5023,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2076,(R Z5624 u96 96),Z2076,Z2076⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6815 u68 68),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z551,Z4346,Z551,Z551⟩,⟨Z1391,Z5297,Z1391,Z1391⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5815,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7046,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z776,Z4722,Z776,Z776⟩,⟨(R u65 Z1703 65),Z5402,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6126,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3412,(R Z7252 u28 28),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3472,(R Z7292 u116 116),(R u1 Z9 1)⟩,⟨(R u1 Z827 1),Z4789,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1753 100),(R Z5432 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2522 57),(R Z6286 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z292,Z3718,Z7657,Z292⟩,⟨Z1076,Z4931,Z1076,Z1076⟩,⟨Z1976,(R Z5556 u93 93),Z1976,Z1976⟩,⟨(R (R u117 Z2769 117) u125 125),Z6650,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z462,Z3967,Z462,Z462⟩,⟨(R u121 Z1265 121),Z5198,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2145,Z5716,Z2145,Z2145⟩,⟨(R u57 Z2946 57),(R (R Z6876 u68 68) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z623,(R Z4426 u96 96),Z623,Z623⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5327 u93 93) u96 96),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2346 u125 125),Z5842,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3255,Z7123,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,Z7416,(R u65 Z33 65)⟩,⟨(R u84 Z894 84),(R Z4819 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1796 100),Z5475,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6362 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z3763,(R (R Z7752 u28 28) u116 116),(R u71 Z322 71)⟩,⟨(R Z1124 u94 94),Z4956,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5578 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2834,(R (R Z6738 u28 28) u68 68),Z2834,Z2834⟩⟩,⟨⟨Z488,(R Z4067 u93 93),Z488,Z488⟩,⟨(R Z1340 u94 94),(R Z5226 u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2212 u44 44),Z5766,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6900,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z683,Z4554,Z683,Z683⟩,⟨Z1577,(R Z5346 u96 96),Z1577,Z1577⟩,⟨Z2404,(R Z5962 u68 68),Z2404,Z2404⟩,⟨Z3318,Z7189,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,Z7456,(R u65 Z69 65)⟩,⟨Z932,Z4858,Z932,Z932⟩,⟨Z1902,Z5502,Z1902,Z1902⟩,⟨Z2634,Z6446,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z362 71),Z3825,Z7790,(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z4983 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,(R Z5610 u96 96),Z2059,Z2059⟩,⟨(R u117 Z2863 117),(R Z6786 u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z519,Z4278,Z519,Z519⟩,⟨Z1374,(R Z5245 u96 96),Z1374,Z1374⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨(R u121 Z3048 121),(R Z6992 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4622,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5383,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2438,Z6042,Z2438,Z2438⟩,⟨Z3359,Z7222,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3663,(R Z7588 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1001 84),Z4884,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1952,(R Z5535 u93 93),Z1952,Z1952⟩,⟨Z2667,(R Z6546 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z424 65),Z3864,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1208 u20 20),Z5037,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2089 57),(R Z5630 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,(R Z6822 u68 68),Z2908,Z2908⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4362,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1423,Z5302,Z1423,Z1423⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5820,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u126 Z3201 126),(R Z7051 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z782,(R Z4737 u93 93),Z782,Z782⟩,⟨Z1717,Z5407,Z1717,Z1717⟩,⟨(R u108 Z2486 108),Z6150,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3424,Z7258,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,Z7329,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4796,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5436 u96 96),Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6306,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3733,Z7724,(R Z296 u69 69)⟩,⟨(R u30 Z1084 30),(R Z4938 u93 93),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1986 7),(R Z5563 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6682 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z473,(R Z3998 u96 96),Z473,Z473⟩,⟨(R u121 Z1277 121),Z5203,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5731,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z6887,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4441 u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5332 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2382 126),Z5851,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3259 u125 125),(R (R Z7135 u28 28) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R Z7421 u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R Z4829 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1817,Z5480,Z1817,Z1817⟩,⟨(R Z2610 u116 116),Z6382,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3782,(R Z7760 u28 28),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1129,(R Z4968 u93 93),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z5585 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2847 u53 53),(R (R Z6746 u68 68) u116 116),(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z492,(R Z4202 u96 96),Z492,Z492⟩,⟨Z1358,(R Z5230 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2217 108),Z5776,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3020 57),Z6906,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z693,Z4570,Z693,Z693⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z5351 u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2409,(R Z5986 u68 68),Z2409,Z2409⟩,⟨Z3325,Z7199,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7463,Z88⟩,⟨(R Z941 u20 20),Z4865,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1911 117),(R (R Z5510 u93 93) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2652,(R Z6494 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z369 71),Z3830,(R Z7830 u116 116),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),(R Z4988 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2068 100),(R Z5615 u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2868,(R Z6794 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R Z540 u79 79),Z4306,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1378,Z5270,Z1378,Z1378⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5801,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u121 Z3058 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4654,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),Z5388,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2450 u79 79),(R Z6062 u28 28),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3376,(R Z7228 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3689,(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z4891,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1957,(R Z5540 u93 93),Z1957,Z1957⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6566 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z5042,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2099 57),(R Z5636 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2920,(R (R Z6839 u28 28) u68 68),Z2920,Z2920⟩⟩,⟨⟨Z578,(R (R Z4371 u93 93) u96 96),Z578,Z578⟩,⟨(R u84 Z1434 84),Z5311,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2308,Z5825,Z2308,Z2308⟩,⟨(R u126 Z3207 126),Z7075,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z799,Z4745,Z799,Z799⟩,⟨(R Z1734 u36 36),Z5416,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2490,Z6174,Z2490,Z2490⟩,⟨Z3430,Z7266,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R Z7401 u28 28),(R u65 Z19 65)⟩,⟨Z859,Z4802,Z859,Z859⟩,⟨(R Z1787 u36 36),(R Z5441 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6322,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3753,(R Z7736 u28 28),(R u7 Z306 7)⟩,⟨Z1103,Z4945,Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5567 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),(R Z6713 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z479,Z4026,Z479,Z479⟩,⟨Z1316,(R Z5208 u93 93),Z1316,Z1316⟩,⟨(R u108 Z2175 108),Z5740,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z2956 121),(R Z6891 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,(R Z4450 u96 96),Z654,Z654⟩,⟨Z1554,(R Z5337 u93 93),Z1554,Z1554⟩,⟨(R u126 Z2390 126),Z5860,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3291 126),Z7140,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R Z7444 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R Z4833 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5491,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2616,(R Z6410 u28 28),Z2616,Z2616⟩⟩,⟨⟨(R u7 Z337 7),Z3794,(R Z7767 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z4973 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,(R Z5601 u96 96),Z2038,Z2038⟩,⟨(R u117 Z2852 117),(R (R Z6754 u28 28) u68 68),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z499,Z4226,Z499,Z499⟩,⟨(R Z1364 u28 28),(R Z5236 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2222 108),Z5781,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3030 57),Z6911,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4590,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5372,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2418,(R Z6002 u68 68),Z2418,Z2418⟩,⟨Z3337,Z7203,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3641,Z7513,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),Z4870,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,(R (R Z5514 u93 93) u96 96),Z1925,Z1925⟩,⟨Z2658,Z6510,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z389 1),Z3840,(R Z7852 u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z5016,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2072,(R Z5619 u96 96),Z2072,Z2072⟩,⟨Z2884,(R Z6810 u68 68),Z2884,Z2884⟩⟩,⟨⟨(R Z545 u79 79),Z4330,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1386,Z5278,Z1386,Z1386⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5806,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3071,Z7040,Z3071,Z3071⟩⟩,⟨⟨Z771,Z4686,Z771,Z771⟩,⟨(R u65 Z1695 65),Z5396,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6102,Z2454,Z2454⟩,⟨Z3385,Z7243,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z270,Z3696,Z7602,Z270⟩,⟨Z1023,Z4901,Z1023,Z1023⟩,⟨Z1965,(R Z5545 u93 93),Z1965,Z1965⟩,⟨(R u117 Z2749 117),Z6590,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z450,Z3884,Z450,Z450⟩,⟨(R Z1232 u96 96),Z5048,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2119 121),(R Z5641 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2927 u116 116),(R (R Z6845 u28 28) u68 68),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4391 u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u30 Z1449 30),Z5316,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5830,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7084,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4750,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u100 Z1739 100),(R Z5422 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u108 Z2498 108),Z6190,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3441,Z7275,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,Z7284,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4785 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),(R Z5428 u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2515 57),(R Z6226 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z289,Z3713,Z7624,Z289⟩,⟨(R u117 Z1056 117),(R Z4924 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,(R Z5552 u93 93),Z1973,Z1973⟩,⟨(R u117 Z2764 117),Z6634,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z459,Z3935,Z459,Z459⟩,⟨(R u57 Z1250 57),(R Z5194 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R Z5650 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),(R (R Z6854 u68 68) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z615,(R Z4410 u93 93),Z615,Z615⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5324,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2336,Z5838,Z2336,Z2336⟩,⟨Z3245,Z7111,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,Z7412,(R u65 Z27 65)⟩,⟨(R Z888 u20 20),(R Z4816 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1792 100),Z5470,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6350,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3759,(R Z7745 u28 28),(R u7 Z317 7)⟩,⟨Z1114,Z4951,Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z5574 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,(R Z6731 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z485,Z4062,Z485,Z485⟩,⟨(R Z1337 u94 94),(R (R Z5222 u93 93) u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2204,Z5752,Z2204,Z2204⟩,⟨(R (R u121 Z2964 121) u125 125),Z6896,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z679,(R Z4466 u96 96),Z679,Z679⟩,⟨Z1571,(R Z5343 u96 96),Z1571,Z1571⟩,⟨Z2401,Z5872,Z2401,Z2401⟩,⟨(R u126 Z3304 126),Z7175,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R (R Z7451 u28 28) u116 116),(R u65 Z66 65)⟩,⟨Z915,Z4854,Z915,Z915⟩,⟨(R Z1897 u53 53),Z5497,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2626,Z6430,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z342 7),Z3822,(R Z7780 u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z4980 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u36 36),(R Z5607 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2859,(R Z6780 u68 68),Z2859,Z2859⟩⟩,⟨⟨Z514,(R Z4262 u96 96),Z514,Z514⟩,⟨Z1370,(R Z5241 u96 96),Z1370,Z1370⟩,⟨Z2228,Z5791,Z2228,Z2228⟩,⟨(R u121 Z3045 121),(R Z6961 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4614,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5380,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2430,(R Z6026 u68 68),Z2430,Z2430⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3649,Z7538,(R Z163 u36 36)⟩,⟨Z969,Z4881,Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5520 u93 93) u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2663 u116 116),(R Z6534 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3861,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1204 u20 20),Z5026,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2080,(R Z5625 u96 96),Z2080,Z2080⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z6816 u68 68) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z557,Z4350,Z557,Z557⟩,⟨Z1392,Z5298,Z1392,Z1392⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5816,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u108 Z3116 108),Z7047,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z777,Z4730,Z777,Z777⟩,⟨(R u65 Z1704 65),Z5403,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6130 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3413,(R Z7254 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,Z7302,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4790,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1754 100),(R Z5433 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2535 121),Z6294,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,Z3719,(R Z7658 u116 116),Z293⟩,⟨Z1077,Z4934,Z1077,Z1077⟩,⟨Z1977,(R Z5557 u93 93),Z1977,Z1977⟩,⟨(R (R u117 Z2770 117) u125 125),Z6654,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z467,Z3986,Z467,Z467⟩,⟨(R u121 Z1270 121),Z5199,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5723,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,(R Z4430 u96 96),Z625,Z625⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5329 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2347 u125 125),Z5845,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3256,(R Z7128 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,Z7417,(R (R u65 Z34 65) u69 69)⟩,⟨Z895,(R Z4824 u93 93),Z895,Z895⟩,⟨(R u100 Z1797 100),Z5476,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2596,Z6366,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z328 71),Z3775,(R Z7753 u28 28),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),Z4964,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5579 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2842,(R Z6739 u68 68),Z2842,Z2842⟩⟩,⟨⟨Z489,(R Z4070 u96 96),Z489,Z489⟩,⟨Z1341,(R Z5227 u93 93),Z1341,Z1341⟩,⟨(R Z2213 u44 44),Z5772,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6903,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z687,Z4558,Z687,Z687⟩,⟨Z1578,(R Z5347 u96 96),Z1578,Z1578⟩,⟨Z2405,(R Z5970 u68 68),Z2405,Z2405⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,Z7458,(R u65 Z70 65)⟩,⟨Z935,Z4861,Z935,Z935⟩,⟨(R u117 Z1903 117),Z5506,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,Z6450,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z363 71),Z3826,Z7795,(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z4984 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2061 100),(R Z5611 u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u117 Z2864 117),(R Z6788 u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z522,Z4286,Z522,Z522⟩,⟨Z1375,(R Z5246 u96 96),Z1375,Z1375⟩,⟨Z2234,Z5797,Z2234,Z2234⟩,⟨(R u121 Z3055 121),(R Z6993 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4630,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),Z5384,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2439,Z6046,Z2439,Z2439⟩,⟨Z3372,Z7224,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,(R Z7589 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),Z4886,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1953,(R Z5536 u93 93),Z1953,Z1953⟩,⟨Z2668,(R Z6550 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z427 65),Z3866,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1209 84),Z5039,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2091 57),(R Z5632 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2912,(R Z6830 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4366,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1424,Z5304,Z1424,Z1424⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5821,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u126 Z3202 126),Z7069,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z783,(R Z4738 u96 96),Z783,Z783⟩,⟨Z1729,Z5409,Z1729,Z1729⟩,⟨(R u108 Z2487 108),Z6158,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3425,Z7259,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R Z7357 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4798,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5437 u96 96),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6310 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3735,(R Z7730 u116 116),(R Z298 u69 69)⟩,⟨(R u30 Z1087 30),(R Z4939 u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1987 7),(R Z5564 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6686,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z476,Z4010,Z476,Z476⟩,⟨Z1288,Z5205,Z1288,Z1288⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5736,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2952 121),Z6888,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z4442 u96 96),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5333 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2384 126),Z5852,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R Z3260 u125 125),Z7137,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,Z7422,(R u1 Z38 1)⟩,⟨(R u84 Z902 84),(R Z4830 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1845 100),Z5485,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2611,(R Z6394 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z334,Z3784,(R (R Z7761 u28 28) u116 116),Z334⟩,⟨(R u7 Z1132 7),(R Z4969 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5586 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2848 u53 53),(R Z6749 u68 68),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z493,(R Z4203 u96 96),Z493,Z493⟩,⟨Z1361,(R Z5232 u93 93),Z1361,Z1361⟩,⟨(R u108 Z2219 108),Z5777,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u57 Z3021 57),(R Z6907 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z696,Z4578,Z696,Z696⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),Z5364,(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨Z2411,(R (R Z5990 u28 28) u68 68),Z2411,Z2411⟩,⟨Z3326,(R Z7200 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,Z7469,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),Z4867,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1914 117),(R (R Z5511 u93 93) u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2655,Z6498,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z370 71),Z3833,Z7831,(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),(R Z4989 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2069 100),(R Z5616 u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2869,(R Z6795 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R Z541 u79 79),Z4310,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1379,Z5274,Z1379,Z1379⟩,⟨(R u108 Z2271 108),Z5802,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3059 121),(R Z7007 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z758,Z4662,Z758,Z758⟩,⟨(R u65 Z1689 65),Z5389,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u79 79),Z6066,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3380,Z7231,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z247,Z3690,(R Z7594 u28 28),Z247⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4892,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1959,(R Z5541 u93 93),Z1959,Z1959⟩,⟨(R (R Z2690 u20 20) u36 36),Z6570,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z436,Z3881,Z436,Z436⟩,⟨(R u84 Z1221 84),Z5044,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2112 121),(R Z5637 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2924,(R (R Z6840 u28 28) u68 68),Z2924,Z2924⟩⟩,⟨⟨(R u108 Z579 108),(R Z4382 u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u84 Z1435 84),Z5312,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z5826,Z2310,Z2310⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7077,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z802,Z4746,Z802,Z802⟩,⟨(R Z1735 u36 36),(R (R Z5418 u93 93) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u108 Z2491 108),Z6178,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3433,Z7267,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7402,(R u65 Z21 65)⟩,⟨Z864,Z4806,Z864,Z864⟩,⟨(R Z1788 u36 36),(R Z5442 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6326,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3754,(R Z7738 u28 28),(R u7 Z308 7)⟩,⟨Z1105,Z4946,Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5569 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z6717 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z480,Z4030,Z480,Z480⟩,⟨Z1317,(R Z5209 u96 96),Z1317,Z1317⟩,⟨(R u108 Z2177 108),Z5741,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z2957 121),Z6892,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,(R Z4451 u96 96),Z657,Z657⟩,⟨Z1557,(R Z5338 u93 93),Z1557,Z1557⟩,⟨(R u126 Z2391 126),Z5861,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3292 126),Z7142,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z7445 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z4835 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z5492,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨Z2617,Z6414,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z338 7),Z3799,(R (R Z7768 u28 28) u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z4974 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2044,(R Z5602 u96 96),Z2044,Z2044⟩,⟨(R u117 Z2853 117),(R Z6755 u68 68),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z500,Z4246,Z500,Z500⟩,⟨(R Z1365 u28 28),(R Z5237 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2223 108),Z5786,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z3031 57),Z6912,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4594,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u30 Z1608 30),Z5373,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2423,(R Z6006 u68 68),Z2423,Z2423⟩,⟨Z3339,Z7204,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,(R Z7522 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z4871,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,(R (R Z5515 u93 93) u96 96),Z1928,Z1928⟩,⟨Z2659,Z6514,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5018,Z1182,Z1182⟩,⟨(R u100 Z2073 100),(R Z5620 u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2885,(R Z6811 u68 68),Z2885,Z2885⟩⟩,⟨⟨Z546,Z4334,Z546,Z546⟩,⟨Z1388,Z5283,Z1388,Z1388⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5808,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7042,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z773,Z4702,Z773,Z773⟩,⟨(R u65 Z1698 65),Z5397,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6110,Z2463,Z2463⟩,⟨Z3386,(R Z7248 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z284,Z3707,Z7612,Z284⟩,⟨Z1028,Z4903,Z1028,Z1028⟩,⟨Z1966,(R Z5546 u93 93),Z1966,Z1966⟩,⟨(R u117 Z2755 117),(R Z6594 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z452,Z3885,Z452,Z452⟩,⟨Z1235,Z5054,Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z5642 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2928,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u108 Z591 108),(R Z4394 u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1458,Z5317,Z1458,Z1458⟩,⟨Z2323,Z5831,Z2323,Z2323⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7097 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z4770 u93 93),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u100 Z1740 100),(R Z5423 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u108 Z2499 108),(R Z6194 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3443,(R Z7276 u116 116),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R Z7285 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z4786 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),(R Z5429 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2516 57),Z6250,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z290,Z3715,(R Z7630 u116 116),Z290⟩,⟨(R u117 Z1062 117),Z4926,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,(R Z5553 u93 93),Z1974,Z1974⟩,⟨(R (R u117 Z2766 117) u125 125),Z6642,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,⟨(R u57 Z1251 57),(R Z5195 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2131,(R Z5651 u96 96),Z2131,Z2131⟩,⟨(R u57 Z2941 57),(R Z6855 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,(R Z4414 u93 93),Z620,Z620⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5325,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2342 u125 125),Z5840,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3247,Z7113,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R Z7413 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),(R Z4817 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1793 100),Z5471,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2584 u58 58),Z6354,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3760,(R Z7749 u28 28),(R u71 Z319 71)⟩,⟨Z1118,(R Z4952 u93 93),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R Z5575 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,(R Z6735 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z486,(R Z4065 u93 93),Z486,Z486⟩,⟨Z1338,(R Z5224 u93 93),Z1338,Z1338⟩,⟨Z2207,Z5754,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6898,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z680,Z4526,Z680,Z680⟩,⟨Z1572,(R Z5344 u96 96),Z1572,Z1572⟩,⟨Z2402,(R Z5954 u68 68),Z2402,Z2402⟩,⟨(R Z3315 u96 96),(R Z7178 u28 28),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3598,(R Z7452 u28 28),(R u65 Z67 65)⟩,⟨Z917,Z4856,Z917,Z917⟩,⟨Z1899,Z5498,Z1899,Z1899⟩,⟨Z2629,Z6438,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z343 7),Z3823,(R Z7785 u116 116),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z4981 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2056 u36 36),(R Z5608 u96 96),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2860,(R (R Z6783 u28 28) u68 68),Z2860,Z2860⟩⟩,⟨⟨Z515,(R Z4263 u96 96),Z515,Z515⟩,⟨Z1372,(R Z5242 u96 96),Z1372,Z1372⟩,⟨Z2230,Z5793,Z2230,Z2230⟩,⟨(R u121 Z3046 121),Z6964,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4618,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5381,Z1659,Z1659⟩,⟨Z2433,Z6030,Z2433,Z2433⟩,⟨Z3355,Z7219,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3651,(R Z7568 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z997 84),Z4882,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5533 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2664 u116 116),(R Z6538 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3862,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),Z5027,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,(R Z5626 u96 96),Z2083,Z2083⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6817 u68 68),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4358,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1393,Z5300,Z1393,Z1393⟩,⟨(R u108 Z2284 108),Z5817,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3119 u116 116),Z7048,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z779,Z4734,Z779,Z779⟩,⟨Z1706,Z5405,Z1706,Z1706⟩,⟨Z2482,Z6134,Z2482,Z2482⟩,⟨Z3415,(R (R Z7255 u28 28) u116 116),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3488,(R Z7322 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4793,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z5434 u96 96),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6298,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3722,(R Z7688 u28 28),(R Z294 u69 69)⟩,⟨Z1079,Z4935,Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5558 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6662,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z469,Z3990,Z469,Z469⟩,⟨(R u121 Z1271 121),Z5201,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5724,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z632,(R Z4434 u96 96),Z632,Z632⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5330 u93 93),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2377 126),Z5846,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3257,(R Z7132 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7418,Z35⟩,⟨Z897,(R Z4825 u93 93),Z897,Z897⟩,⟨(R u100 Z1799 100),Z5478,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2607 u116 116),Z6370,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3776,(R Z7754 u28 28),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z4965,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5580 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2843,(R Z6741 u68 68),Z2843,Z2843⟩⟩,⟨⟨Z490,Z4086,Z490,Z490⟩,⟨Z1352,(R Z5228 u93 93),Z1352,Z1352⟩,⟨(R Z2214 u44 44),Z5773,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3018,Z6904,Z3018,Z3018⟩⟩,⟨⟨Z689,Z4562,Z689,Z689⟩,⟨Z1579,(R Z5349 u96 96),Z1579,Z1579⟩,⟨Z2407,(R Z5974 u68 68),Z2407,Z2407⟩,⟨Z3321,Z7193,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7459 u116 116),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),Z4862,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1905 117),Z5507,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2637,(R Z6454 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z364 71),Z3827,(R Z7796 u116 116),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),(R Z4985 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2062 100),(R Z5612 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u117 Z2865 117),(R Z6790 u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z529,Z4293,Z529,Z529⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2235,Z5799,Z2235,Z2235⟩,⟨(R u121 Z3056 121),(R Z6995 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4642,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1669 1),Z5385,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2444,Z6054,Z2444,Z2444⟩,⟨Z3373,(R Z7225 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3670,(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z4888,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1954,(R Z5537 u93 93),Z1954,Z1954⟩,⟨Z2671,(R Z6558 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),Z3868,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5040,Z1212,Z1212⟩,⟨(R u57 Z2093 57),(R Z5633 u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2913,(R Z6834 u68 68),Z2913,Z2913⟩⟩,⟨⟨Z573,(R (R Z4369 u93 93) u96 96),Z573,Z573⟩,⟨(R u84 Z1428 84),Z5305,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2291 108),Z5822,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u126 Z3204 126),(R Z7072 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z795,Z4742,Z795,Z795⟩,⟨Z1731,Z5410,Z1731,Z1731⟩,⟨Z2488,(R Z6162 u116 116),Z2488,Z2488⟩,⟨Z3427,Z7260,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3498,Z7367,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z4799 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1779,(R Z5438 u96 96),Z1779,Z1779⟩,⟨(R u121 Z2547 121),Z6314,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3737,(R Z7734 u28 28),(R u7 Z304 7)⟩,⟨Z1088,Z4942,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5565 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6702 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z477,Z4014,Z477,Z477⟩,⟨(R u30 Z1305 30),Z5206,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u108 Z2166 108),Z5737,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z2953 121),Z6889,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,(R Z4443 u96 96),Z652,Z652⟩,⟨(R u30 Z1521 30),(R Z5334 u93 93),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u126 Z2386 126),Z5854,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3261 u125 125),Z7138,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7435,(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z4831 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5486,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2612 u116 116),Z6398,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3789,(R Z7762 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z4970 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R Z5599 u96 96),Z2024,Z2024⟩,⟨Z2850,(R Z6751 u68 68),Z2850,Z2850⟩⟩,⟨⟨Z496,Z4214,Z496,Z496⟩,⟨(R Z1362 u28 28),(R Z5233 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2220 108),Z5778,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z3022 57),Z6909,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4582,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),Z5367,(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨Z2412,(R Z5994 u68 68),Z2412,Z2412⟩,⟨Z3333,Z7201,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,Z7474,(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z4868,Z943,Z943⟩,⟨(R Z1919 u69 69),(R (R Z5512 u93 93) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2656,Z6502,Z2656,Z2656⟩⟩,⟨⟨(R Z386 u68 68),Z3835,(R Z7832 u116 116),(R Z386 u68 68)⟩,⟨(R u71 Z1172 71),(R Z4990 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2070,(R Z5617 u96 96),Z2070,Z2070⟩,⟨Z2876,(R (R Z6796 u28 28) u68 68),Z2876,Z2876⟩⟩,⟨⟨Z543,(R Z4314 u93 93),Z543,Z543⟩,⟨Z1384,Z5276,Z1384,Z1384⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5804,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u121 Z3060 121),Z7037,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z764,Z4666,Z764,Z764⟩,⟨(R u65 Z1692 65),Z5390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u79 79),Z6082,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3382,Z7233,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z268,Z3691,(R (R Z7595 u28 28) u116 116),Z268⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z4893,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1960,(R Z5542 u93 93),Z1960,Z1960⟩,⟨(R (R Z2691 u20 20) u36 36),Z6574,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z440,Z3882,Z440,Z440⟩,⟨Z1224,Z5045,Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z5638 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2925 u116 116),(R (R Z6841 u28 28) u68 68),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4386 u93 93),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1440 84),(R Z5313 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5827,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3211,Z7079,Z3211,Z3211⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4748,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1736 u36 36),(R Z5420 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u108 Z2493 108),Z6182,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3437,Z7269,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7404,(R u65 Z22 65)⟩,⟨Z882,Z4810,Z882,Z882⟩,⟨(R Z1789 u36 36),Z5454,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2560,Z6330,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3756,(R (R Z7739 u28 28) u116 116),(R u7 Z314 7)⟩,⟨Z1108,Z4947,Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5570 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),(R Z6718 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z482,Z4038,Z482,Z482⟩,⟨Z1322,Z5212,Z1322,Z1322⟩,⟨Z2187,Z5744,Z2187,Z2187⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,(R Z4458 u96 96),Z663,Z663⟩,⟨Z1560,(R Z5339 u93 93),Z1560,Z1560⟩,⟨(R u126 Z2393 126),Z5862,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3293 126),(R Z7143 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R Z7446 u28 28),(R u1 Z43 1)⟩,⟨Z907,(R Z4836 u96 96),Z907,Z907⟩,⟨Z1871,Z5493,Z1871,Z1871⟩,⟨Z2619,Z6418,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z3800,Z7771,(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z4976 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2045,(R Z5603 u96 96),Z2045,Z2045⟩,⟨(R u117 Z2854 117),(R Z6757 u68 68),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z503,Z4254,Z503,Z503⟩,⟨(R Z1366 u28 28),(R Z5238 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2224 108),Z5788,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3032 57),(R Z6915 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4598,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u30 Z1609 30),Z5375,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2425,(R Z6010 u68 68),Z2425,Z2425⟩,⟨Z3341,(R Z7205 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,Z7532,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z4874,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R (R Z5516 u93 93) u96 96),Z1931,Z1931⟩,⟨(R Z2660 u116 116),Z6522,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5019,Z1191,Z1191⟩,⟨(R u100 Z2074 100),(R Z5622 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2888,(R Z6812 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z547,Z4338,Z547,Z547⟩,⟨Z1389,Z5292,Z1389,Z1389⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5810,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7043 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z774,Z4706,Z774,Z774⟩,⟨(R u65 Z1700 65),Z5398,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6114,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3388,(R Z7249 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z285,Z3708,Z7613,Z285⟩,⟨(R Z1046 u53 53),Z4921,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1969,(R Z5548 u93 93),Z1969,Z1969⟩,⟨(R u117 Z2757 117),Z6602,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z453,Z3895,Z453,Z453⟩,⟨(R u57 Z1239 57),Z5055,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z5644 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2929 u116 116),(R (R Z6847 u28 28) u68 68),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z593 u68 68),(R Z4398 u93 93),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1461,Z5318,Z1461,Z1461⟩,⟨Z2325,Z5835,Z2325,Z2325⟩,⟨(R (R Z3234 u61 61) u64 64),Z7100,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4771 u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u100 Z1741 100),(R Z5424 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2504,Z6198,Z2504,Z2504⟩,⟨Z3445,Z7277,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3471,(R Z7290 u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z825 1),Z4788,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1752 100),(R Z5430 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2521 57),(R Z6254 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z291,Z3716,Z7631,Z291⟩,⟨(R (R Z1070 u69 69) u93 93),Z4927,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z1975,(R Z5554 u93 93),Z1975,Z1975⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6646 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z461,Z3947,Z461,Z461⟩,⟨Z1256,Z5197,Z1256,Z1256⟩,⟨Z2136,(R Z5652 u96 96),Z2136,Z2136⟩,⟨(R u57 Z2945 57),(R (R Z6867 u68 68) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,(R Z4418 u93 93),Z621,Z621⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5326,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2344 u125 125),Z5841,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3254,Z7119,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z7415,(R u65 Z32 65)⟩,⟨(R u84 Z892 84),(R Z4818 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1794 100),Z5472,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6358,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3762,(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨Z1121,(R Z4953 u96 96),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z5576 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2832,(R Z6737 u68 68),Z2832,Z2832⟩⟩,⟨⟨Z487,(R Z4066 u93 93),Z487,Z487⟩,⟨(R Z1339 u94 94),(R Z5225 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2210 u44 44),Z5759,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z682,Z4534,Z682,Z682⟩,⟨Z1574,(R Z5345 u96 96),Z1574,Z1574⟩,⟨Z2403,(R Z5958 u68 68),Z2403,Z2403⟩,⟨Z3317,Z7181,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,Z7454,(R u65 Z68 65)⟩,⟨Z930,Z4857,Z930,Z930⟩,⟨(R u117 Z1900 117),Z5500,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2632,(R Z6442 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z344 7),Z3824,(R Z7789 u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z4982 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R Z5609 u96 96),Z2058,Z2058⟩,⟨(R u117 Z2862 117),(R Z6784 u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z518,Z4274,Z518,Z518⟩,⟨Z1373,(R Z5244 u96 96),Z1373,Z1373⟩,⟨Z2232,Z5794,Z2232,Z2232⟩,⟨(R u121 Z3047 121),Z6968,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4619,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5382,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z6034,Z2435,Z2435⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3661,(R Z7578 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z998 84),Z4883,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1951,(R Z5534 u93 93),Z1951,Z1951⟩,⟨Z2665,(R Z6542 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z422 65),Z3863,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),Z5036,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2086 57),(R Z5629 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6818 u68 68),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4359,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),Z5301,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5818,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u126 Z3200 126),Z7050,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z780,Z4735,Z780,Z780⟩,⟨Z1712,Z5406,Z1712,Z1712⟩,⟨(R u108 Z2485 108),Z6142,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3422,(R Z7256 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,Z7325,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z4794,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z5435 u96 96),Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z6302,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3724,(R Z7703 u116 116),(R Z295 u69 69)⟩,⟨Z1082,Z4937,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z5559 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z6666 u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z472,(R Z3994 u93 93),Z472,Z472⟩,⟨(R u121 Z1276 121),Z5202,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5730,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z2949 121),Z6886,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z4438 u96 96),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5331 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2380 126),Z5850,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R Z3258 u125 125),(R Z7134 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3548,Z7420,(R u1 Z36 1)⟩,⟨Z899,(R Z4827 u96 96),Z899,Z899⟩,⟨Z1808,Z5479,Z1808,Z1808⟩,⟨(R Z2608 u116 116),Z6374,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3780,(R Z7756 u28 28),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),(R (R Z4966 u93 93) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5584 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2846 u53 53),(R Z6745 u68 68),(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z491,Z4094,Z491,Z491⟩,⟨Z1353,(R Z5229 u93 93),Z1353,Z1353⟩,⟨Z2215,Z5774,Z2215,Z2215⟩,⟨(R u57 Z3019 57),Z6905,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z691,Z4566,Z691,Z691⟩,⟨Z1597,(R Z5350 u96 96),Z1597,Z1597⟩,⟨Z2408,(R Z5978 u68 68),Z2408,Z2408⟩,⟨Z3322,Z7195,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3619,Z7460,(R Z87 u68 68)⟩,⟨(R Z940 u20 20),Z4863,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1909 117),Z5508,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2651,(R Z6486 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z368 71),Z3829,Z7824,(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z4986 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2067 100),(R Z5614 u96 96),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u117 Z2866 117),(R (R Z6791 u68 68) u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z535,Z4294,Z535,Z535⟩,⟨Z1377,Z5268,Z1377,Z1377⟩,⟨Z2241,Z5800,Z2241,Z2241⟩,⟨(R u121 Z3057 121),(R Z6996 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4650,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5387,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u79 79),Z6058,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3672,(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4889,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1956,(R Z5539 u93 93),Z1956,Z1956⟩,⟨Z2677,(R (R Z6562 u28 28) u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),Z5041,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2095 57),(R Z5635 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,(R (R Z6837 u68 68) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4370 u93 93) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1429 84),Z5310,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨(R u126 Z3205 126),Z7073,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z797,Z4744,Z797,Z797⟩,⟨Z1732,Z5415,Z1732,Z1732⟩,⟨Z2489,Z6166,Z2489,Z2489⟩,⟨Z3428,(R Z7263 u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7398,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z4800 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,(R Z5440 u96 96),Z1782,Z1782⟩,⟨(R u121 Z2548 121),Z6318,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3750,(R Z7735 u28 28),(R u7 Z305 7)⟩,⟨(R u30 Z1090 30),Z4943,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1992 7),(R Z5566 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),(R Z6710 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z478,Z4022,Z478,Z478⟩,⟨(R (R Z1312 u28 28) u58 58),Z5207,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2171,Z5738,Z2171,Z2171⟩,⟨(R u121 Z2955 121),Z6890,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,(R Z4446 u96 96),Z653,Z653⟩,⟨Z1553,(R Z5335 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z5856,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3263 u125 125),Z7139,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,Z7443,(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z4832 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5488,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2613,Z6406,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3793,(R (R Z7766 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z4972 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z5600 u96 96),Z2030,Z2030⟩,⟨(R Z2851 u53 53),(R Z6753 u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z497,Z4218,Z497,Z497⟩,⟨(R Z1363 u28 28),(R Z5234 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2221 108),Z5780,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u57 Z3029 57),Z6910,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4586,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5371,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2413,(R Z5998 u68 68),Z2413,Z2413⟩,⟨Z3335,Z7202,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3635,(R Z7491 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z4869,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,(R (R Z5513 u93 93) u96 96),Z1924,Z1924⟩,⟨Z2657,Z6506,Z2657,Z2657⟩⟩,⟨⟨Z387,Z3837,(R Z7846 u116 116),Z387⟩,⟨(R u71 Z1174 71),Z5010,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2071,(R Z5618 u96 96),Z2071,Z2071⟩,⟨Z2878,(R (R Z6808 u28 28) u68 68),Z2878,Z2878⟩⟩,⟨⟨(R Z544 u79 79),(R Z4318 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1385,Z5277,Z1385,Z1385⟩,⟨(R u108 Z2274 108),Z5805,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3069,Z7038,Z3069,Z3069⟩⟩,⟨⟨Z770,Z4670,Z770,Z770⟩,⟨(R u65 Z1694 65),Z5391,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u79 79),(R Z6094 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z269,Z3694,(R Z7596 u28 28),Z269⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z4895,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1963,(R Z5544 u93 93),Z1963,Z1963⟩,⟨(R u117 Z2748 117),Z6582,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z444,Z3883,Z444,Z444⟩,⟨(R u84 Z1227 84),Z5046,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2117 121),(R Z5640 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2926 u116 116),(R (R Z6843 u28 28) u68 68),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4387 u93 93),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1443 u96 96),(R Z5314 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5829,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3231,(R Z7080 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z806 u79 79),Z4749,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1738 u36 36),(R Z5421 u93 93),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u108 Z2497 108),Z6186,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3439,Z7273,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7406,(R u65 Z23 65)⟩,⟨(R Z885 u20 20),Z4812,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1790 u36 36),Z5462,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2576,Z6338,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z3757,(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨Z1109,Z4949,Z1109,Z1109⟩,⟨(R u7 Z1997 7),(R Z5571 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R Z6719 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z483,Z4042,Z483,Z483⟩,⟨Z1328,Z5220,Z1328,Z1328⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4462 u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1564,(R Z5341 u96 96),Z1564,Z1564⟩,⟨(R u126 Z2394 126),Z5867,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3301 126),Z7144,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7448 u28 28),(R u1 Z44 1)⟩,⟨Z908,(R Z4837 u96 96),Z908,Z908⟩,⟨Z1893,Z5494,Z1893,Z1893⟩,⟨Z2620,Z6422,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z3818,(R Z7774 u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z4977 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u36 36),(R Z5605 u96 96),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u117 Z2855 117),(R Z6761 u68 68),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z509,(R Z4258 u93 93),Z509,Z509⟩,⟨Z1368,(R Z5239 u96 96),Z1368,Z1368⟩,⟨(R u108 Z2225 108),Z5789,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u57 Z3033 57),Z6933,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4602,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5377,Z1614,Z1614⟩,⟨Z2426,(R Z6018 u68 68),Z2426,Z2426⟩,⟨Z3351,Z7208,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,Z7534,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z4875,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,(R (R Z5518 u93 93) u96 96),Z1937,Z1937⟩,⟨(R Z2661 u116 116),(R Z6526 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z402 1),Z3859,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1197,Z5020,Z1197,Z1197⟩,⟨(R u100 Z2075 100),(R Z5623 u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2897,(R Z6813 u68 68),Z2897,Z2897⟩⟩,⟨⟨Z548,Z4342,Z548,Z548⟩,⟨Z1390,Z5296,Z1390,Z1390⟩,⟨(R u108 Z2280 108),Z5814,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7045,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z775,Z4721,Z775,Z775⟩,⟨(R u65 Z1701 65),Z5400,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6118,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3390,(R Z7250 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z287,Z3710,Z7615,Z287⟩,⟨(R Z1049 u53 53),Z4922,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1971,(R Z5549 u93 93),Z1971,Z1971⟩,⟨(R u117 Z2758 117),Z6618,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z455,Z3915,Z455,Z455⟩,⟨(R u57 Z1242 57),Z5056,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z5645 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2930 u116 116),(R Z6851 u68 68),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z599,(R Z4402 u93 93),Z599,Z599⟩,⟨(R Z1473 u61 61),Z5321,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2332,Z5836,Z2332,Z2332⟩,⟨(R (R Z3235 u61 61) u64 64),Z7104,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4782,Z811,Z811⟩,⟨Z1743,(R Z5425 u93 93),Z1743,Z1743⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3446,Z7278,Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39294 ok39294)
