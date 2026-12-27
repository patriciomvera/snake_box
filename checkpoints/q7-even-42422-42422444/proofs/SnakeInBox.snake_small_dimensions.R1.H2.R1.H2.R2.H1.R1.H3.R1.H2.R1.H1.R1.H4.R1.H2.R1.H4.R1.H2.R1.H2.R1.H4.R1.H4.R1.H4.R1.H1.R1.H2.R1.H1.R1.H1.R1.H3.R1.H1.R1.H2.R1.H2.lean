import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s36889 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 8191237156723686408214) (lf 90117)) (node (lf 53328528793629) (lf 954846689658306584) (lf 53328528793629) (lf 53328528793629)) (node (lf 1630279) (lf 8043699249423435006004) (lf 1630279) (lf 1630279)) (node (lf 1108013067185733798) (lf 7305586267904576503816) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1269899) (lf 12482723851) (lf 1071964470836232224) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 8486322014807327686684) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 8855419040162426601526) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 666609712812425228) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 8781587024572645507120) (lf 1812111379)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 9150593972437638709312) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 7674611223571009454092) (lf 3260685) (lf 3260685))) (node (node (lf 1677893641) (lf 6641530511643681980440) (lf 1677893641) (lf 1677893641)) (node (lf 4094124061) (lf 6862999537914772619308) (lf 4094124061) (lf 4094124061)) (node (lf 1745101) (lf 9150593986731289870426) (lf 1745101) (lf 1745101)) (node (lf 3162431) (lf 936830091722489876) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335431) (lf 3539325) (lf 747682203089240090) (lf 1335431)) (node (lf 11476967587) (lf 8855446045267516456984) (lf 11476967587) (lf 11476967587)) (node (lf 5973270537) (lf 1080962874132316212) (lf 5973270537) (lf 5973270537)) (node (lf 1654954) (lf 999873890375434248) (lf 1654954) (lf 1654954))) (node (node (lf 7527046286980976582794) (lf 16107044875) (lf 7969885242734605287460) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 8855301932278463594524) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 8486367067296275890234) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 6272568601973985820684) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465157) (lf 1008911876090232843) (lf 8191327250706466537534) (lf 29139004465157)) (node (lf 7986405415) (lf 136351925076026) (lf 7986405415) (lf 7986405415)) (node (lf 66526963769431) (lf 8265123241897275113548) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 7305793435686459179020) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 10201251864) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 837764094462738476) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123160269373646) (lf 1117024657439916144) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424585) (lf 7674737328758622568468) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630618117) (lf 864774700399067160) (lf 7453340374375221149722) (lf 4630618117)) (node (lf 810742502000967812) (lf 126454307012636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 7084387493895012302902) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 7674638242969750470664) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433745) (lf 819754091852234763) (lf 8191237165519779430438) (lf 1433745)) (node (lf 1450033) (lf 1008892086894460956) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 9150566947541339553850) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712122600) (lf 7010456379322219577356) (lf 16712122600) (lf 16712122600))) (node (node (lf 117110136283269) (lf 1008922873824018516) (lf 8560262135479863541828) (lf 117110136283269)) (node (lf 3691421721) (lf 131955086458956) (lf 3691421721) (lf 3691421721)) (node (lf 123709622493337) (lf 1035944469373567060) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309861) (lf 8560226075896518934540) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 7822230218754297856024) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592317) (lf 8855473077860397006892) (lf 4362592317) (lf 4362592317)) (node (lf 15101321425) (lf 855775196920397862) (lf 15101321425) (lf 15101321425)) (node (lf 3359063) (lf 882787994900365334) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 864776894657298443) (lf 891809487940616224) (lf 1237127)) (node (lf 10994466657705893576714) (lf 7084360458003596869660) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 8855355989767643299894) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510795824) (lf 7969885227341442498568) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5435957261) (lf 1116991671687872523) (lf 7674737340853250474026) (lf 5435957261)) (node (lf 1080969475564880016) (lf 136350985551916) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14698569875) (lf 9150503900445091135552) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544365527102) (lf 936825693675978764) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6715326495144419672198) (lf 1080983764853276683) (lf 8560226109981379395658) (lf 6715326495144419672198)) (node (lf 94905178124558541550665754) (lf 123159932829786) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 1117009264277127252) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309873) (lf 693635708623208468) (lf 3309873) (lf 3309873))) (node (node (lf 2214846487) (lf 819738703521300504) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 8043618184630142189620) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 7674476113383164837896) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490145) (lf 7305703369191469744150) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 8191246163922941165590) (lf 155659)) (node (lf 53330676293661) (lf 9150539907251877609496) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 9150503893848021368884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161895) (lf 8559964864919107715080) (lf 7584161895) (lf 7584161895))) (node (node (lf 42334217805837) (lf 13691314252) (lf 1044943972181000224) (lf 42334217805837)) (node (lf 95119232770189) (lf 7084387479601361141788) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 9150593966940080570422) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 6493920523659648335884) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 918836583665713163) (lf 7305793463174249873470) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 123157516910646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1116998269160849472) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7231916387398939181068) (lf 3244303) (lf 3244303))) (node (node (lf 5972893705) (lf 702645110525100056) (lf 5972893705) (lf 5972893705)) (node (lf 4094074925) (lf 8486313016404165951532) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 1035947769519194202) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7305676346494193844244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3441023) (lf 882790193923620890) (lf 1597579)) (node (lf 12013887651) (lf 1035911485635477528) (lf 12013887651) (lf 12013887651)) (node (lf 5436383241) (lf 8486484157588052852788) (lf 5436383241) (lf 5436383241)) (node (lf 7315497005) (lf 7674584199774221926408) (lf 7315497005) (lf 7315497005))) (node (node (lf 385041) (lf 16643981323) (lf 8781623046772594769956) (lf 385041)) (node (lf 7449468967) (lf 8486421093999130017820) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 8486421110491804434490) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 7305586270103599759372) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516071190675) (lf 105561572507659) (lf 8781695118660283990078) (lf 99516071190675)) (node (lf 105015642841239) (lf 12885606464) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 981896877409255500) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391773) (lf 8781532961585907662860) (lf 3391773) (lf 3391773))) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 837764097147093036) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269275294) (lf 936825696159399948) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342667) (lf 8560199058696801173524) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 83571944112152) (lf 7969885237237047148570) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 6641602571436743295004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175256455500754599946) (lf 7527136373262611120182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080995317645164718) (lf 7674701293364533772296) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695883) (lf 864790088797028363) (lf 8560181054193896308774) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 1116978477951549468) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322190992) (lf 9150593969139103825978) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040507) (lf 7674539165976971395084) (lf 1040507) (lf 1040507))) (node (node (lf 7822230218758660702340) (lf 119855827861590) (lf 8781560015069509140550) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 119860995244116) (lf 8120623129) (lf 8120623129)) (node (lf 123159866671256) (lf 8265123246295321624660) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260711) (lf 8781623033578455236620) (lf 3260711) (lf 3260711))) (node (node (lf 33537050976269) (lf 8486313005409049673752) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575921) (lf 7084369478396991160372) (lf 4362575921) (lf 4362575921)) (node (lf 15637979301) (lf 936857581996605510) (lf 15637979301) (lf 15637979301)) (node (lf 3359067) (lf 999881586956828694) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9739988966106397196292) (lf 85767678558219) (lf 1071953475719790624) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 8043591149838238384156) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386380) (lf 8043735279319965663286) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192074417) (lf 7674755336560062316552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 864791193073483830) (lf 7305766433879904206896) (lf 3288604689)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 8855392024062220468288) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3350935) (lf 1071933684510359564) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 1035951068658057312) (lf 8781623070961850581072) (lf 819742003734659206)) (node (lf 105015911276715) (lf 14630764634) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698504347) (lf 1035951066443415638) (lf 14698504347) (lf 14698504347)) (node (lf 3522869) (lf 7010456383720266088468) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 864774697110732824) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 9150422829054728552500) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 666607513789169672) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457383) (lf 8781442895090918227990) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 7969930271034297679894) (lf 548883)) (node (lf 87046201075363972919787536) (lf 1035911484024733720) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436399685) (lf 8265096207105371308084) (lf 5436399685) (lf 5436399685)) (node (lf 16712016103) (lf 7674539163777948139528) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017453136398098442) (lf 1106006) (lf 999913472794427424) (lf 81000834017453136398098442)) (node (lf 96768634470540) (lf 8264979100320919928860) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731143) (lf 9150666024534118629430) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1080966172666970123) (lf 7969885257028256448574) (lf 14161207443)) (node (lf 99517749035156) (lf 12214845494) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215052822) (lf 9150539935839179931724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3227925) (lf 8191147079233580695564) (lf 3227925) (lf 3227925))) (node (node (lf 119307280490633) (lf 9150287705672744402968) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356244535) (lf 7527091331768779194412) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 8855473106447699329120) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 702645106632753159) (lf 972862187813208090) (lf 7158066364012550996100)) (node (lf 1315075282931302404) (lf 100066027552796) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7047159889) (lf 8855446060660679245876) (lf 7047159889) (lf 7047159889)) (node (lf 69826572574799) (lf 7305658325498614562824) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 385035) (lf 819749693805658123) (lf 7674701309857208188966) (lf 385035)) (node (lf 12819243183) (lf 981870486714236956) (lf 12819243183) (lf 12819243183)) (node (lf 7583965261) (lf 8486457139288823463994) (lf 7583965261) (lf 7583965261)) (node (lf 7986667575) (lf 8191029985643268849676) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 1008918473160097803) (lf 8560181070686570725444) (lf 86321931657349)) (node (lf 135802505322647) (lf 131954281152576) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901717) (lf 1008918475173527628) (lf 8120901717) (lf 8120901717)) (node (lf 3522845) (lf 8191246158425383026700) (lf 3522845) (lf 3522845))) (node (node (lf 6862900449933387776138) (lf 7822194189957278826520) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911309471) (lf 9150449846254446313516) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018337) (lf 855766400827375638) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490125) (lf 8191327227616722354196) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 1116976279532273688) (lf 8191327230915257237530) (lf 11074183301)) (node (lf 127005875298467) (lf 7822194192156302082076) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 8265006136212335362102) (lf 13893198019) (lf 13893198019)) (node (lf 62129856913489) (lf 7305793433487435923464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433759) (lf 954862082686615563) (lf 8781587019075087368230) (lf 1433759)) (node (lf 106114751766673) (lf 105564659515436) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898653840) (lf 9150666026733141884986) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1007677) (lf 738667307118886924) (lf 1007677) (lf 1007677))) (node (node (lf 47832447000599) (lf 126452897726550) (lf 8781587036667273412678) (lf 47832447000599)) (node (lf 8120705049) (lf 136353669906516) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454554264) (lf 981901275455766612) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195179) (lf 6493929535256949604372) (lf 3195179) (lf 3195179))) (node (node (lf 10478020865789331144716) (lf 7527091320773662916632) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953567408) (lf 8264961099116549947444) (lf 12953567408) (lf 12953567408)) (node (lf 1605796) (lf 999913474338046032) (lf 1605796) (lf 1605796)) (node (lf 3490139) (lf 7231871356900223533078) (lf 3490139) (lf 3490139)))) (node (node (node (lf 83572078723204) (lf 1116978477548142603) (lf 972881979022753824) (lf 83572078723204)) (node (lf 12550758563) (lf 9150395794262824747036) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 954863185017077814) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507124957360) (lf 8560226073697495678984) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11879456909) (lf 100064618528822) (lf 7305793455477668479024) (lf 11879456909)) (node (lf 12148170915) (lf 119858847760436) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 1008911876090413120) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 7674593209172499939340) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 123154363039840) (lf 8560289168072744091736) (lf 1677910037)) (node (lf 104466155454634) (lf 15033417824) (lf 104466155454634) (lf 104466155454634)) (node (lf 999919527894007962) (lf 1080990361923141718) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277113) (lf 7969687075554907602964) (lf 3277113) (lf 3277113))) (node (node (lf 6375858207) (lf 7822338305145354944536) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 864790090273521716) (lf 5704884293) (lf 5704884293)) (node (lf 128108608413863) (lf 7674512142180183867400) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309935) (lf 7969849206241004863510) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 8191327228716233981974) (lf 1204357)) (node (lf 2885984291) (lf 8486484142194890063896) (lf 2885984291) (lf 2885984291)) (node (lf 5973352519) (lf 954862085505450036) (lf 5973352519) (lf 5973352519)) (node (lf 16040681643) (lf 882780298318970888) (lf 16040681643) (lf 16040681643))) (node (node (lf 112711552966797) (lf 15436144742) (lf 1044953867785797664) (lf 112711552966797)) (node (lf 3288719403) (lf 7822284264148849655836) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 7822284280641524072506) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 8559955859918876213260) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 954868679756480523) (lf 7969930293024530235454) (lf 1220629)) (node (lf 3691405335) (lf 12482953274) (lf 3691405335) (lf 3691405335)) (node (lf 5973401685) (lf 1035940071327055948) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 7453340366678639755276) (lf 3277079) (lf 3277079))) (node (node (lf 972861642219094152) (lf 100065759117336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705583) (lf 8486322023603420708908) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938719) (lf 1080987064327864416) (lf 52232909938719) (lf 52232909938719)) (node (lf 3260743) (lf 7305793440084505690132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 10200743947) (lf 8191120065332397817882) (lf 2483101701)) (node (lf 99517413499013) (lf 116558702215196) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593296452) (lf 1035926878798266420) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 13503584177088541343790) (lf 8560036922513145774088) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 81605370723245044590002182) (lf 1008900880973791243) (lf 8781505954281794551846) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 9150566931048665137180) (lf 16040452267) (lf 16040452267)) (node (lf 7583965201) (lf 1035930175722405946) (lf 7583965201) (lf 7583965201)) (node (lf 136356019617974) (lf 6051225687487578062860) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117108257235077) (lf 112158642372619) (lf 8191291225207982391364) (lf 117108257235077)) (node (lf 1107989974220161174) (lf 13690912844) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288921) (lf 1080976069211586636) (lf 6510288921) (lf 6510288921)) (node (lf 3277089) (lf 8191264172823892541452) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 9150359763266782461976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299262110) (lf 9150503889449974857772) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315872) (lf 118755108257824) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424597) (lf 693636808134836246) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 810733703893778460) (lf 1071947978161569824) (lf 188423)) (node (lf 1035927981531652230) (lf 9150359765465805717532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 864791192469504054) (lf 1679437) (lf 1679437)) (node (lf 62129722695729) (lf 8560172030501967134728) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187857) (lf 981883680853491723) (lf 8560289140584953397286) (lf 1187857)) (node (lf 864788446912544912) (lf 119858310889516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 918839882871832640) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 855760899175350284) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279781031942) (lf 9060728918) (lf 8560289158177139441734) (lf 84023517546408279781031942)) (node (lf 1405189058732654616) (lf 15435874390) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 12765696389844703002698) (lf 1008922873220038740) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178801) (lf 7674521155976508391444) (lf 3178801) (lf 3178801))) (node (node (lf 10537312397) (lf 8264961083723387158552) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 7084387492795500675124) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 630578716770140168) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375457) (lf 8560036930209727168534) (lf 3375457) (lf 3375457)))) (node (node (node (lf 221195) (lf 12080021515) (lf 891820483057057824) (lf 221195)) (node (lf 33538393350187) (lf 7822239228152575868956) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724033677) (lf 1080963973643943990) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 8781623031379431981064) (lf 958547) (lf 958547))) (node (node (lf 14027202705) (lf 1008906378532012043) (lf 7969885249331675054128) (lf 14027202705)) (node (lf 12282388627) (lf 136351522422836) (lf 12282388627) (lf 12282388627)) (node (lf 14564368533) (lf 8855419045659984740416) (lf 14564368533) (lf 14564368533)) (node (lf 3293449) (lf 7010528436916257636364) (lf 3293449) (lf 3293449))) (node (node (lf 1677910025) (lf 131949851967499) (lf 1677910025) (lf 1677910025)) (node (lf 855786745484361882) (lf 136355548954736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1794205) (lf 131949851967574) (lf 1794205) (lf 1794205)) (node (lf 3440955) (lf 792714901499150356) (lf 3440955) (lf 3440955))) (node (node (lf 12819095703) (lf 8486421091800106762264) (lf 12819095703) (lf 12819095703)) (node (lf 14295867589) (lf 9150449850652492824628) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 6124994647185017716744) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457393) (lf 7305793441184017317910) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 8781532967083465801750) (lf 155653)) (node (lf 35736342732825) (lf 8043735262827291246616) (lf 35736342732825) (lf 35736342732825)) (node (lf 6912925767) (lf 8265060178308352278580) (lf 6912925767) (lf 6912925767)) (node (lf 1108016365720617126) (lf 7674521149379438624776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1400971) (lf 12886007872) (lf 936857579513495584) (lf 1400971)) (node (lf 90673421238057828838834188) (lf 8855256896282189807644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465223) (lf 9150566945342316298294) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 100064618856502) (lf 8191327243009885143088) (lf 1812127763)) (node (lf 4094074917) (lf 116560447045686) (lf 4094074917) (lf 4094074917)) (node (lf 52232775720983) (lf 1035933475868033088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 8191120057635816423436) (lf 3293453) (lf 3293453))) (node (node (lf 5972893717) (lf 6715317487938654404632) (lf 5972893717) (lf 5972893717)) (node (lf 4362575925) (lf 7084360466799689891884) (lf 4362575925) (lf 4362575925)) (node (lf 1745053) (lf 1008926171754922074) (lf 1745053) (lf 1745053)) (node (lf 3244351) (lf 972858889278324756) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597575) (lf 3359103) (lf 765696601867157530) (lf 1597575)) (node (lf 12013838499) (lf 9150593950447406153752) (lf 12013838499) (lf 12013838499)) (node (lf 7047012361) (lf 1116991671688151092) (lf 7047012361) (lf 7047012361)) (node (lf 15973564586) (lf 1044909887320227848) (lf 15973564586) (lf 15973564586))) (node (node (lf 7527046286980775231620) (lf 16107266160) (lf 7969930278730879074340) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 9150449837458353291292) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 9150449853951027707962) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 6493929530858903093260) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 1035933476472012864) (lf 8560262132181328658494) (lf 46732801187861)) (node (lf 7986405399) (lf 12483280954) (lf 7986405399) (lf 7986405399)) (node (lf 53332287348761) (lf 8486484170782192386124) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 7674728317161321299980) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 119856968712216) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251522628260181950494) (lf 8264979109117012951084) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708908190) (lf 666609718516678668) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457353) (lf 7969885233938512265236) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 918817891967762443) (lf 7674701303260138422298) (lf 9463472261)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8486340043499488362550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 7969786148149640167432) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695889) (lf 837768495797583924) (lf 7674737338654227218470) (lf 1695889)) (node (lf 62126769446957) (lf 8855473069064303984668) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178579089) (lf 981886981804605498) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712122584) (lf 7231817308207136849932) (lf 16712122584) (lf 16712122584))) (node (node (lf 6641530511650192507012) (lf 1117009264881107028) (lf 8781623064364780814404) (lf 6641530511650192507012)) (node (lf 8120623157) (lf 136353133035596) (lf 8120623157) (lf 8120623157)) (node (lf 136903762026649) (lf 1080980466318360660) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162407) (lf 8781587004781436207116) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 810731501582188568) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 9150666019036560490540) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179345) (lf 936845487368699952) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408215) (lf 891795194289324054) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 918820090991050763) (lf 936845484885409824) (lf 1368199)) (node (lf 10994520702000933650442) (lf 7527082315773431414812) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551710733) (lf 9150503894947532996662) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577312605488242360368) (lf 8191246156226359771144) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214731785) (lf 98965107228724) (lf 7969885246033140170794) (lf 2214731785)) (node (lf 1080969475564863632) (lf 11543756844) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 981901281160872082) (lf 918839885556187200) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3187075) (lf 972854491231813644) (lf 3187075) (lf 3187075))) (node (node (lf 711652314142883974) (lf 1117012563415990362) (lf 8560262138778398425162) (lf 711652314142883974)) (node (lf 94905178124558541550600218) (lf 126458467762266) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070923) (lf 1035947767908483158) (lf 14967070923) (lf 14967070923)) (node (lf 3375413) (lf 6051225691885624573972) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 8486340027006813945880) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 8264979113515059462196) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 7969624018563054534664) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 8560181045397803286550) (lf 286731)) (node (lf 53330676293657) (lf 954846692342661144) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457193447558) (lf 918833288486420532) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121032807) (lf 693629111553441800) (lf 8121032807) (lf 8121032807))) (node (node (lf 80999653353768227677749252) (lf 13690830859) (lf 1071965570347876384) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 7822257242551085383708) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1008906380545622070) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 7010429357724455305228) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 954865381221548043) (lf 7674728344649111994430) (lf 14161191059)) (node (lf 99517816152213) (lf 126456051843126) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 8265096220299510841420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 7305703363693911605260) (lf 3260687) (lf 3260687))) (node (node (lf 84122774184073) (lf 8043483061248158040088) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 9150395803058917769260) (lf 4094074909) (lf 4094074909)) (node (lf 53332690034775) (lf 9150666044325327929434) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375425) (lf 7010555462912068419604) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3473791) (lf 891797393312579610) (lf 1335443)) (node (lf 801734203301724323) (lf 1116976278928293912) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7047159877) (lf 8855419039062914973748) (lf 7047159877) (lf 7047159877)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 16644137080) (lf 7231916401692590342182) (lf 647185)) (node (lf 7449600047) (lf 918820094346887196) (lf 7449600047) (lf 7449600047)) (node (lf 6510223439) (lf 9150503897146556252218) (lf 6510223439) (lf 6510223439)) (node (lf 8523800631) (lf 7453160222693544607756) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 954875276826345483) (lf 7674737355146901635140) (lf 117108257235091)) (node (lf 100617327796375) (lf 119859653066816) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 8486511192379956658252) (lf 6510288981) (lf 6510288981)) (node (lf 3440925) (lf 7453376395475658784780) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 136349643374616) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 7822284272944942678060) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610177917086) (lf 1071933684980760588) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375437) (lf 7969930269934786052116) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000375941) (lf 981868287690473483) (lf 8781541976481743814682) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 6715389547731715719196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893214411) (lf 7822284278442500816950) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 7969849198544423469064) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 918833289090400308) (lf 7969930279830390702118) (lf 1302663)) (node (lf 11216124835161333678096) (lf 98967589650476) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080978823360118928) (lf 1008908579568877626) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007707) (lf 7969687071156861091852) (lf 1007707) (lf 1007707))) (node (node (lf 7822230220957683957892) (lf 119852807929867) (lf 7969930297422576746566) (lf 7822230220957683957892)) (node (lf 4362510361) (lf 123159530176596) (lf 4362510361) (lf 4362510361)) (node (lf 1117015867454554264) (lf 8486484175180238897236) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309863) (lf 8781650055176219508748) (lf 3309863) (lf 3309863))) (node (node (lf 85835946946058649289785356) (lf 8855247886883911794712) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362477601) (lf 7527091336166825705524) (lf 4362477601) (lf 4362477601)) (node (lf 1900740) (lf 936859781019861066) (lf 1900740) (lf 1900740)) (node (lf 3391835) (lf 1044917583901622294) (lf 3391835) (lf 3391835)))) (node (node (node (lf 84122371432581) (lf 981870486713761803) (lf 882809985133166624) (lf 84122371432581)) (node (lf 11611234467) (lf 8264952078723155656732) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 8486457137089800208438) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507191877809) (lf 8560199052099731406856) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 864791188308672523) (lf 7674701315354766327856) (lf 5436088337)) (node (lf 3959873587) (lf 112162266251316) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 9150539929242110165056) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3482023) (lf 7305649320498383061004) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 1080987063388209163) (lf 8560289163674697580624) (lf 1253401)) (node (lf 105015911276699) (lf 126458870415456) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 1080987063388209238) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178809) (lf 7231817312605183361044) (lf 3178809) (lf 3178809))) (node (node (lf 6375596059) (lf 8486367048604578218008) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 837768495193604148) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 7010429355525432049672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162479) (lf 7231979443291280621590) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548899) (lf 3219847) (lf 8191291199919214952470) (lf 548899)) (node (lf 87046201075363972785569808) (lf 1116976278525362200) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5973270597) (lf 8486457135990288580660) (lf 5973270597) (lf 5973270597)) (node (lf 136905372803303) (lf 8559982879317617229832) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293082253) (lf 14630469643) (lf 1044949469739221024) (lf 95118293082253)) (node (lf 95119165653132) (lf 8486340029205837201436) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449862223) (lf 1080963974583681078) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 1116994970222805003) (lf 8191246185913173721150) (lf 12013756563)) (node (lf 12148048020) (lf 105565599039546) (lf 12148048020) (lf 12148048020)) (node (lf 103367511432038389123694614) (lf 954875279644983372) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3162391) (lf 8560081960708442816524) (lf 3162391) (lf 3162391))) (node (node (lf 84122707067016) (lf 702645113209454616) (lf 84122707067016) (lf 84122707067016)) (node (lf 69823350956091) (lf 7822239236948668891180) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690001951) (lf 9150621011627589025888) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162439) (lf 7969786154746709934100) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 702645113813434392) (lf 7010528444612839030810) (lf 1089541)) (node (lf 99517413499043) (lf 102265050841116) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352457) (lf 9150593965840568942644) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574767) (lf 7674593206973476683784) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 864785690750451723) (lf 7969849215037097885734) (lf 385055)) (node (lf 16040468655) (lf 1035913683047989276) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 8855392020763685584954) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 8559964867118130970636) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339658901) (lf 1080976068271767563) (lf 8781541999571487998020) (lf 99516339658901)) (node (lf 135801968320663) (lf 136352327729216) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 8855473095452583051340) (lf 5973385241) (lf 5973385241)) (node (lf 3178785) (lf 8560181039900245147660) (lf 3178785) (lf 3178785))) (node (node (lf 8043492070650799079562) (lf 774702704563159064) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 864785694911365164) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332689952801) (lf 936831193717538838) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 8560262109091584475156) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 83571944439832) (lf 8781650062872800903194) (lf 13221666949)) (node (lf 819750800901554310) (lf 774704903586414620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 8486367065097252634678) (lf 14698537163) (lf 14698537163)) (node (lf 62129856913457) (lf 7674728314962298044424) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695903) (lf 98965106901044) (lf 8191327237512327004198) (lf 1695903)) (node (lf 132504104607917) (lf 112161729380396) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1080966173606936634) (lf 1728595) (lf 1728595)) (node (lf 958525) (lf 747674506507845644) (lf 958525) (lf 958525))) (node (node (lf 84022336846697872777953286) (lf 131950455947350) (lf 8191327255104513048646) (lf 84022336846697872777953286)) (node (lf 1405158271735988248) (lf 14228111444) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 7010438369321756573716) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 7822239225953552613400) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581246) (lf 8486322028001467220020) (lf 1581246) (lf 1581246)) (node (lf 15570862244) (lf 5460866824533992112136) (lf 15570862244) (lf 15570862244)) (node (lf 3539291) (lf 7305658333195195957270) (lf 3539291) (lf 3539291)))) (node (node (node (lf 83572548509830) (lf 85770362912779) (lf 999903577189629984) (lf 83572548509830)) (node (lf 6862972516324592599178) (lf 810733703289798684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980293) (lf 981884780365398070) (lf 13758980293) (lf 13758980293)) (node (lf 132507124760752) (lf 8781587002582412951560) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14026940557) (lf 100061329932299) (lf 7674728336952530599984) (lf 14026940557)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 1035933474257289280) (lf 14295916741) (lf 14295916741)) (node (lf 3211529) (lf 7969741114352389636108) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 123153758814219) (lf 8781650096957661364312) (lf 18143619768329)) (node (lf 104466155454618) (lf 131956831289446) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843419) (lf 1117019159478976598) (lf 1843419) (lf 1843419)) (node (lf 3309881) (lf 8559982885914686996500) (lf 3309881) (lf 3309881))) (node (node (lf 10671579287) (lf 918817892639277080) (lf 10671579287) (lf 10671579287)) (node (lf 5704818693) (lf 8043645206227906461748) (lf 5704818693) (lf 5704818693)) (node (lf 135805726941383) (lf 7969660047360073564168) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342703) (lf 8191210135125922136086) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 8560262110191096102934) (lf 1335429)) (node (lf 2886000675) (lf 8855419023669752184856) (lf 2886000675) (lf 2886000675)) (node (lf 7047094343) (lf 981883680853770292) (lf 7047094343) (lf 7047094343)) (node (lf 1949898) (lf 891787497707929608) (lf 1949898) (lf 1949898))) (node (node (lf 6346382602072256233604) (lf 15435874315) (lf 1071975465952673824) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 864776896133988380) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 864793388808405050) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 8781316788803793485836) (lf 958517) (lf 958517))) (node (node (lf 29139004497941) (lf 105558888153099) (lf 8191291221909447508030) (lf 29139004497941)) (node (lf 4228309031) (lf 123157785346106) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 1080976068271849548) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293463) (lf 7674701295563557027852) (lf 3293463) (lf 3293463))) (node (node (lf 118757524684936) (lf 105563317338136) (lf 118757524684936) (lf 118757524684936)) (node (lf 69823216705567) (lf 8855256905078282829868) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 1117015861346893920) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293511) (lf 7674728321559367811092) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 810731504870522904) (lf 7305703371390492999706) (lf 4630585349)) (node (lf 12148121765) (lf 10469687324) (lf 12148121765) (lf 12148121765)) (node (lf 12101532535097922191368) (lf 9150666023434607001652) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 110621361578709332299202606) (lf 7674611221371986198536) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187979) (lf 1116987273641295883) (lf 7305793449980110340134) (lf 1187979)) (node (lf 12819226791) (lf 981870489130188828) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 1080966172667199546) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 117110136316053) (lf 116557292945492) (lf 8560226106682844512324) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 119860458373196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769369) (lf 1117004866230616140) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293473) (lf 8781559983183671934988) (lf 3293473) (lf 3293473))) (node (node (lf 1286173) (lf 774702707247513624) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 981879282807259180) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457250336) (lf 122053643190304) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473749) (lf 7010456384819777716246) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 810733698323546123) (lf 855777391849848864) (lf 319495)) (node (lf 8486322024707295297670) (lf 774704906270769180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 918834385313693750) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454063665) (lf 8781532959386884407304) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140957193) (lf 1035926879402246196) (lf 7305703380186586021930) (lf 1140957193)) (node (lf 1080969475564880044) (lf 123156845821996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916739) (lf 8043699256020504772672) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 882782497342226444) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100615582834835) (lf 8456421387) (lf 8781650087062056714310) (lf 100615582834835)) (node (lf 1531963) (lf 16107044950) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 1035944470984310868) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211569) (lf 8191029990041315360788) (lf 3211569) (lf 3211569))) (node (node (lf 86321998758028) (lf 8486322012608304431128) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 6124949611188743929864) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 7305676347593705472022) (lf 3408225) (lf 3408225)))) (node (node (node (lf 352267) (lf 12080734260) (lf 936856480001851424) (lf 352267)) (node (lf 26941055131661) (lf 819740899860201500) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432077) (lf 1116992771199778870) (lf 14027432077) (lf 14027432077)) (node (lf 958515) (lf 8560289124092278980616) (lf 958515) (lf 958515))) (node (node (lf 936845489248239752) (lf 1035927978913873974) (lf 8781541988576371720240) (lf 936845489248239752)) (node (lf 12550824099) (lf 12080627764) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 9150566950839874437184) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 7231889365801174908940) (lf 3178765) (lf 3178765))) (node (node (lf 5972893719) (lf 136348502573176) (lf 5972893719) (lf 5972893719)) (node (lf 4362575931) (lf 16107159664) (lf 4362575931) (lf 4362575931)) (node (lf 1843413) (lf 136347898544214) (lf 1843413) (lf 1843413)) (node (lf 3473723) (lf 855765297221861396) (lf 3473723) (lf 3473723))) (node (node (lf 14966579351) (lf 8855355973274968883224) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 864790092957876276) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365787996358) (lf 6493929528659879837704) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3482023) (lf 7453367393773962166294) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 7674737329858134196246) (lf 286725)) (node (lf 53328528777241) (lf 8265096191712208519192) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 8486421107193269551156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 7969669054559328321544) (lf 1908841) (lf 1908841))) (node (node (lf 1663115) (lf 12885426187) (lf 972886377069330464) (lf 1663115)) (node (lf 97318390292645) (lf 9150404801462079504412) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 981884782781349942) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 6124985642184786214924) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 100064014286859) (lf 8560262124484747264048) (lf 10134659219)) (node (lf 4094074901) (lf 12214517814) (lf 4094074901) (lf 4094074901)) (node (lf 48934106488855) (lf 9150666030031676768320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 8781415867995595816972) (lf 3162383) (lf 3162383))) (node (node (lf 2214797321) (lf 7526974227183351070744) (lf 2214797321) (lf 2214797321)) (node (lf 4362575917) (lf 810742496698466348) (lf 4362575917) (lf 4362575917)) (node (lf 1679517) (lf 8855473103149164445786) (lf 1679517) (lf 1679517)) (node (lf 3277119) (lf 999880487445200916) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 3383707) (lf 792718200034033690) (lf 1204363)) (node (lf 11476983971) (lf 1008889887871205400) (lf 11476983971) (lf 11476983971)) (node (lf 5973352517) (lf 98964502921268) (lf 5973352517) (lf 5973352517)) (node (lf 7584194637) (lf 1071931485487104008) (lf 7584194637) (lf 7584194637))) (node (node (lf 139275) (lf 16643981319) (lf 8191291207615796346916) (lf 139275)) (node (lf 7449468971) (lf 864776898818342940) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 864793391492759610) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7010438364923710062604) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 1080969471201902603) (lf 8781623061066245931070) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 112163071557696) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 8855419052257054507084) (lf 8120901719) (lf 8120901719)) (node (lf 3326235) (lf 7969876222341210996748) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 123155503644696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405495) (lf 8486340038001930223660) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269373598) (lf 666609718919331852) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162443) (lf 8191246162823429537812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 954846692946640920) (lf 7969849208440028119066) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 136349911810076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175202411205714526218) (lf 8855274924974350483510) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911055) (lf 7231979435594699227144) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302667) (lf 837768490630152203) (lf 7969885243834116915238) (lf 1302667)) (node (lf 11215908654132681342992) (lf 1035913684658733084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353681) (lf 8486511182484352008250) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905708339416) (lf 7305604284502109274124) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7822122132367603810436) (lf 1117009263874179083) (lf 7674755370644922777670) (lf 7822122132367603810436)) (node (lf 4362526745) (lf 13691240524) (lf 4362526745) (lf 4362526745)) (node (lf 136904298930329) (lf 1117009263874195540) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211559) (lf 8191327223218675843084) (lf 3211559) (lf 3211559))) (node (node (lf 33537319477269) (lf 8043591147639215128600) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592289) (lf 1080958477025542188) (lf 4362592289) (lf 4362592289)) (node (lf 15101272273) (lf 936845487771353136) (lf 15101272273) (lf 15101272273)) (node (lf 3424599) (lf 936831191234117654) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 972874282441244704) (lf 1630343)) (node (lf 96218878664867) (lf 7822230220953321111580) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 918834387998048310) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 8560181037701221892104) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473609) (lf 98964502642699) (lf 8781541985277836836906) (lf 3288473609)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 954868679890862144) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 999876089398689804) (lf 3252619) (lf 3252619))) (node (node (lf 819738705199775878) (lf 119855828156506) (lf 8191327260602071187536) (lf 819738705199775878)) (node (lf 94905178115550791936065562) (lf 131956025983066) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070875) (lf 1080983764853276758) (lf 14967070875) (lf 14967070875)) (node (lf 3424565) (lf 6125012668180596998164) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 9150422813661565763608) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 8486340042399976734772) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118569510) (lf 5534689829625983565832) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359079) (lf 7969786155846221561878) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3473785) (lf 8781541974282720559126) (lf 548875)) (node (lf 87045020344130017658339344) (lf 981868287690981400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126457663250566) (lf 954862082821095476) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121098345) (lf 6051225685288554807304) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000833945388945089052676) (lf 14228185172) (lf 1044946171204288544) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 837755298369716252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 8855473083357955145782) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 7231790286609372577804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 102260353220619) (lf 7969876249829001691198) (lf 10403111059)) (node (lf 12148162724) (lf 131953610063926) (lf 12148162724) (lf 12148162724)) (node (lf 103367511432038939215151126) (lf 8486457149184428113996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 7674638245168773726220) (lf 3293455) (lf 3293455))) (node (node (lf 119307280507029) (lf 8486204919017992585240) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094009373) (lf 810742499382820908) (lf 4094009373) (lf 4094009373)) (node (lf 69825498701915) (lf 1080983765792981082) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408193) (lf 7231916391796985692180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3506559) (lf 909811792090497050) (lf 1597587)) (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 5973254153) (lf 981883683269722164) (lf 5973254153) (lf 5973254153)) (node (lf 69826572574823) (lf 7010510420318724866056) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 90119) (lf 1106046) (lf 7231979452087373643814) (lf 90119)) (node (lf 11879702699) (lf 8486457122796149047324) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 954865381355978810) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 7674521151578461880332) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626131) (lf 112155958018059) (lf 7969885260326791331908) (lf 99516339626131)) (node (lf 105015642742935) (lf 123158187999296) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 8855446073854818779212) (lf 66526963769429) (lf 66526963769429)) (node (lf 3473693) (lf 7674737324360576057356) (lf 3473693) (lf 3473693))) (node (node (lf 120409073885339) (lf 10201579544) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691372703) (lf 8265006130714777223212) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 1071933685383413772) (lf 1843297) (lf 1843297)) (node (lf 3391821) (lf 8191291198819703324692) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 1008889888475185176) (lf 7969930273233320935450) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 6862963500321660567580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980291) (lf 864791189785149494) (lf 13758980291) (lf 13758980291)) (node (lf 62129856946281) (lf 8191210127429340741640) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1433735) (lf 918833285130780683) (lf 8191291208715307974694) (lf 1433735)) (node (lf 106114751783085) (lf 100067101294636) (lf 106114751783085) (lf 106114751783085)) (node (lf 8855446076609906966672) (lf 8855473085556978401338) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007675) (lf 8191048000041778364428) (lf 1007675) (lf 1007675))) (node (node (lf 7822230220957885309060) (lf 123154362794070) (lf 8191291226307494019142) (lf 7822230220957885309060)) (node (lf 8120705077) (lf 126458065109076) (lf 8120705077) (lf 8120705077)) (node (lf 136354006204568) (lf 8855419056655101018196) (lf 136354006204568) (lf 136354006204568)) (node (lf 3326247) (lf 8781695091172493295628) (lf 3326247) (lf 3326247))) (node (node (lf 10478020867438799962132) (lf 9150395792063801491480) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11806208975238779502624) (lf 7822239241346715402292) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1900708) (lf 972891876573773904) (lf 1900708) (lf 1900708)) (node (lf 3440987) (lf 1071939182068498454) (lf 3440987) (lf 3440987)))) (node (node (node (lf 684626317392527492) (lf 1008892084880637963) (lf 891817184522125344) (lf 684626317392527492)) (node (lf 12550774955) (lf 8486313007608072929308) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531337228) (lf 8855392018564662329398) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132506789224625) (lf 7969930263337716285448) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 918834384642424843) (lf 7969849220534656024624) (lf 5436219409)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 12544308436063486509076) (lf 954868682575216704) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3514795) (lf 8191093036038052151308) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768341) (lf 1117015861950873696) (lf 8781650092559614853200) (lf 18143619768341)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1117015860944044118) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211577) (lf 7305604288900155785236) (lf 3211577) (lf 3211577))) (node (node (lf 4228112407) (lf 9150449835259330035736) (lf 4228112407) (lf 4228112407)) (node (lf 945866985711370435) (lf 7527136372163099492404) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 135805324288199) (lf 7231790284410349322248) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260783) (lf 7305766419586253045782) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 8560226081394077073430) (lf 1106053)) (node (lf 1335331) (lf 83571340132376) (lf 1335331) (lf 1335331)) (node (lf 7047012421) (lf 8855392017465150701620) (lf 7047012421) (lf 7047012421)) (node (lf 16712081641) (lf 747672307484590088) (lf 16712081641) (lf 16712081641))) (node (node (lf 112711552868493) (lf 15033491552) (lf 1071971067906097184) (lf 112711552868493)) (node (lf 96768634421388) (lf 9150422815860589019164) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448523) (lf 1116992771602710582) (lf 14027448523) (lf 14027448523)) (node (lf 16510501042) (lf 7969660049559096819724) (lf 16510501042) (lf 16510501042))) (node (node (lf 14161240211) (lf 102263037575179) (lf 8560181067388035842110) (lf 14161240211)) (node (lf 1499191) (lf 112162668904506) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 981896874993303628) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 8781442889593360089100) (lf 3211543) (lf 3211543))) (node (node (lf 972861642219094152) (lf 94568200896536) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956087) (lf 8043600165833586163756) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701903) (lf 1035951068054077536) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211591) (lf 8560081965106489327636) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 702645106632753163) (lf 7305676349792728727578) (lf 872488965)) (node (lf 11611185315) (lf 105563585773596) (lf 11611185315) (lf 11611185315)) (node (lf 7047094281) (lf 1008905281033994292) (lf 7047094281) (lf 7047094281)) (node (lf 69826438291503) (lf 7969741112153366380552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647199) (lf 954857684640038923) (lf 8191210143922015158310) (lf 647199)) (node (lf 11745452199) (lf 1116978477548617756) (lf 11745452199) (lf 11745452199)) (node (lf 7584096337) (lf 9150539925943575281722) (lf 7584096337) (lf 7584096337)) (node (lf 16712130743) (lf 8781325796003048243212) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525703317) (lf 1117004866834595916) (lf 7969903274725300846660) (lf 117108525703317)) (node (lf 855784546461073558) (lf 12885934144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426865689) (lf 1035940072937799756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211553) (lf 8781541968785162420236) (lf 3211553) (lf 3211553))) (node (node (lf 8043618172539944263818) (lf 8043555118842196099096) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299327662) (lf 918828887755554860) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332287299617) (lf 936833392740794394) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375445) (lf 8781623037976501747732) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 83571339624459) (lf 855775192826560544) (lf 13221798021)) (node (lf 1035923583015338118) (lf 8264916049926136627228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 8855301946572114755638) (lf 14698504387) (lf 14698504387)) (node (lf 62129856716849) (lf 7969876220142187741192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 98961818288139) (lf 8560262118987189125158) (lf 1695919)) (node (lf 132503030833297) (lf 116559775957036) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 1116994970625966138) (lf 5839167571) (lf 5839167571)) (node (lf 892989) (lf 765688905285763084) (lf 892989) (lf 892989))) (node (node (lf 84023517438318590189256710) (lf 131948912230411) (lf 8560262136579375169606) (lf 84023517438318590189256710)) (node (lf 1405189058061565976) (lf 14630469718) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 52232909905995) (lf 8855446078252865290324) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309867) (lf 7231799298206673846292) (lf 3309867) (lf 3309867))) (node (node (lf 10537361557) (lf 819738700836945944) (lf 10537361557) (lf 10537361557)) (node (lf 12953567408) (lf 8855256909476329340980) (lf 12953567408) (lf 12953567408)) (node (lf 1892455) (lf 5534653800828964536328) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 7969741119849947774998) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138699) (lf 11543085067) (lf 1044939574134423584) (lf 1138699)) (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1008906378532274230) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085498367650955440) (lf 8191327221019652587528) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879456905) (lf 981884780365135883) (lf 7969876242132420296752) (lf 11879456905)) (node (lf 12550856883) (lf 126455917625396) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1116998268757917760) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 8191102043237306908684) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 1117019160485757030) (lf 8781695132953935151192) (lf 2214797335)) (node (lf 104466155389082) (lf 136354877866086) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794261) (lf 126452293746774) (lf 1794261) (lf 1794261)) (node (lf 3359035) (lf 738671705165398036) (lf 3359035) (lf 3359035))) (node (node (lf 12819095707) (lf 8043699234030272217112) (lf 12819095707) (lf 12819095707)) (node (lf 13758931139) (lf 8265006135112823734324) (lf 13758931139) (lf 13758931139)) (node (lf 135805726941351) (lf 5682272789415183171592) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375473) (lf 8560145016600784257046) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 8781623039076013375510) (lf 1597573)) (node (lf 3422904355) (lf 981868290106933272) (lf 3422904355) (lf 3422904355)) (node (lf 5436399625) (lf 1008905279020646452) (lf 5436399625) (lf 5436399625)) (node (lf 1949866) (lf 936823494652723208) (lf 1949866) (lf 1949866))) (node (node (lf 7526974222789667537028) (lf 16107044871) (lf 7969849213937586257956) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 8265006121918684200988) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 8043645209526441345082) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 675616912067182604) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 981890277923356683) (lf 8560226103384309628990) (lf 46731190542357)) (node (lf 4228309015) (lf 126456320278586) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 1117004865827684428) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326231) (lf 7969849200743446724620) (lf 3326231) (lf 3326231))) (node (node (lf 118757524668552) (lf 112160387203096) (lf 118757524668552) (lf 118757524668552)) (node (lf 96111964126363120197550110) (lf 7084387488397454164012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418591) (lf 1080990362862747750) (lf 69825364418591) (lf 69825364418591)) (node (lf 3342663) (lf 8191237155624174780436) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 819738704125280280) (lf 7674638252865355120666) (lf 1409392645)) (node (lf 11611185285) (lf 119857237147676) (lf 11611185285) (lf 11611185285)) (node (lf 12101532535098593296392) (lf 1080962875072053300) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 13503584176538181550126) (lf 7231916385199915925512) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187975) (lf 94566456066059) (lf 7674728331454972461094) (lf 1187975)) (node (lf 16040452263) (lf 8486511165991677591580) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 102263037804602) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496543863466164312) (lf 6272586616372495335436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99516339626117) (lf 116554004594699) (lf 8781587035567761784900) (lf 99516339626117)) (node (lf 1107989974220062870) (lf 123158993305676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 981901273039814740) (lf 8120901657) (lf 8120901657)) (node (lf 3178789) (lf 7969930265536739541004) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236565) (lf 6715425574329711493144) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 9150566939844758159404) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401054597152) (lf 127551201411104) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490133) (lf 792716001010778134) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 819740897712504843) (lf 855780690384781344) (lf 581639)) (node (lf 1400875) (lf 6715425576528734748700) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 8043699250522946633782) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992464) (lf 7453376393276635529224) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214731789) (lf 1080962874132037643) (lf 7674701312056231444522) (lf 2214731789)) (node (lf 1080961229026328720) (lf 126455380754476) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 8265060184905422045248) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 891789696731185164) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615985504407) (lf 1008926169741606923) (lf 8781695123058330501190) (lf 100615985504407)) (node (lf 34638576050203) (lf 16643981398) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844702937114) (lf 9150666041026793046100) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244337) (lf 8559964871516177481748) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 8855256894083166552088) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 7822257255745224917044) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 7231754255613330292744) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440993) (lf 7010555464011580047382) (lf 3440993) (lf 3440993)))) (node (node (node (lf 614411) (lf 12214919222) (lf 972885277557686304) (lf 614411)) (node (lf 59926672416811) (lf 8043600157037493141532) (lf 59926672416811) (lf 59926672416811)) (node (lf 936861435992506508) (lf 100064014549046) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007735) (lf 5534689831825006821388) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 1080963973643681803) (lf 7969930285327948841008) (lf 1204243)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (node (lf 14295802005) (lf 981890280339488832) (lf 14295802005) (lf 14295802005)) (node (lf 3195149) (lf 7305676342096147333132) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 136347898544139) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124085) (lf 16644030584) (lf 4094124085) (lf 4094124085)) (node (lf 1843405) (lf 8486511200076538052698) (lf 1843405) (lf 1843405)) (node (lf 3506491) (lf 882786895388737556) (lf 3506491) (lf 3506491))) (node (node (lf 14966841503) (lf 9150503878454858579992) (lf 14966841503) (lf 14966841503)) (node (lf 14295801989) (lf 7822338320538517733428) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365787996326) (lf 7010438362724686807048) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3506545) (lf 7674728322658879438870) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 7969885235038023893014) (lf 548869)) (node (lf 53328528777233) (lf 8486457120597125791768) (lf 53328528777233) (lf 53328528777233)) (node (lf 113263053914246) (lf 8855355988668131672116) (lf 113263053914246) (lf 113263053914246)) (node (lf 66528037642343) (lf 8191029983444245594120) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 12886040640) (lf 999907975236206624) (lf 1155085)) (node (lf 97318390292621) (lf 819740902544556060) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 8486511180285328752694) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 6272559594774731063308) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 864793387331960843) (lf 8781623053369664536624) (lf 10403094675)) (node (lf 3557072917) (lf 119858981978166) (lf 3557072917) (lf 3557072917)) (node (lf 47834326425623) (lf 1080969472141819968) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 7010555458514021908492) (lf 3211535) (lf 3211535))) (node (node (lf 5972959257) (lf 7822122132363240767512) (lf 5972959257) (lf 5972959257)) (node (lf 4362575901) (lf 8264952087519248678956) (lf 4362575901) (lf 4362575901)) (node (lf 1008926177527169180) (lf 9150621008329054142554) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3309887) (lf 1044916484389994516) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 3408255) (lf 855768595756744730) (lf 1335435)) (node (lf 12013854883) (lf 8855473066865280729112) (lf 12013854883) (lf 12013854883)) (node (lf 7047094341) (lf 8265123228703135580212) (lf 7047094341) (lf 7047094341)) (node (lf 7584194605) (lf 7305649318299359805448) (lf 7584194605) (lf 7584194605))) (node (node (lf 253969) (lf 16644104312) (lf 8191327236412815376420) (lf 253969)) (node (lf 4228243495) (lf 8265060165114212745244) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 8265060181606887161914) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 7231799293808627335180) (lf 8523800679) (lf 8523800679))) (node (node (lf 86321931657363) (lf 1116998269764829248) (lf 8781650082664010203198) (lf 86321931657363)) (node (lf 105015642841255) (lf 116561118134336) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401625) (lf 9150566957436944203852) (lf 5973401625) (lf 5973401625)) (node (lf 3375389) (lf 8191237151226128269324) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 126454038577176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405487) (lf 9150422824656682041388) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926708908190) (lf 76973665943564) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 8781541973183208931348) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074084997) (lf 954846689523597323) (lf 7674737332057157451802) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 10470015004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500821782538) (lf 9150422830154240180278) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911023) (lf 7305766411889671651336) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433739) (lf 864790093561856052) (lf 8191246172719034187814) (lf 1433739)) (node (lf 11216124826914795126800) (lf 9150666010240467468316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898670284) (lf 8855446063959214129210) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712007896) (lf 7453178237092054122508) (lf 16712007896) (lf 16712007896))) (node (node (lf 7822230220957885309074) (lf 116556688949259) (lf 8560199086184591867974) (lf 7822230220957885309074)) (node (lf 8120705079) (lf 14227783764) (lf 8120705079) (lf 8120705079)) (node (lf 136354476007636) (lf 116556688965716) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227943) (lf 8560262104693537964044) (lf 3227943) (lf 3227943))) (node (node (lf 33537319477261) (lf 8264952076524132401176) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738356162593) (lf 6863008549512073887796) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958062288) (lf 936853183950094398) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490135) (lf 972859988789952534) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 954848888546885643) (lf 999895880608120864) (lf 1122313)) (node (lf 11745468587) (lf 810733700605444124) (lf 11745468587) (lf 11745468587)) (node (lf 12249124497688531386436) (lf 954863182332723254) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192074449) (lf 8781541966586139164680) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957257) (lf 837769590141796363) (lf 8781587021274110623786) (lf 5435957257)) (node (lf 3691421747) (lf 102266661453876) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 8265096213702441074752) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 1044912086343483404) (lf 3318163) (lf 3318163))) (node (node (lf 819742003801809030) (lf 119855223881739) (lf 8560262142076933308496) (lf 819742003801809030)) (node (lf 94905178124557991190806554) (lf 136354072559706) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14698569931) (lf 1117012562409111638) (lf 14698569931) (lf 14698569931)) (node (lf 3506485) (lf 6493947549655459119124) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 7822284261949826400280) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 8855274923874838855732) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 5682263782215928414216) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424615) (lf 8560081966206000955414) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 7674755344256643710998) (lf 286739)) (node (lf 87046200935750735069642768) (lf 1008889885857857560) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177349128326) (lf 8043735278220454035508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145191) (lf 7305604282303086018568) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 972891874627551264) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 8043618171436002656284) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989319) (lf 1035927978309894198) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 981886979388424203) (lf 7674737351848366751806) (lf 12013723795)) (node (lf 12148162708) (lf 136351656640566) (lf 12148162708) (lf 12148162708)) (node (lf 103367511405016791359471638) (lf 8855392030659290234956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 7969786150348663422988) (lf 3326223) (lf 3326223))) (node (node (lf 119307280507017) (lf 8855139800492854706200) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 1117012562812010586) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522881) (lf 7305703368091958116372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3539327) (lf 936833390257373210) (lf 1597603)) (node (lf 10773132750418740527108) (lf 98966515908636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7046995977) (lf 8486511179185817124916) (lf 7046995977) (lf 7046995977)) (node (lf 62129856897071) (lf 7231871349203642138632) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 253963) (lf 1032203) (lf 7305766428382346068006) (lf 253963)) (node (lf 11879702695) (lf 9150539909450900865052) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 8043735281518988918842) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 7969669056758351577100) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 981896874993221643) (lf 8191246189211708604484) (lf 117110136283283)) (node (lf 135802505322663) (lf 126456722931776) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332377) (lf 9150593979034708475980) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490077) (lf 7969885229540465754124) (lf 3490077) (lf 3490077))) (node (node (lf 120409073868947) (lf 6715389545532692463640) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309487) (lf 8486367059599694495788) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018385) (lf 855766400424722454) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457357) (lf 8781587009179482718228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 1008889885857349643) (lf 8191291202118238208026) (lf 13221601413)) (node (lf 100617059360931) (lf 7084324429206577840156) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698520779) (lf 8043645207327418089526) (lf 14698520779) (lf 14698520779)) (node (lf 62129856946257) (lf 8560145008904202862600) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1695879) (lf 954862086109429812) (lf 8560226090190170095654) (lf 1695879)) (node (lf 132504104607919) (lf 102266124582956) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670224) (lf 1035930177333149754) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007725) (lf 8781343810401557757964) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 123151745466379) (lf 8560226107782356140102) (lf 1237015)) (node (lf 8120606745) (lf 131955623329876) (lf 8120606745) (lf 8120606745)) (node (lf 136354476007576) (lf 9150566961834990714964) (lf 136354476007576) (lf 136354476007576)) (node (lf 3162411) (lf 675621310113693716) (lf 3162411) (lf 3162411))) (node (node (lf 10478020867438799962124) (lf 810731504266543128) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953567408) (lf 819754093999734836) (lf 12953567408) (lf 12953567408)) (node (lf 15570862244) (lf 972891876976427088) (lf 15570862244) (lf 15570862244)) (node (lf 3473755) (lf 7010510428015306260502) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79174032212100) (lf 1116978478555529244) (lf 936853181466918944) (lf 79174032212100)) (node (lf 12550791339) (lf 8855247889082935050268) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 9150539923744552026166) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124957392) (lf 8191291192222633558024) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 9731940489) (lf 954863185621057590) (lf 8191210149419573297200) (lf 9731940489)) (node (lf 12550840499) (lf 12080300084) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 981890277923536960) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 6272640659568023879692) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 1117015860944044043) (lf 8781695128555888640080) (lf 13745439023113)) (node (lf 102816351084699) (lf 136354475212896) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 123153758814294) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227961) (lf 7674539170375017906196) (lf 3227961) (lf 3227961))) (node (node (lf 6375596055) (lf 864774699795087384) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 7822284277342989189172) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 7305577260705321746440) (lf 135805324288167) (lf 135805324288167)) (node (lf 3285391) (lf 7674701301061115166742) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 8781587010278994346006) (lf 1138821)) (node (lf 2617548835) (lf 8265123213309972791320) (lf 2617548835) (lf 2617548835)) (node (lf 4765294601) (lf 9150539922645040398388) (lf 4765294601) (lf 4765294601)) (node (lf 136355549880550) (lf 855758700152094728) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 95118293049477) (lf 15033171979) (lf 999917870841004064) (lf 95118293049477)) (node (lf 1433647) (lf 837755301054070812) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 7527136375461634375738) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 8191020978444014092300) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 918839882200645643) (lf 8781541996272953114686) (lf 7748434236364146507923)) (node (lf 3691405351) (lf 116560715481146) (lf 3691405351) (lf 3691405351)) (node (lf 53332287348821) (lf 1008918473160179788) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 7305766414088694906892) (lf 3227927) (lf 3227927))) (node (node (lf 118757524684948) (lf 98966247473176) (lf 118757524684948) (lf 118757524684948)) (node (lf 69823216705591) (lf 8264961094718503436332) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 9150666047623862812768) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 8781442893991406600212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 10201653272) (lf 7674611231267590848538) (lf 1409359877)) (node (lf 12148056227) (lf 112160655638556) (lf 12148056227) (lf 12148056227)) (node (lf 7047159817) (lf 8855473082258443518004) (lf 7047159817) (lf 7047159817)) (node (lf 13503521126143398363182) (lf 8191102041038283653128) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647215) (lf 94563771711499) (lf 8560145025396877279270) (lf 647215)) (node (lf 12819226795) (lf 8486484144393913319452) (lf 12819226795) (lf 12819226795)) (node (lf 6510223377) (lf 954865384040333370) (lf 6510223377) (lf 6510223377)) (node (lf 16577781943) (lf 693631310576697356) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 1117004865827602443) (lf 7969930296323065118788) (lf 99516071190661)) (node (lf 1107989974220161190) (lf 116561923440716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967257) (lf 9150666036628746534988) (lf 8120967257) (lf 8120967257)) (node (lf 3244321) (lf 7674755338759085572108) (lf 3244321) (lf 3244321))) (node (node (lf 8043618171440365453450) (lf 8486276976612030644248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299327646) (lf 8486421102795223040044) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1585320401457315920) (lf 114357061681184) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391829) (lf 8560289130689348747284) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 10469212171) (lf 882796790993436704) (lf 73735)) (node (lf 1035927981061849222) (lf 8486276978811053899804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 9150449851752004452406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722695761) (lf 8191237149027105013768) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842271574581133446) (lf 981883683873701940) (lf 8781623047872106397734) (lf 7600842271574581133446)) (node (lf 132504104607889) (lf 11543429164) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 7822338327135587500096) (lf 6107603027) (lf 6107603027)) (node (lf 1711434936395595836) (lf 792710503452639244) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 84023517546408279848181766) (lf 136348502523990) (lf 8781623065464292442182) (lf 84023517546408279848181766)) (node (lf 1405189058732671000) (lf 15033172054) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 7305586274501646270484) (lf 3457325) (lf 3457325))) (node (node (lf 10537361549) (lf 8043600154838469885976) (lf 10537361549) (lf 10537361549)) (node (lf 1581232) (lf 819754096684089396) (lf 1581232) (lf 1581232)) (node (lf 61029942616135) (lf 5682227753418909384712) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 8191102048734865047574) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106507) (lf 12080701492) (lf 1071961172301299744) (lf 106507)) (node (lf 26941055131685) (lf 7084369465202851627036) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432133) (lf 1035927976699150390) (lf 14027432133) (lf 14027432133)) (node (lf 132506722107568) (lf 8560262102494514708488) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14026940553) (lf 1008906381149601846) (lf 7674737344151785357360) (lf 14026940553)) (node (lf 12282388643) (lf 131953475846196) (lf 12282388643) (lf 12282388643)) (node (lf 14564368581) (lf 105561572687936) (lf 14564368581) (lf 14564368581)) (node (lf 3260681) (lf 8781397853597086302220) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233367) (lf 126452897923174) (lf 48930482233367) (lf 48930482233367)) (node (lf 102816283967642) (lf 15436071014) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794253) (lf 1117024657037197398) (lf 1794253) (lf 1794253)) (node (lf 3391803) (lf 747678904554356756) (lf 3391803) (lf 3391803))) (node (node (lf 14966579355) (lf 8265060162915189489688) (lf 14966579355) (lf 14966579355)) (node (lf 14295802051) (lf 8486367063997741006900) (lf 14295802051) (lf 14295802051)) (node (lf 131407143297191) (lf 675614713043927048) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 8781505945485701529622) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 738675003700281370) (lf 1204359)) (node (lf 11208532131) (lf 8486511163792654336024) (lf 11208532131) (lf 11208532131)) (node (lf 7047159879) (lf 1035926877187522612) (lf 7047159879) (lf 7047159879)) (node (lf 15973564586) (lf 972852292208558088) (lf 15973564586) (lf 15973564586))) (node (node (lf 7527046280383705464964) (lf 16107233392) (lf 7674737337554715590692) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 8265006138411358617658) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 6051207673089068548108) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801155093) (lf 1008911876090232839) (lf 8781587032269226901566) (lf 46732801155093)) (node (lf 3691307031) (lf 131953878499386) (lf 3691307031) (lf 3691307031)) (node (lf 6510288983) (lf 112158642454604) (lf 6510288983) (lf 6510288983)) (node (lf 3195163) (lf 8191210129628363997196) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608856891422) (lf 7822257251347178405932) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 105785658228184424664121374) (lf 1117019159881777254) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408201) (lf 8781532965983954173972) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 837753097467133963) (lf 8191147086930162090010) (lf 2483134469)) (node (lf 12148056197) (lf 123155772080156) (lf 12148056197) (lf 12148056197)) (node (lf 12101532535098593280008) (lf 1116991672091082804) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175194343) (lf 7305703361494888349704) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302673) (lf 819754097288069172) (lf 7969876236634862157862) (lf 1302673)) (node (lf 16040583343) (lf 9150593952646429409308) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 8486484160886587736122) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905775456473) (lf 6493947545257412608012) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117110136348821) (lf 981901273039798283) (lf 8191327254005001420868) (lf 117110136348821)) (node (lf 4362526773) (lf 126457528238156) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930389) (lf 1008922871206690900) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195173) (lf 8191291194421656813580) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236557) (lf 7527082313574408159256) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 855775196517744678) (lf 15101321433) (lf 15101321433)) (node (lf 3539285) (lf 855766396733489174) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122439) (lf 837755296490422283) (lf 882802288551657504) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 6862999529118679597084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710789) (lf 8486421108292781178934) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577312605488510992432) (lf 7674737322161552801800) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 7969849217236121141290) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 131952938975276) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569923) (lf 8855355995265201438784) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902398014) (lf 909804095509102604) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985488019) (lf 1080983764853276679) (lf 8191291228506517274698) (lf 100615985488019)) (node (lf 94905178124558541550665770) (lf 1032278) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 1080980467258097748) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260721) (lf 8781325800401094754324) (lf 3260721) (lf 3260721))) (node (node (lf 2214846491) (lf 9150404799263056248856) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 837768492509249588) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 7305541231908302716936) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473761) (lf 7231916392896497319958) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1155211) (lf 12214255627) (lf 999906875724562464) (lf 1155211)) (node (lf 59926403915789) (lf 8264961085922410414108) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 8486484158687564480566) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1080963975456096310) (lf 8191291214212866113584) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 105565330604086) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972894631594852500) (lf 8855446067257749012544) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244301) (lf 7453250294686092181516) (lf 3244301) (lf 3244301))) (node (node (lf 2214797333) (lf 85772107743256) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 6715425585324827770924) (lf 4094124077) (lf 4094124077)) (node (lf 1843357) (lf 8855446081551400173658) (lf 1843357) (lf 1843357)) (node (lf 3522875) (lf 891794094777696276) (lf 3522875) (lf 3522875))) (node (node (lf 999903581552459926) (lf 918817895323631640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 954875284410613892) (lf 918833285802065972) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071984270166769830) (lf 7231799291609604079624) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3359091) (lf 7969876227838769135638) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p36889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e424b80d6a5ef03e497ac49901ad4bce010801b00dd49ce939808e94eb29d41ca8a88a5e301ec94047958e3e1e5296bc05725ad4bbe9508210a5db0f7c224525da4ba02e2975c2a124714ba607c92e4a5cf1e543d3c8130f4d4b9604182ad01ad497e05c925f02a94b8e19683bca5c3018c15780d6a5bb07a403c92dca5bf0c943a552dd82064b6e1929280a5b3030c17052d78596473c91c470f8e1e02e296ac6d907454b4e1f185caa54705cc95147058e0a02e2968c50907962ca2967c0b90e0a20443ac92cd87960b2a91dd23b048d4b2e0bc874aa5930e4c57e52c380ae4b0a963c35d07394b1637a875ca58700e403452c182e6038c14d874aa4870f1c16543a1878a0e823a5c05724d21f5c3a58245001e0014921526980ae1be438d9268a4bb497412552bf8db20e823c2c7ef0f094af633682dc8eab1f5c3aa52bb80c207ec0b1479d8f121e72939d27301714ae60268289256f088412047078e0e02e295ac2b30cdd4ace07882d8a50b4a1410652b1843e0902957c0bf05b14ab637a86fea557040c0a9425f86ba097a954c4d90b16156a917c063245d4a9e0fa82b107714a96413877790321dda951c05701c6078410681532543498439b529f8c221b0293bc1f505760ee23d9c07f01e20a2c93b46e98dd21eca94ec2af04a54a6e36b88071032205a94cc38f07a501b605f80cb00d91bb637687bca45f0abc9175297904e1f2e40c87ca9013202c404470d8e1a02e294ac7c70fc620b23dbc8190f6d1e2e099830e8eeb1e2c3ba529383f20cea36fc6a90b221b7a948c2eb072e0d8240ac8150dad208e4128823242d4a3e24d80d6a51b0114038527181de49c2926c2610ea302e492687508e9f20443a7528b808e01c2944c21b0bbe0932943c8030e8d4a1639b86f590061bd2941c17304194a0602c80b924be056293fc8250ee949f606983bc8dfb204c37e527ba46a0b1a93cc6df23371b5c8cd88228ddf1bbc41191fe9037206c36b5277809a026a93ac8130ea1497692e8746a4df016c93752738e0a204437d527180fe010c04d46e981721ba438747098e1202e23cbc8030f2d49be10d8246a4db0f7c2848404a4d705e491947178206496a372c047234d1b8e02c80e502f202e438287090dc61b94378871724d301a40018152a4cf011c8d65259a4b202e2036c04500d94996042849501ad498e92f80b8a4b7496c05c526190061c5a92fc71724bb200c384525b8e1647240a952598e1a1d8616486e78dce1d8292bc76b0e272044389525580b200e40718173246701a405c92330de11c8e3f78722a47f056c8e14743a47e1d0a929c1e702a549464088742a49f017c036471f90261c7a3c9c8110f2549364098706a49703a4923524980b60f2c122820d0e8620443995247841a491605c92330e6506d604081b48e331c643f78748a487054c03492418e2648fe40886f0a47b1b9c3a5523b8e9602e4373870c837302040dc5239843609120dcc10d037148de162923581721d64919c8110e0948c603182bb245f087c129522d80c60aec10f8254a45720ac3fcc65f0dd71bac3fc52298d3e1b748c8d1910d79489e00e802f0481489602491a6a44703d416e43b7810206e21dac3b701a20ed2910c537096a18348ef521f844e1a52376c6ed101d487610285b8a4371a8430586bca43306840e652178d3e47fa90ac1332421484e35684030a154846176830ea40303542d445bb8dae16ec9008816a41f1ad4361520da40616e28e0d1c100611e2e377878aa4171aac36f52098266481e177830ea40b16dc901c7b7240320643ed51ff8d921b7a8fec2ef23f704ec187480190021a328fcc72b0f73202c3dc47c98f92209439346138c2647de35986c0a3eb1f443f1877ca3e71ed48f8c8250f9147be3e48825100947b628591eb8f6a1f0641287c08ecb202c3b251e985ae0b3c06b51e78d62148c0a8850ca3cb0adc13951e38d921b6c32e91e1904620943fa51df8d7a47762db84d19012202c3ee44c7898e030c26851db8d32146426a84e8a3b3006401683fea3af088c1108376a3ab017c07a806c80e3017c03851a987ce46a28e9d1d3210a106c84751d38862107c84151d1a3a239b420d8e60a3a34734738841f1cbd473e3a188110eb11e064088780a39b10c420c8e64880f019420351cb8f3247263f78718a38f10242f68694a38b0bbc18651c38192033c01851c184461a528dfc065093a101a8dec66f0cee0acc8ddc4a701ad3e9608584e29eb73ec47ad85051f4946e635986c4a36f00b41f2814b06161a528dac58d0b7546ce0828144a363126426751af80be03d403751ad80be01ba8d5c2b30c9146a6042849d08ad468e04283e32345169624b806507c210222d0c5a501a616828d3c05f01ee01ba8d2c05f092e10228d1c46f092a115a8d0c497080d467e11f8237006146762ac86d70f92466e4128814a333089413951978dae1d5c3fd881ca32b1a4c34781f303ea0ce28c9c5f723054646402918f904a208a8c6c1150365350e6a18d550a3635aa6a1c5210a5a350a8c5c4db09ba00c28c4c23b15ed461e31382c30cc9461636682eb07220dec1af5127a24e444c2ef90b4a307089415a825aa3031b2c2c584d90ab145de28f84af22ed45fe3128466a2fb2ca42908b2ca2f70d1c58646bd8d2e1af28bcc4b1096a34ba8bbc4030871) (ReplayFast.packedGroup 6 0xeea9e5c37b27954f8e1f3840ea7c311c426353df8ffe1bac33253dd809e11d49edc3e307fd4f6630a85cca7af185436353d58f7a20729e9c2ef06ed4f462cb8560a79f13549e6c7b709d14f2e1c98362a79308ec18853c785de0c429e2c23b06254f0e3d687daa32f465c14153c18b9a172c02a83e507fd4efe1fc85d0a77b09b41bb53bb8f6e16449dcc7db0b6d15762c6855ca76f01e403e938909ae4ed63e693b38f7213aa9d8c2b707714ebe259862508d14eb61618280a7571d5c3bd53a9824607429d3c2d307ad4e9630a86c0a7470b4c1ea53a1a4fe1c9a9cfc26d0c394e763e8855ea7372054174927f06c94a6e94d86bca73309b41b853978f5e1f3a9cac26d27270bbc1b8539185d20d929c7c07d00ee12cc234538d80f201dc1c38209039d4e2e24c84c501ad4e2626b855e8f37016c3cd8797247a1c240058246a70f01f42468704a70b00641205383841a4cb40455381809e02729bfc35d07453c1e14f82ab1e0d447e880829d223d472e02c8509102e472c0ac537d807a016406e937910224dee38986faa6f3070c0455377853a0f1c1ce5375853a0f1c386878707394dce021809ca6e307cc08681b08ad715ac8c6536f863a054a9b6c08b265a083a9b5c11305de06c29b4c0f526cf01248d65365878e078c942536381c20104232808ea6c30b7406a84caa6bf03d4039535d8be61a529adc585013d0fa61f486948ea301ec151835d0ea14d6696083fea6af085c961874304894d56252840ea6a70bb418653518946103a9a7c4850e094d3603081f901ad4d2e18f8152a693005c8d643b38542086c03d805b0e121c34943875507654d1e02291aca68b0acc33482dca6870c6c965534181b600d4034533f81aa132299ec3a901ad4cee15881fd25ed46ee0fe91baa67305140a6810906194cde32080d6a66b1e243a65333820a05a2998c05507fd4cbe0168406a65b1bf439a532b8032493a994c035037e4a12993c4a7261d4c9619883290d294c8e14d85d92643194c31b51bb857e46ea388c4a30819049604581250e221bfa98fc31f24a61c64125531d86b60ef2983d30725954c6e18f9252a6330ba41af53178b6a083a98ac3e1080d4c4e1f083fea62314240ac530f857e19221d9c24504c60c541ad83b2a61b1754207530b817e0ef2984c1f9020a0582983c7490ee20d4a982c2bf2607129406b52f9857e0eea976c31f25d74b2c38c9252a5bb03cc23c809ea5af060403452c187ca1a52948c0692482494a944d19b0db549e60c29284a4e72074936c7e10b6d49763d8881ca4ab4a1c965433d82e6494a19ac3350d220cf2924c0e92491490e03b9272a477016c91d522980b64972905c6c924f1471e03291c6a36f014c8db51d1808a493a8e6c29b25ad45fe0f092548f07016c3c1425f80f6097a412c29d2485208603e92ec903f0a9c96e481980ba4a2240bc48b24d9204e30291d090230784981406f80ca01ba405c06525f1200e0f092c090031b3494847fb8d9248a23f9c6c924151fc621991cc80d3015c03445618d9615822aec6cb0ab915663658558848b016c122408f80ee023a130c07b04c1069603c81a4834f01e40d3408b80ee022a222c07d0889101602e84048493016c124424d80b60932123c05b048d092e02d824a82b301640ac415580b205520abc05902ad054e02c8152888701f4221444780fa111a046c0770119024603b80908fdf12cc8bf43098d360c22276c69909d913ae34c84ea84c701ec131444980fa112236dc6c90db50d7e366835e8abf1b2c2af455b8d96156a1b3c6cd06cd0d96366836486c71b341b143618d9a0d82274c69909d11b7636486dc8dc31b2437047eb901620023f3c80b0fcd1f1640587c48f43202c3d047e39032205a3d6c8190f591ca640c87288edf200c3b7471190061c42382c8110e091e9640887ea8f2320443d2478f8f221e3a3bfc7910efd1da63c887688e631e4439847e18fc61f823e8c7e30fa11f1e3f187c68f7b1f8c3de47b18fc61ec2397c7e30e5d1fa63fd87e88f5f1fec3d747a38ff61e8a346c8250d191f9641287e48f131e243f947d78fae1fc23b9c7d70ee51d063eb87408fab1fbc3ea47718fde1dc239cc7ef0e711cfe409873e8daf208436b481d903e1b5a40bc8170dad1ffe40e86d68d1b1ffc346528581c6015c94252cb80b64baa929c10300b2494a94ec06325394aa636592a88dbf1b2436f51e5810647928d0c0652341115e0428456814701fc051409f80fe027a8c9c0632325094e031825284b7018c12d425780c6095a12ac06304a90966031825884e7020c1395199810646620b0c06102c1059e030816682d301840b4407380be01ca04ec07f0139026e03f809a814301fc050416580c205920b1c06102c54636040918c836702040d941b1810206c20dbc081036d102e032840a881b019420651bf87ce46fa8c1c06323054a1694280688eaf1fec3ab52c7853a03a41e382c4a5434a8410652ab83d2016c19292aa8813007c0168408881f019420747878fae1e1a91cc0e525951d1e153805b03d24b1c3a392388e970c7c3a54783854e07a41ae923907461d1e3a388030f052eee2c88bba8f531e243d451d5808e4752981c0ff02da054a980c047235d4bfe1838af8a5fb129c97052fb82b6045a3a8c75104c51c2e0778043235902e638580b8a5f3)) (q (ReplayFast.packedGroup 6 0x70c0de8ec8a80f032405d84cea7674ecc40d5405a7aa13a2a01cf6903863b02a00c1bd037e3a2a9ffc1c11dc54ff615a822504a94fee9208152a7f30abc9f853f7809e027a9fac67f0d0e142a114c2290d294fce03d82990e194fc610f8254a7df16a405f84cca5cf12241ef840525ce11229f6c48d07be177c20253e382062e7a956c07d09161c12931c2a703e21c22117c217045d497e92f85af0b6a41fa92fd13f0b6641f2669c0f1050e027a665c1f506da06c2663c6a70db932f6252840c99770ab41428cb3844209ca411c8231009326e5d280d701020dda620c45d08b63a325f0c6eb10192f7e94b855a97bb10cc2148ffe97b701440a4408ba55a022a5e3c7e110392e9604182b701ad2e8e07f81031cfd2e8608983b6973f016492f4a9380aa00c2546c6b70d290256168809505212a2e06a80c325e60952539c6550595298e0f9810d02d1294e24e93e29467078493181568fd70db48f242e381e2027a16dc2e301820b6a2eec3a505ea0dc2021c6910d6a294c18785dd07020df41bf804314661fac53593f7170d28ce1be838106f61a441878a8b14c1010e35a8a530d220c3c2ee837b07020df41bf8a3300862fc45308bc90b220e5c36f8827105a1edc3e587e10b0616142bc8bef17da2a4c5f9404386fe0df41c08a6300862922531c38106fa4fdc5174a3397f62e349fb8a728fd715140cb83d30da70f5c0fc86d185620ef22eec5dd14a61ad4368838b07121b4c526804387a60f5c15883bd017e07d40fc81db03261614021809e8da71b441c585dd14a61ad49fb8a328da3294c348830f15cd17765298691061e1ad454685dd070e0e0c52f8bdf178e0e543688be30b221b7c413882d0f6e1f2c3f085830b0a15e45ee8bdb15262f82368c69114a60c3c2ee8383070e15fc52f45dd8d22294c1878a8d17b217745318c9e8bbb0e2c54486b518820b9c64d86b3174a1a742c885dd0db6209c41687b70f961f845cf45dd9936164436986d10d3a18ac30d84410b0615e464c8c9d09aa145c8c087cd0f8a17743f54b9f8b0616142bc8c99192e3274549c4d50a2e13a48c0845b0b6d298e3488a53061e298c5ec4a67a31e1b6a531c38b0afe2a22529ca5314c6299c54681190d6a2a4c5ef8bc717b20e541c38a5f026a2f742bf8c4317c52a4e5298a6314ce2a3454981190d6a1b4c368869d07160e0c5448c41193604d41738c9909aa15e42bf8c9d193e162c54885170f6a463c3e0868d0db617762ee850a951b32941c18bea94cf298c5298a9302321ad4359869d14ce04d41e983d7071e0b0415883bd017e034c2bf8cbb081a2a341698b9f17422e8c9f68beb07122ea25d1cbe307122e8a5d0cba107122f7a5cfcbdd07122e7a546c4cf197a2a343048cb2997b32f46658cd3096a1824201914e9977299c1e986b507ae0ac41de81f9017e04c435f91ad033532ce36a8a8d0c5a4fba546ccbb19664fb46634a6794c6299c1c58a3294cf298c52981190d6a2fac5ef8a5f071a2e045338bdd27da2f8c1e983d705620b4416983bd01a607f45468be78a8a1b1a546c6bf0b8e15f42654a6794a6298c2a186c70af62f7c5f58be30b2215d42c085a117b62f8c30a8be7098e12cc28f916494c7294c35a86d50d3a0e041be8a8d026a150c5398a6714ba1b1c1cb86050af629ac2c886df104e1f2c2ba858114d2298c8c084410c3618543158a6f1fab12cc8f14a8d94a62a341bf837d0702046435a8fd5149229cc5338a5d14ca0e5c6218a6b0a8a0f4c1eb82b105a20ef40fc934703353f565298a8d02320f4c2bf837d071e2bbc5798fd515d94fbe91586dc9fab310c57d4a8d86fa0e041bd81190d6a2f245308bfb17e20e5c09a8bef18862a2e2bf8bf494a71a443c5830d14a62a2c1bd838106fe08ec5274a8b94660e1c1c6823b1739294e348830d02760464529838d07022a2c5468fd517522e849f6d29918853f5634893e699430c747ea4a9189aa145c2754a8d84762e7a545ca5307020e34348830d0d6a08ec5d185450d8e0f4c1eb82b1077a02fc0fe92bd0b8d294e348830d02761e2c08c86b507a60f5c1c782b1077a07f40fc93ef15160dfc5298ca1071e28e41bf8c4327d92a2e5468a971516310c54853ef8a8a4fcc2e34c4389aa310a906c4d50a2e164490684ea94a708ec52953ed8476296a650c23b14a92a4e35a86b30d222a4c1c0837f19421e2c186823b14ad333e28b8cbf8b221b7c65cc5b919631f844164ca186fa0e0408c8c39183e29b45e98135072e304c26a857f185e310e28b86df09d61ee44144a938d6632c45f2838b07062a4c6218ca099631acc9fa813b1961310e62186b31972333c08c869d026a0f4c658838f09aa13ac3da918f197e47fa621c6b327da4fbc5f28cc5071615fc5494ba5974a4fc46584ba58d6a310c9fa8be507160e241c18a93174a32841a089e327ef0f4c1eb82b105a20ef40fa81f903b6064c04b91aca7eb1a4418793ed1972135435a8c43199e046427587b5231e32fc3f9838f072a0f4c6504cbf9972333c2cb8591197e15cc66253ed8d224fd4549878b13c64fb4658813f27e14fd6348838d27ce2e929f9c6e503354fbe65c851719624fc409d813527dd4fc69f5858327df2f941c58a92a7db147465c53eb8d220c3a9f4c6b52749053608381b0828f053400c8146a7cf08ec18653e5856e) (q (ReplayFast.packedGroup 6 0x4d96349833a82fb05f401b9364a563011c958550585de0dcaa81c16726660672a80c0f301414b1e13b92c6a9ff085c12254fd894e07f42d3546184365182a65c05102954ffe1c5838d171540c6a6593ff206137964918e0502e237ca0c1c6ad0d461aa46cf417b924605ec0c18de4a9f703e42e354f98d6e102aa50c6b70bf5204ea508812a96303d417047f1a94239c43f88e76a94352c4a5054f78246310a045c03501154a860ba8103037e0374950537381de4dcaa7ac045020a062c0a254f38d3e464436d54f187c24682a77c377077953b62f49354a9d70a9c18d92288117036c04580688adf04542b783b6a9d306140718068a54307841e292a126dd539e24f856d0b4d5396226861aa9c707e41dd54e184da0a3aa6fc2af04a9253628e85230a52355a4a0c01d080d24ee4a689410a4224ea4a6c52d0a362532a3bc5df28ed530603094c1082e10747fe54dd882239baa6dc4d709d153663db87db0b794f3640384d7279951f610b947c978f2f1c2de54d78b86154c2d154d58ada06caa69c1e101d22e7aa68c2410ba1533e0e1938381ba4e0aa66c4e30d29532e0e181bd1d9553260f7850902a9531e01180150aee13dc1ff54c58386037404654ad804600542bd94aca987386470e84111c355306030805f1bfe52fe2088e02a97b007c00a814b0a82050a374c325100512ee37484baa97718b41ca8cc6a973039414d8705173e1bc40018068a96f107c2158e50a96b52d48968437226152d6216842f22a952ce20b842308424502a58c421083a108c8b354af843648ea937c2a124dd52b62be83fea95739942098e58a95305dc0f08210a94f06b4a3d54a5a7ea1782a51d079083a41eaa50d4a1086610d48aa54a1a29610dc8a7549f900e52763db84ec8f331e643cb91c90e1200240aa549b8f4e1d1296fc2a725bd526601a9232a92f0034202502ba92e40ac0e08edca92f070c0de8ec4a92b1c4c0a953e38d3e1b6a6f4c44f0c35379e0f393e29bb337646f48dd3037e379a6ecd4951bb207047055495838606f46eb5203a40613b28b6ca9111df04640c946af8d5e45b44779486a92713549094ded80ca37b420e84291f3137b6032805f1bde10446f64f4f80c2017c7a7516d8d5e45b444a548780ca017c73d9159086a398a73dc41d083639eaa40c11f09d945b630a84b5113d436626a84e8a19b1ad4a45483d819e02f441e50c780ca018402f8e751c0e141473146af8d5e1b0c47786b30d6a224443e889908064022477c0cf019616a2426c17b1bed1abe35788ef10993d3e4918f4f02fe404e0ba8de49e9f0184491805f12d337dc0b88de8924706140c081791e9d23ee126871902b123be06780cb0b4e033c05e948711ed213647786af019e02f4426858109912136030805f109923be357816b0a91213680981791cdd1abe357884d0196033c2d486150baa033c06680bd00ca018c2678649219a45342ef916c909b5204357483d8c2a133a357c83d0a861454a4891f70d5e23bc47d46afa3ee524406580cf0b521454066806300c2402442683bb1fe6248c357840312d1248e491839512ed213606580cf0b52402428a86c10d6621341e949698196033c2d4806312b225344a885b70fb2463c36d85df0bae4362426c38f12d2100c4ac884d129925a64bb884d12d14026032806300c2402418f90c6909b1a74420d26d23fd20f628a884d10a6524441e884107a60e3ca494841907a2134429851510820e54a49c7f324db49b441654918d6a1b02a41d48323cd219614282d890672194419548f84761742a46c87d106e0d0443b548b80c60184176833a91ef018402f88f71c0605d470e48f7830a05e47e248ef91ee23c4a4288eea91301940318600a90f15dc264548589aa484c2db94838f821f62a40c611113151fe00d8252a6ef078c9bb547d853648ea3a5c1790e9551ee17a8372a8f3085ca3bc2a9048d51d60a48583028551ce0248070a8e300740118029005e462c27f546f8be24fc2971c2bb25c511d623a946d87c6115a923c1e3078a491aa35d21f04a551a61e182caa6b74d6c04d54678aae069a96ac1f105564b52a32c1e702060562a31c1ed01fe05c49b7546185420932a2fc34b15f121163be87d10ab520ce4198845024620ea432d45f10b2047c432545f823a046c467545d80c6095401380d6935f26bc04489828f931f240e7545b8d3e1af2a2ac38d28a951662e685cb00aa4f6aa2bc2670c395156314808928a71ffc3d7846ca8a30bcc0978310a89f16342ac525da4ba1fbaa26c0990521512e02780a2a8930f44160865ea88f01fc041944584760a4aa21c5430d8551063da87c10a1950e62c59438a87f0c7c85c543d823a508aa1dd0bd063e3ff2994c4b10cb911862308ead08b63a9a230c45d08c23ff285ac1df26513fce7f9831f216950e60a88fc9030a381aa1bc4b324e550d616e83d6a8672f1c2dc5431a31e1b72a17c62b0db950b631f8670a85701fc04182d3052150a67ba81bf1d05509e36b873103a1509626b84eaa847135428e84eaa8431da43df541f8c2a1b12a0ec7ff0dd61972a0dd19b0db9500e3ff86eb0cc15006a009402a833031406383bd07a55006a008f7b03823b62a01d403204d505e1899415a6020f5aa09c58d0ab550468229071037e3c72a07c08501061882a06c6ed09d5502e0c681daa813) (ReplayFast.packedGroup 6 0xd1c57442fb85f60dc2b2cc52b1911595e1a18b02acab0d0c58456538a6e339ab28cd8109ae355ab27d64d186614ac60b564d8a6e14c4608564b961e0cfc5995649869a0d0c57f564782f63792b22c34d1335590e511852b141158de02f8061033558d6b1b852b0a6e58d2b20c60d135158fe8b390990b6645c2b1ed10306e158eeb1b852b0a6e2536504894d1a8958deb1d85312c6d58ee69f85251aad58e620385feac6f14646b656358a3e3512647c69f0d4a1a84647563382c60cd2601c4c7183a300c6188bd1138e30bc0a884b108064012a1cd2a90b164ee24e5cc211856272ca1c8bd4ac630bbc09f830eac5f14e428f89c2985b58b4616858b184958b62c8858d18352e365fd8385171958ae5748385159558a6259960cac4f0ab4b12c0f105b9588e3068af6ac43298c0c9561f86e60dd40419102ac3b02040418374ac3714f42928a0eac33586488d85b520e558662d885af20dd585e83891190b664482881c2fb05fa00c20bece75212e05f48815615854e4d5ab09c99b06822bfa8c3c4b5230d57ae1c195eaac230d0c481560f8a861b1ab06c58b27724602b05c38307122eca38bc0590e2d582625785370b6d581e2c886a92511581630891b8ac07184436256018b22148493693e299df164467755ff874a544aa87d50f0cb933c62cb8cf0abfb18042fec5fd2bf7129420355f98b221484a7955f78a6e1834a9d55cd8d965732234c4b3011211a2afac591243957ce1d283d2abe30814a194a67902a1a9c316859114cd57be3e287cca27344e48a684171cdd57b62c6920a839b08140e64baf87122ebaaf5c389175957a61ca86deabcf0e2452c55e5809603c404d55e38b2e16346b64bf797ee0e145c455e1970e0e145fa55df895e16da94dc6972535107e218842b083e44aaaeec60f0b95576e67180891765576617a86b50d2947768ee945aabaf135cad6c4d51acd2986ad68a49070a2982aeac38307160e2452755d383ae0a4aadfc6db2b7e16daae8cbfb06a2273aae7c6a70db5573626b9404ab97142474b547da8fa3a12ae4c5910db54ad695a8676aab71f843e387bd0d5213542c8955aab8f0bd4ae2c6b70675501634c9404ab8747a41eb55c18412080c4e355bf895218ac33755bd895218ac33955bb809a028aadcc6910d8156de26a84eaab6b0fac34a55b38c2a19baa68c02f003a5342ad8c0f905b156be302942f0cdd56b61c683871705465e17a83a506e51ec6044919688d7022440e87b108d553461f194d0ab570ffc2e855a9809a0272ad3c34d164d56961a68b6eab4728d4522834d145d5366a6c84ecab43183c2e65555892a5552acfc3a507a156760438294a7ab4f54276559b895e2f1aaccc2f51519565e2c89432ab2b0bd41d88370ab230ddc1b881f503653b1603b80791d9e3b14ab4807900ee564444d559382464edaac8d3fd0bbe3aeaaa7c209212d54ae35485972415249e06983ba89a316e426886bc91d354acaa78927068623a2ac7c2b72b1b07d41dc53b98f964ee2ac5c38306fa328aac4c34d1669561e01583b6945734241a58a2aab0b1aac1ca86dcab07552c27455818a621af2abfd1f5271155f630686bc8c0f18b430387faaaf70ce4abcc1f3021a06caabbc38b07062a8aabaca71070e2fe2ab4c6112ad155ce30885caaae312d45e3556f8c2247daab6c6a70c5a1b6aab5c0f905c155a635985faaacf2cc419f8b0caacb0cfc5885563854e1d2aab0c58d0b2234f2aafc3a907a1557626b944ea3df135ca27852d23de516aaadc4e90a16204e20885b68fe3204c3f851f389ae4e248f984e8aaaf165c6b44d9f9b1e367caab8d7aaab3041419d55578806162c8a95555894219caaa9c52d09d9540ea81819aa7230df49c8555185a20a52aa7c34d067e2402aa6c1231521552e3de880f28b5552628b812304125364548554787f6551611e85d0aa871a5c34c8c16aa8318b46634a3380b228caa9fc5db29e554f614283ceaa771b243f1880728b554a6a948bd907022982a9cc34f13312996532838b07062a62532ca65070e2fbaa9bd1ad0325260610589809ef33de41e18f7aaa6b048c1048f82aa670cd435c5531a54a1b72a97cf831f5616cc7d8539b86fa1b349cd552d86fa0e2c1c18a88a84f1a641c58123284d549e2c894f29f0b1454a9385af0b6a497c2738f84aa4f549c89c85b120f554ae46388df068e22faa94c38706f6297aa93c4e71f5a16c47c0536d81ba4db2a92c1fb02d11d460f48750a8d30a74a344a7381da29ca931c05b24c54fbe24c93eea39707bc8e5537f85464dfa91cc29b247152d607b91d0a39b03948e6521987024862a59d4b32969519e0f59466a8bf0d44a2f422f807208ba95ec0f925794de601e9378a6df07b49b753d189b24f429c7c625271d097e151825e904b03a441255238912208240cc2a51031205e02e8816a9cf07dca7354d583ee5352a62c03d29894b8e0fc92e2aa430e543f9481180b22042037c0f500dd547e1be951e8ad707dc2b55199856a4662a8fc07900f64e42a8ec4a32629546e25985b6aa331b243ff55178d921b2c4b3551585820f52a89c2f5066d544608f9422aa1f1ec43fe550d855e0962a85c21f04ad542618f94feaa0f115c31052d7863e05e407f803725ae054c05980a70e87092c3a18068a5af00dc38d91c9247a1bdc12580a925ad)))) (q (q (ReplayFast.packedGroup 6 0x118c1ca8bca82f71884250817b0b960f8c3b149c5adea592a3b1c5850af2115a1e0c69b18a2327c67f8cdd0d560e5c1be8625241505ee0bd828f0cd25b9a0bdc6050afe188425084410c56565411d82350b9205ecab995dd0c8e17ac2f385790b06161422b802d07d61a5417f89c5184656542c2862108820f041dc80bf05c20a44043962887831a6caca823b0b0a18842bc8457005a08d41f5869505fe0b942638583045a1104b1495a5066a021c14882e1017e0edc0ed811917b60634b1a96f12c2e2df45bc84cd07821d8c18449c58c562712611d4fd0b4e07ec19a49c5ac9e131c2a396eb138a308c670d4f303ff30b4579417b8b9208d411d86050afe188425080850c5656540bd864904aa185433386690b0a0a442bc858303ae0764049870b08ae008c06b81ff269a151cb1a81951f0a3794a2689aa83ff07fc0fd83352c9528ae6708cfb2cf633aa0ffc1ff2c9605742a396351f0a5694b0b944d145613341c98b20a89b0d3cb224f8595e65b6461694f315f5349e2c68cd79a9e30c469344cd99c230c4675417b8afe1884250862b0182034432182b3057a0afc2bc8291010e513426685c90c0a1884220959508ae169c01683eb02f60cd40a7858303b233e466b8ce92a1e2d1459d8b15096a16341c9911a99d32dec5b28b410b1a3e1266bcce92a1e335c6714ce99a0e33a466f4cf999f22dc2b14d6292b4a5bcc1a68b792a1e2d0ab79cb312a1e2c92ad2d5a5165958a611d8af32312543c5754f8596ca59ec5a74cf996962d845ab84d70b2e1464b664cd799ae336c25a84d71f0a4ee2674cce9139633e2a87c4b30c4a543c9d7475184361d42aaec3932a81344625896f2986312bcb144bf5985630c460a89cb180d2fb65fa8bf317da2fbc4e5c58d2cf5271661a8c0b183230b4b3d47638d921d8c3b491f10dae18946978d272aba34420bdc5c9047a08d411d82ff0d2a592c35f91ad02d2160c0ec819b02f62714b098af30b1a272c25a962f22c947be64f8c9d193247bc6524dc39b864f7ab7ac06101960ee419a56ef99ea338468484b10d525bbab79c62527bd5bbe67096ef19f55bc61a695a7166a2cc45898b251652146c364869f06fa189494d56ef8b2e18948f156ed8d4235d2b73c293051e024cb70c2b305c1596eb118af8ac975924b2555958af21614b70826d0c3a188425084572cb60f8c1f585d10b9608ecaca96e70c2a592ab75cc27180230ac60784b52c530fc42959136984730246118c3b2c5230cab73c26d0c3a1884250858508ae0fac1f185cb2b2a174411d80232cb65b8404296e72ae6592ab5ac3952d695b9e324930f01825b9c1ba49c5833a33946f29613139d05ee0ce817b1bca584c4e2417b82f6285c7c28a02ac97592c57c565badc209b430e86210942115c1f183eb0ba2172c11d96492b2b008c13682f52b2a2a341b883af261e326c334809305215926b24965aadd30e543fd56e78352075c06b82b305215b862bc85852dc15b8e6c08d671a4e363c6c585910d523f563128fd4adc309b4310861d09425b84042845700464cf41ba81a901ae0b341e755279a4234a4a938d14a67b0e9c99e56e181260b441484ce599ca14cc28c8a1499cb351c2938a0a93db27b4299851913d127b6672852713cd14d64f68cea8a5314a428d85290a6a27a2294cce50a52279a500d6e30a665b824f6ccf50a3a27b229ec5310a7a2802b72c52519c95b8e6a2852714115b8628c8a12adbf3ff46ff841d1ff15b761a089aaadb71a7c3518d789ae71a9c6b956d997f2517c4e656d7818202fc1dd56d5945630fab69c6910d855b461f0840aab5f1a7c40388272b5e1af2b67c2b107755b3635496c30db531ee35486ab18f557be26c95ee97bf1aa42cb84d917be1b6ab65c0c30b555b262a286c2a3370e548cd95408983135c26c8d44897b130425e80d6ad8f0d4446356c58f6a13aab61d2950a19156e345855aad83053c19a56bf882a142ab5ecb2b068e2c1ab5dcb27068e2c0ab05cafb06862c425c6d60b17195ae61b683d2ad6f05fc2dc56b58b1a504c94b87f28f231e4437d56b38f8220120b7c20b1c3e05bc7e355ef8d6257bab58c6ab0d6235baaf7c1512bdd5abe20085faabdf57bc2ad5431a8621fd2b56c38f2bd55aae1a08a24abd71aa426c859717be47faaf0d5eb2bc15aa62cb93d1252e5482b53cc730682283265cccb923fd5a965dd83892c595a8e2598bc6ad4316342c88d64977716345dd569f8d521aac5e7569d8b1a16445064cef8b1a33bab09d61306960cfc4cc55efabde1432981c06526055a6e01784e2ad330fa420756978a2a13aab4ac3f1226e44d422e8f24ad270cfc5965669acd2172ab48c6b10a195a3e06185a8ad1b034c2645675acea16daa41d4830b6d05b60b685b8a8070b0c1c29402ab7f1f6c41395bead170b0c595568983aa0c3ab43c3c524155a1628c8533141d5a0e28f853914015a0609e823f06214eee29593bb23b559fe904967d8a921b1ab3dc3f1095e14acb3cd20529b556fe35485912b7d59de2c8956caceb1f843fe567387e250129f2c37727ca0dcab38c4b1167959be1618b2cacdb027c07883d6acd70fc48ed566980aa09029dcc58d2772513ab33c3f12b99599600d802f07fd598e3409404a827135ca0956618c162d32b2fc3f11a6159761fa85d0ac8714ccb21565b95ca) (ReplayFast.packedGroup 6 0x172c2e6823b051209542a38be300aa0ffc1f083d9197647641f7864b037611144f78677099202fc1db81db186632b41e04c339866329a1e0c3c11a0132b608c8b5109da1ed48c78bdb198d329e3058b2e98670d343058af493df2df40d5834d15f5111686a8f47220a45548b1805b053601dc06f8489088a11748b384c9017e4ec484c927b03c6448a266c16f0c7e05ec30c825d2b2a06ec13a86050cce19a42bf8d9313de0a5411d85c9099a2f8e376964f069a593c5a8852b2b49133666e8be30c5630cc2668be30c5653cc5f18bed19de5692619cca71b0e0e4c1bd8cc7104e1ddc98c8c09186630c460b4ca78ff60e4c65344cd899a3402653d4f3195a5a54a93858d194d3376792913721ea44d406f845d090211141ec83df26aa44b25f1cd051e4a44dc89a81ab08ba43ba4f7c57f0c0a0a2438581d913de0c4c3159635033a33845f18cdc93df0c4c4f74d9f9b3e366a4f7c19d13dd4d360ae81949b2715fc2a34d87a69a32d2663c6e1198e361c2c68d92a69b0fc46554d05a52643bc68283f11ac14a4e67183f119d9457e0c881daa1df302c1a68d3a97c753cc3fd834d185a0e4c5f14d4982660c4a657c693066d27be4f78caf2da927be4f78d09069e2fea657c34d2ba132761c9837b2a620d8a637c69b273528aeb2c8c6e8ddb1bb4675852b1a011bb62989652878332bc51541ab9a12340c6768cfd279a486a0b7c17b04d6099c3159595035617442e685850782184432482550186034c25384a505c24ec414a80970dda15e4385857f238607640b74c03ac2e2f6e1e183c520c905be1fb80d30c2206ec5ed8d4902c20c4c0b7435f87260dec1af416f87de0bfc96086bf02de584c64e8c2d180535266a492c106260bfa6a4c6bf02d206625edc3f707de2f6a67cd62d15e52fd64d6834b15f5285e69f85971a91283eb4e8a170b2e283a0bec52b2d0505be2638ce516e254bcb0b8bf502de05f450eca1d0b1628525edc33517b6053c64e8cf920cf16442c68b54993b3274625cc4b07860f2c8394c4ba1de0f1483343c1835616142e886ed07811e4635c86948ddb160c8ec43c1878206ac2e686050ba20fbc31595950f220464b258133027e311c37689ec878315e40bd81ab0b9a16142e8826b0106312c1e04ce19666517c4d54cd9a8be265a625c2f90032007c30b91d923162a324f6cb33161e0d144d546ed993227b43fd945b0dda312a64cc351192f0d1c4cc4c4b89da32641cb8c4a988f2df462383491359311e62c835113c10f060d585d10f22014c2e6817b0106099c13586170bce17ac32286050c565654b7a803107ea0fdc96082ed029215fc7c2826703b20a5417080bf2762169c19a818d2c6a33841e096e32bc6425c1e2912093cb0e541c98c468f2306ac2e6817b0106099c13585d10c2e179c2f5860504ba18acaca8c970132025c385879124225bd42bf803107ee4b0417285791f0a3374a2f85472c6a06746708a2313ca5b64b4e837d19b133867c296f119c133765f695a519de33745154f8596fa3416ac48afa999332d46608cab2cf6332266cc39306be4a943704caf99f616346804cad995a165c6574c9f86f60d9264bc267052a0b8405f81db18f715e41db479183560c4cb2543c1adde34120d5c17b04d6099caca823b05120f043c8956f2b2a05ec133826b04760a241e087910c92095406993b1138a06ac0938bf1ac262b945748345132d271635a89c4835705ec14481db02f6099c32480c3078215fc11e862b033e06ac086858317e254dcb094791ac961e44324825501a64ec419a8105021a076a084c10902161a525f9c69f18f52fc611d8afb17e22b945768af12d6a2bca5f8cbf117be2fca4e5c6110d6618024e2c2f9066d1e4617c8a8d022a042c0ed43c182f6565411e823b0c3209ac1338083078227144e580310f2252224e5d59502f6020c133826b0c320f044e285cb0476325c2fa86c1193e56540bd808304ce18641e0826b138a172c1fa83f719b215fcad2857919d22d445a18b7d13962d9a674c34d0c1a2cc266cc23b2cb5327eaca817b0106099c30c823b078209ac4e285cb192e17d43608c9e993b2cb464e8ce897b72dc45af8b69168a2f6c5a94c9f82f61864aca8cbb0512020c133826b078227142e583e107ea0f9464f823b192e17d4a3592c106560c9c1fb857919b133c65a8851916b93376ad3853129e5336666c857f0b4133662bf85472c6a448c882915522e2459c8b18f4720360f0c22e850919b1325e1f086010f231acc35b964a888b11143c88090938b08f411d85c90c2217ac2f385e9192e27140184c9f8afe131a64bc3ed0d26592c19b92930771308e1db81da878305ec1449595047a186413582670c56192412a80c301a6126c25391c3094a4ec41e085cb07de0fdc8d6857f184652442a387f0984715fc11d8463192e559c64e833f16122c146118b02993b2ca45968c23164d325e11d8af323122bbc5768c23896a4eea231cafb2aca2cd21e0c0d3047617241f685850d1e1a4c26d84df0afe0cdc302816908c6308c1e08c97067e2c1c5808b0517b62c0a64bc33f16110f061e08cef192e32741cb8ff2993b3124625967b189d325e64e8c972cf632621e0cb6119e20f02611cb712aca2fd667b8ce319fa33b45edc58b2cf5118e57d8af32d3e2fb45fa8c2d096a3cfc8af911b23c6)) (q (ReplayFast.packedGroup 6 0x311e62387fb13d9300e26095550b0a15e429a966d27ee09bc30d89ef0cce4e142bf858300462f8c2c285830afe17441f78579098255549fb861b13de199c957966d0b42181431580230a6a3e146c98cf918060e3c1b687fb03b6151c6564c038a8e300aa16c1f302c54e169c2942d00a206a40ed49ef8b9a27bcb44c0550b9550b6b368083270a005402380fb01ad4abe307942ca32314c4b304d9f81a24aba5d4c37b175113062c284c10b065bdc01185850af25bfa260c0230afe16142c185792dfe4c04b8285512d120e3c15882d9017602f406196d701f25c0c17a9385240e45ac0ea83770982186c31f8669197a1fc2505c4ed2cc113062bf85832c6a154401185850af246a4a2c83e30c320fac302860f0d2a1a7450584c103560d446cf44c18afe160cb1a85510af213048c896ca941758d42a896f90d7a20148c796cb14162892b44c0230af21614b7f9701055a0b640619703256e0bbcb449504ae0b008c2bc85852dfe5c1415882d901865b5cb81921527095c1601185790b0a5bfcb8082ad05b2030cb819209256d5c0e00e805508ae172c334861aae034e4cb3656ff8ba21734334861b0c3a0f8c15684572dfb030c16c40238b06008ab74d6b52aaa4fda111c2232cd1555632095550c35008e9d380230b0a5ba4b7b83d6adf707cc0868160adf315445118a09186227f2b7bccbb2d6a18743349458ad7307d41db5385a56e59b264dc02b2709008e9d385852dd25ae417780230c3618fc90381d507ae465c33493c10f21008e2c28579240e04b41e983d7074e0ea416b8c9b0046033c22b4c9b810a0bbc8cf845119355ae62c285792dd214d4b3692b700a25ae40ed56f587c600c2b79c3e32aaa115ab33d66715f55ba629a93192dd2471461156f187c61742611c5850af25bbc2e883e323b256ac22b813d18455ba62c285790a6a4c641e983d72de25ba4b77d6ef0c355bc62c285792cda17442e6836d0cd2186c0ed94d100a656aa611c0d318455bbea9396eb803600bcad556e9a9a259b4ad5845700360354139566d8c3a188432093f7a9a2115a98cc2d30529282e5058c3113fd14d629a93190b0a4e9c1eb80f127ee1742b33c34f13594c6629a804d0b0a4e9cb364d7386fa4c6266bc3eb08ad14d62c18534989f0cec19b81f902c514d6627853505de076418744c18c3611042c283c11ae62efc6b388270f96335c260944e9acf47fc36f95e31acd2efe5df83852ccd5b56402918f2d97485c96ed2dd06a2283ab33cd2f1aae36043149666a3af18a459e4535989e14d4aca85d1009a09040eb91d6989f15fc6275683817e5b2aaa1c69b2a8535ce0c18d72989f313cb4185350ba20134b5a85790b0a5b52b73c2bb04a95b8ea268ae89bcf14246f356d999aa0e4464a56d5813e030c22b56b58c3618841109526989f15e462756b388aa186ab4fc3472ca314c458151ef9b3e33261a889ac989f00bcb41801d0a6a174412085cb0c0a5774664809f018202fc06180f12a6209cc2d3861d0c4218ac22081d9242258d45decbbd03560f048f794f30ff60e5c6274bbd98965a74364969f177a0e145b3858d1aae34bc31483f12ca25012b4fd6e909995a765be9293868e2c42664c02f089a5912628ccc907264482627cc4f0b1a31420d5d2930355390672090f3082e43daad6c4151cc1353e26095ad1a9d5a0e29a85d125730a240bd4d9f8b42367a6c9cf8519f20f04ad38b2b164a4b74b3d45358b0614d266ec63f0c3514d629a969d19ba0bbc95c8d92aba318a45a252b98b9207641884cdd8a6a15fcb4e93dd0c42013c38592b913de18142c2857903ae0ffcb4f92c106e61a742a3838f2d0658d466e8cf92ba23382b4fc2f52c95517e33b945f0ce15a76aca8534ad0707640ce565b96a214ac5b7565996de12bc5a152dd99de2cb26c9d2dd1b2532961bf8385194945ae8cf950f22d5594e35b8ca3a8a21a524f2c9e51945364e33b92b52565337666e8d92a7372c44591839116694b269cd92c915fd5916a93861aac8730b4625561b8a6e586ab16d45b100e1edcad384e909aa43be8778b28ab4f569c5765629a1da427413b90deaba31af4402918f0dbe47fc8778ceeab4b0cecac4c1110d2955965b394db16a154de5a994db16d154c606080bf077145ae096830ea2b3456473d916aaa5f2b2c1a68ad0aa4f1884321827293df188495b85cc8a6b27bc29a550f85e20bcc018545185ee5142a7ec063019a5bd296ec04f25b952e60fd819a92e3056c0ca45358a6a186c31086430b0a25c2a44d6b324252ef65df858d177925c6139802f009e25c20bdc17b0c39517e24d84c8a8a30be401853cd893213229cdc395072e2c4a8b1c2bd04a944d602d94b8a1df0d345774ca399460e5c62b50d5895e16f26c9cf8526a6311a6c3c5911acd285eab08a16929b590c4a6436387260dec8ff92a506c53416a28831105e200c267cd5a515e530b62c68591185a0d346b34cdd9a923e1229ac0990a6a186c4f7c58327b925c62c183fe8a6b15e40b7452992e225942c58958888b14a429a416f82de15fc320817b2b2a11149ec86150b0608ec65d85cb0cee0fbc25484c9017e4ec42d3949108c627bc5968b2727762ca2663c4d90b2e484a4f7cc4b099a0cfc67c44cd960e163458444458b0605bc2bf86410c7e05ec30c826b04ce18acaca8275099a) (q (ReplayFast.packedGroup 6 0x395a45fc97b2e02310a42cc53b112914a6b89852890932254357853b8b2222b2294c8591129092606780cb0b5224ec44a806100be09240cc85290a76212442cc85110a75c2435748498a46379229dc6c312ad14a6030805f033214a4424853b1bc914a6030805f0332019403185211bca214cb8490c722a6434c80c8f5b2a224b5a283c62524b90926124895911c6033c06585a9112a018429490c70a0e58dc4294529912a58dcb84834f068225ec90789028493007c00a82492c6e0522124c5750a521abc12488d312ae018402f834f03362122124c5750a521abc06780cb0b522254030805f218e0924a4385078a4605e480c4249a18e1aa444a80cb00ca018c030801f002a14848a990d32032544428394c710b206ec0a181b302d64144929871b247a4c7c12480a9000a4a4242cc8590d522254290806321a6018480c806522a6141ca6390c7117e05cc0f0834d2546000c94248bf912a148484b4859a18e1aa4357889500c6018446f88d70a4213648699019298e22fc4618859026a54fa461c8d7112a032c00f81bb036641440d088c3232e553c4635487833621424bbc34f2d8d25b630e825d27212596220861a92775c3c49d970710ee25b444889650686521a4b2c9652c22136435b89772912486aa43c0cf019616a444a887d0d3a5c441c788230c0a521c420570f912a14dc4b6493b92da1aecb8380cf019616a42ba857912765c3c00f801502965c4e030805f03255c46031806106695c3e00f8015029620cc2a58fb0ae1b0684954570b85d20df41b057078a5221dc4b686bb112a0d3cb8496370aea151ab81c4d50a1554fe0bc883aaa23177ca9f54c7ae02485c18f96c292db22544b688df11a61abc2c888e2a2db0c74857496d912a5c0ca63897b2e0e033c06585a91286255c4b6806500c60184b8590d32032454cb86882722da1edca888850ae1b1a748ff86db064a177c48086b712e95c2eb8194c70a8d45b6030805f104e1edc8b654c7912a1abcb8586bf129314a4a6385ca8a53225429485910b1a2522b85c6b51206032c02f83412a065c26429859110913fde032806300c23fdc7e785df1fd95c1e4bd859112ad5c0e453889500ca018c03086af0d6a1acc48183412e0625dc42989590806147c2a190c52e0b0c7c80357038b2216342ba8948920723c42c88902ae03018c0308fd7863a0c6c7eb56ff824613b2b7ec1930276151aa06d40d0d795be61698670abab1adca4549cb80ca018c4e5496d9276250c28b896caaef17dc8b15575aaee55d2539c29f14e54dfe0f4937ea4730c7c91c4a61abaa29829bcc0dd26f1330e3648cc2adef1ad4b64525b80b2496a9bac1e326e9492614d92488f3301643cc56f58dce51a2b78c7490dee01a40028246addf0b4416680d6addb014c8ec8144add308ec14a56e580a60ffab71c2f3061d5b6626b811d09d647e490c56d5841216e2b65c3ef0b95208e411945aad1b267c1a78aecaca316343f9555181265542b21c61d2332180aad6d4b31caa56b473b562da2e2454c2118e74ac43056c19d53858d1e1a4408b50a987ee172a6c9cd7b0a3235825edcbdb21da0f2c8384cadac42076a651c03d03c64e0a515c5f50d2914d6a2c93848357594451540238b0a14d40d5802304760a542e683130cd204fc656861a9847427461190a898a31adc8c58ca28047160c0114c2d84aa0cd22d3c2350b9905bea2c8cdc8047161461696cb004606ac29a82911f0a15e42bf8d9302de33e4aaa8673129a4ec42d39642985b5b2c0118f85035615e42bf8d932d1a33e45f1817b28b232ec30285d107de51b4069849f276258b42a38c2d18a15b2eaca81aaad3f014c0a44d8785f20eda6c0d5e31b0e3602b4ed6d91a115a5605e80cf0991060e0c196ec984f3044a6d8c26ad1b05bc30d4ce1868e21f266cccd919c151362c8927299b35b8ca268cd8a2d708fc8b5568185da2a32b36c643126a19caacdc37b1701561e29896e4aacb14dc579545f95da0fc45754cc38d961b3466153f78c7e18729c2d6b52ddd4b76ac38272a3df18a4acd4cad8ba2014c6564d67810a5bd2693c1fd06e532b6b7895aa988f0e4c1b04c238db2429a601c4990b512efe8df85fe977b182c5bb4a0b81aa5bf249ac2ad05661872376ccbb0c391306a2c861a87830ab413941ab926a282c11b86ed0982008c2bf85850b0615e429a9555255e5ad4b7994590c0a300c33396350c5616142bc91a9088215fc2c181ab177a48542d085512df2311c1e08bbf1a4e082c84b4bbd888216142bf85830af20ed44f68bbd0266539c0ed41ab8b0a160c2bc8c2303565a741a892151359308e2c2857f0b0615e4a7987fb0b120e3c5de921525b9300e339861d099203041394a0b926a1bb42c185351845253605f968c926b1bb426085850af25ba42c186ed098216142bc955527ee5bba376c4c1004615fc2c285830af214d4aaa92af18060bbcb4091c5240e1e2c038811903aa04b42a8837306ee0e3c9fe86ed076224d4254963502c6103419d869d188e253430286710b9618ac1f786dd104e1edc5059564988f58d42a891ef03552536b1a894d07822efc6b3882d0fc216dc2de820b141d2536b6a945a926b0e3caaa86770ce603ec30285c90c5618645d288ad2c6a1fec4a1969512691bb61c796d728be132430286730c56311c376969f1299) (ReplayFast.packedGroup 6 0x3a6abe9ce810b6607942088e8d26d23a2402480eb0e6601c4be8c16b2f9f0f2c10857cd831e3a52be5c1691cf95f2697980c3005e101aae5d1bb2b955ef624797bd1d2d5f1e20997a6858f09dc163547fa8fe46b2be2c4151d195f0e0ba8e8087bb0f749b38e8caf83016c387923b0f52004c22454af80f652babd1c1dd03ca5e8c74b5747849648a492880012e8d5efe20e8dd3008e0aa42ef841900e23a540c78e811cfa0f2c18f8a73239e092a99ac0e903ca4cd2bdec48909063a44749808510ed5eee0748e80af735ee474397bb24dd5ee60fe836d1d02078473e856503714cd632985d905365ee40059334af771d343c48636af730a6c02d97b78e1a1f5c31b4d439a862de2bdace972f67079474057b1a37e3a3a91cd2391cf95ebe73f97ad83be3a0299ac637266a091abd5d6111d0d5ea616583cb1d015e960fc81672f4a374c0c78e950832104c74997a7a44a3a32bd2c1f90842107474a8e932f471264bd0c5c30b515e7ea0786510ca63a4c74482b110155e762ef83db092210122f3c5e70d295e6e91285d0af3318a41c29452ad3b5a7472a841d226d5a7620884171cd9387e529862097b30c34908805102892c5ebcb837f070a2f62426cb5307262c5a0c4c1891c3e05e47e34189831221324f2c9e52d394a0e071928299d733ac551812317f15e5e1c1838906fa2e72bcac18502f23f02bc9c17302ad5e4625295770bee00bc207578f83c214140ab578d803a103abc5c0ff24b55e262498704af0f014c0a5534da69a3362bc2cb2f069a2bd28bfd3fd27f20a4a7f9c49322fd3f5e7eb8ff2af070ddc0fa8370955b2634556811f14d95dd6bc19774a76b135c9da8558af075e0c105820514695e0e5968203147d5dd64d2899b041225fa809c113036125a64b4977520255e0626c850aaeff1a6ca2a577d926a56e63218670a02712642d085a90aee25324b4c6c70b9616fcadc977c9247248c8098968aefb13dc2a455b98cde190433b97790a8a150c2d4971d0aee59942e68621050a5914adc8d26aef7109c8a557798a8a1682b8ec44f28b1158e23985632e395dde737842322995dd62e186c6aee70d3443d51b5996246d2bb8c4b30b7940c626a851b09d53dc68188f70aedf4f4ca0c5429a3ea157a812c08908d9407e76b81c120493d8ea148f629eeb3b4480f81c11ee95db60e08ed29eef40ac7bb576b8d8e06449f586c0aed315cc2d4534981764d22bb3c1bf041d4f4e041808127a51e5640b879528cd5d960ba8e1a85fb584430141af805a09b417e939f0c420ddc25081af08ad5d8e1fe9544aec309b4a70975f85265d76078809caeb708d49df5759a7fa1872babc38d0fc55d563019753a37e186aba8c28724e15d3e2d981e504215d36250930eae97112c30d52c5a58a0b2a0d6c1ad232d5d2613685dcabff298caff9370ae8f1bc4034447988f24e02512caaf023e29c250ec123147d283e5078a1d144948d60769234ae8b1aac36483970702506aba1c6032e860c9c34a422784a6089c1865743857651aa84fc109006138a67148421213d5d06178830cae7f08ec2e6573d894e127c30d4d2783ee349ab9dc0e501d203b470e573983ce077c6fb573781ce038c8315717ae2e4b0ab9ac58d27c5477e351858b23bd5b0e35496c323fd5cce26a86a90dbe164428b96c2ae6315cc2bf81b2ae5f43648f6c4d523d95cb631686a723c53aee0e181bd1d7532be3478caeae57087c19697298576094ab93c497081940a634c87e29d873b0c0e081bd1db53b0e76181c320513dde7bb8e8e9ecb3d94742572581ee5c8e8d09721803a46b27b8ce951ee206fc7c1571f9ed606fc7be4f779efe06fc7b64f659eca06fc7bb54c59d1a104c747532d81ba070ca628213a65a084a3afc7390ebd061e0ba8185030e3812114c22904e55c7624f946c9f6710842118fb2ae3708942f58254ae33154c0d95717a58a0b127ddc1e31f755c5605f80d309955c461758360a02705fc4919012ae1f0cb41e74ebd80f601e475e5709890e12447965235853e48d453942ff805e00b417f570781ea0f5a17fc2ff25815c062ef923aa5df078497756c783c205d4977d2ef02a548de03d829904ee48dab0cc299059545b618f916c939f03dc03949c3938e270c2c889cea62f03ac98b5617ac32585ab0fc6110b99584611282b504a501b6082806d02c150b6086942ca657059c0b280bf2655553e1768051061d54fe00680132475549ea93820b04122622a93c9e9040a2a6a96cc2b325b246aaa63c493090e16daa44c4930c79521e0828164a8930af412c537b83f2059a98fc58b0b714c461288240a5eb543c0188129061d4b5e09f9210a4bb0e3c3fb9448a18f172ca93846f0a694026364941a9eb70eb41e74959856e0ef2481caf506862c2a480c0551acd1b6e3ed88270b6e194436d48c780c2587c086803083a7074c0d948c38482481c8f248bf843e094a43bc0f700be07f497a485983de4c4229dd4c526f62042294c7b70f3d09264488529049224ec43b8895115a0d0c43e85910a2a01940318061066a0e3c36f882310521814404860124362262294c891112a14ec124852902d61abc2a745298492033c06585a9112a018c030852902322164357897b117e240419a838f188613e44a148bf92f61aa408c851500be402445f894309f65c04420841d0822))))) (q (q (q (ReplayFast.packedGroup 6 0x38c02b81fb1d2e07cc73f81f91d16077405f80d100d21bc437b86f90dea1d3c39c87710dce055c1299611042a087c7438e83258e0a8c12f8e890926121413a82dd1d3619ac749415780423a040fd8e9703f23a2c0ee831502ba26841e2835706a6084418085912ccd055601080d10196031401c803b1d063a3410f825504a61adc195815f1525008601093231d3251fc18a8e8102aa3a6c73e81dd2e9e3a24074829f0ca605d418183cb02ae0b2c373871aa6474c8cbe28e8ea6470344be48ff38be209520aac1552aed0e860bc8dd282ab02fc00d91ad00433a0473e8dd301c605cc7f98e9b2aee087c1128e831d0e00e403486f10df21c4c37380211d160e849639792804307740fa8021174605527f9cdd302e6038c0ee92f31fe64fec00080030072496c741829f054a5e4474493231d0d4fee0b98ff301c60774c13806900124feac13d7df00ae07740718ff3252248cc73f82ab03ea3a2a181c0bf12823a3c2848e9703fa3a2c18197209283034c05f8941235951fe05f80d128fd5f1605f93671d1a1044bd3ce930dca5e9c741557781a209542f595771d1e3a64c0d8e99017e4d9cbe257939d325e4c744582382f239f2befc1851d014bce248848d2fbd3fce18a80bf01a2094cb08821f1d0e3a0c03d82a530463fcc9798dd2b0470c747455793817e17ac9a293fd05255e461d08e991ba60344a378e8f082e572e2e48e8c87433a2c18e83a11d36374c07181dd2b963a0c01c929100d239fc37881f70e263a5cbc985092f223a3aae5c3a11d36374cc13926988463a3a1d0cdd301c6608c73f81f72b963a2c18e8e8b1d2e1b6407181dd24d21e1c1d05827843e55dac12c28505b9608e74595cb304a3a3c2489822b04b3a2cae59823091a3a441f380d3080d608e081807903ba0c7492d55cb81a618146e980a9054a0aac14f8e871d163a240fc81f503fa3a0473e8ba31d2e05cc9918e83007201a4378871329923a3c98a85cea64748bc1d88cbaa4f74c5474651cf80ca503c06b8ba5052e0aec1588e871d0a3a2410d91cf048e1d343c493229fe707f47408ff31d2d00861128e87043e3a0c0138021304617dc93d95cb1d1d608e1128e87005e009c01093551d1e14242828e971d2a46ec0fe97fb2fc203eac10c5f726a9607e1528e9b05323a2493d97fab03b07e40b4581b8846374ac0cc299054a3a2474d80f909364b82ba7c0f5235a011c02485cea5fb039c0c2974e8ee7018c1958695258204448c584e2873f4da4bea4303af4e3a4c02e8e8103c205d424180eb302a3a1418e83c530324bf438d92610f0e1dcc39b82a306ae0d4c108820d1d0e0c0c2d98225073e01e405c82ab1d36458c2f59816873f0744393918f24fe4e441ce839f05564f8a97ece8103c201740ab81530a1200245d18e97017202040fb829d05563a2474d80f525f9606674080eb02ea07848e4873902ae054c106850901fa2e8c0dd8e9729aa3a44966981788363a62c0ac31d042e0a9c12298138e924a1c8e487090012054abd3d7a7045a0fbc2e85811863a39f2b90d2671d054696b9091a4af7f53fc74157b794a63a42982c42f081e0f8474651cfa81e176c2ec8e8f260a3a6a47dc0d501a21b6474b85a90b5a170c7408e95078e05dc10840ed856a3a1c03d82af1d120af474d8059052e03b424386552f6d09360f68059064a002c3849281250e003c126400b8012002c47d42c78caa03b414b82bb056e3a1474397bf1d0649bc8e782c6b01f0a5c15782b11d0a3a2c10d832528cb093438c9464b01b07840f198099cfa0cb4745527b80f617dc747805d0bd63a6406c80c3017e030405d98091ba603dcbf78e931d023a24241865b053209dc93d97db3017106474a58098bee3a3c2f584231d31601e19681692b13043cac4421984320a8412357fb81b203d46e98e812ff63a1406098051d1e6006c008254b00b03d46e980f9300710747495801805e030c20757ff8902120cbfece9114a63a3abfdc1e105421d2abfcc16b02e6058473e57cb8a125f2abfbc1fd2ed35da42d557f5865e1a52bf9c74b1d095fc62f88a8b081d5fbe02f80f501ad5fb61ad97eb837606c2bf4c0f92fca3a4abeec16b01b24b0cbee57e38c323a1a151c07b05461c22924d249033a49246e9847f2fc63a4c2418e8f2fcf4c54bf2c4291d195f8e9248dd3015602dc23f815d02d61d0c747848f2f423a5a3a1c315262a5c9c2038e8d0baa1adc1f4803b06561d0c7425249831e4922974c29b05423a249748e86afc3126cbd05249afc23a4c9248e8b06520cc4bf18e8f09225ef415f8e9aafc70fa48d057e189061204befce8f2e4746fc7485249a49203dc0ce5249833a3a040ad815d00c205ac18a80b508fe0f14b918e8f0912123c2488e911d2e3a6c04280d7057a0ae41598e851d0e3a2410d92490e8e06eca6a8e7e95274b04549547d80c64b0c0348e830066087c01d803125823a32966c05d090201f4075841108325f4c7468e951d2e4da4744971b2fb61c14399875928fa5f4425a92ccafbb172474157db83ba07840ef8e7d1cfe063c0868162a5773a540c792baafb30cb4742547d890201f49458e8328fa5f5c747547d8e2217542f8947cafaf51ccbeac4111d195f4e03e841b1d32104474693691d125c6c74080eb090601740f287052fa55c6e14b829905360a7c7438e852e36) (ReplayFast.packedGroup 6 0x4d443a88e90a6a300b42cf935126aa3a3c3ea810d1cfe01e451581e92f8a3a1402d8025003e008406b87ed0e1e1ea41ef8021089256262a985aaa6a3167c3ea810d1cfe01e451581e92f8a3a1402d802d004a007c01080d70fda1c3c3d48e972b123a442ab844907be4d42ac4ce7f0ea3016c30c87511d0d1fb63f68e97091e4d469aa8e8e8fdb00849aa8e8f09063a4c32484c50b511f5600f80250042036493d80d709363a4a2cfc10d1cfe07a4be28e85145603f400f802500423a6c9a880d924f6035c749849709323a3c74b85df0db2167c3f694888b3f49ec74984991d2e1254748855701561c8c3ea81a50b3e081c74053519d3656240868e7f00f228ac0f497c51d0a016cbfe870d0fae00b49a88e973046177c2058e8eb0471b645159488a6a35f14742810d1cfe01e40f497fd005a4d44a75ce8f0bbe53aabfec491091a5ff2ac4ce9b2f8a3a1402d810d005a0084ac486b702ce60542ea8e9b1cfe07a403c8a2b0e1a02e43eb87230e7218f436c8e972e7a05ac0f480fd004216ac2d485530b5a069c7408393042160860169815890e124474991a11d1d5f16088810f2f8a0ccc34a45f98bf21a52be2c02b04a528ae14b802b2f8a28ac12957dfaf86054abd0ce9301ee606a515d8151d365f7c74797c501fa0094010831505f260842ea85eb0c8a28ac74c811109c239f42d58e9723963a4430c8e8708365e847495821af8a0a5cc0cc02b04a96056315861b2f8a0a5c0158253053e3a241558e8b2fbe3a3cbe282f9065e1a5427098151ba64bf41cf8e92b02b105c74691a330055f7ebef8e91093a4cbabefd7c5088200b4bef98211d355f7e315861aafa71074be98dd2afb3472c73e57c59d0a0a9c74597c52fb25f6ebfb8e96afb33a141508e8705523a6c30c8e91054e3a2cbec836d1cfe0d6c05b80fd005a155ca3387250f5211241ef95fb1d1d5f66742829b1d12008401282972f8a0a9c745801f01ae0a84743802b23ca0b449d857c5803e3a14bdb8e93054e3a2c1548e9b01520a5c07e8021094e3a5cbe283bd07720c5417c8e81077e16ccad283312d8e39f2be2c2a91d36128474884a51d1e0f7c2538e9705423a1c1538e8b016e03f41ad836d1cfe155ca3387252f7f1ea422457b785523a6c010849b25d15e86c0c82a11d09188e112802f081e1274311579b83c23a02a32c2a90a12177ca32579380b2016cbec8e7caf23121c248848d1d263a3c748808510155e260f686f500b249ec1518e870de2002438282a7053a3a1474497891ba64ff42fb9716af134ff42f5974eae2f1074747571588523a34960841d086a3a3c74c85f108155bc60f6805924f60004001803902a63a0c93093f9083a3a3c2fb8e9b090e0aac384557783c63a02037c4a500420accbf7801700dd4bf6372979aa51f0acc9475245877e49ec74081e5248a4bf2a62ce87042a09861528260a8ff1264010947f2f423a52a3fd225298a4aae955947f1d325c94967c01d00de3a241f38e9100fa0f847468e9309024b3c2128e94a59f5c6c74080e90e225f6c2f485f11d363a1432a805b259d51fe95583e11d1a5c942138e92a697053c0cb52ab8946101a89ac021052e0a7cbf78e88928348f4a3040219282008474991351d1e034cbf349419ba644d44a08e8ea4f703ac740513580423a4cbe28ba3883a374a0eec5d50c91057e00e924e8043057c6e980bf24ce173474080211d0a2e8c744829b01d207725d1c0d3017e19b4267857d2e2907760af8dd30dca3a0c74080211d0a07740ba8e7d03f207cc0fd927b1d1639fc74b928700f24c8c93141dd80423a149558e972646077403c80091cfe07cc0fa8e7d1d1644d41928ba2a5574aac0fd8e7ca55707dc73f81fd1d160084742832525562e8e38c8ba2a647123cabb8e8e97470084742815f1ba61b94bdf41dd82be374c3728e8300423a1402d81dd01721c348e4923d24f62e8c73e527b80423a140fc8e8b063653fa5d1c15f1ba61b9474180211d0a016c0ee9135174607d4c0a8e8aa26b008474281dd2695057e0108e8502be3a2c0fc81f5264639f473f913523924c6a89ad27b1d32057c74581fd1d2e4c8c0fa8e8101c644d474795771cfe01e40108e8500b6077437b92c31d0651fc05c55778926122c74d96f11d2151fe0108e8501a20a8414d9576a26b057c74581f51cfe01e474080e303fa3a5c0fc8e7d17464c8c93d8e9900423a140ee80d1091e1424a6491351bce472474482a10dee3a1c961947f1d05057e93d8e9900423a140ee80d3017e0a9cb8b8e7d03e607ec73f8e971d0201e407197df02be3a2433683c52f121ccc10885ad099d5e260108e8500b6077495687051d22124c2478e9b1d1e5bc61f394ec82bf5f7cb8b8e7d1d02038c0f98e7f00f207ec74b927b1d32077406980bf078e057c10885ad099e008474282a700b607743258667104a3a6cbc4875882bf5f7cb8b8e7d1d02038c0f98e7f00f207ec74b80211d0a0a9c02d81dd0e661ce438296f1091e17540af8e8eae2f008474282a703ba3a04071874aaaef3a1c744947f850a4af29fdc0e31d0149ee93d9268a64707e4c11527b81a610bc93d43038af6516212fc6191d21057e24597b682af034c05f84ce82ab03941e1829d2e2e0e7413a82771d0e0d6c8cc4021804205546e9947f02ba02fc03941559d0206140aa80211d02)) (q (ReplayFast.packedGroup 6 0x18f60098e7d01723a1418f811786f23a3c24880131cfa079c515807901723a142ef922881db0de474780131cfa03f400f80250042036493d80d71d26126424a8e9723963a4205cc02b017203b4bdd94df1d1103b60cf80b901da004c73e8117056a0aec1578e871d163a2418e88fa822f02e4c0c40ed86f23a3c009801f004a00ac010847f0922123c74d8e97057a096c06b82f9022e1384b4140b9833e0de47478013003e0094015802101720aec0768253062a0be408b84e10c7a11fc24780d72d063a5a31ec0131cfa079c03c8a2b01fa17eebe1925a81db17541bc8e8f002639f407e801f004a00ac01080d924f65eec06b8e931d12126424a929d1d2e3a4418a91ca8173004c0cf9385005602e4bdd80ec8173004c0cf9385005602e4076ce89253a0be419c40b9802639f42ea8e8b01723a642f58e9b0ea601641bc8e8f0922079c51580790e1a1e1c382873301fa4a0407685051d2a142474b87d7005623ec74385fb06b609cc13a973d0c7a0de47478491002639f40f3807900b228ac010839324b219542d485c31d2517ee0098e7d00f201642fd48fb802639f403c805906ba17ee9ba8e8081db079c15a82af01da3a1c7448e9311f64dfa05cce8b033e0de47478013003e009401086050bf60af405c847f09065e8406b40b980260de40cf86050bf60af43ea8e7d03ce01e402c8a2b01fa02e48e487532fbd17ee9c285fa8e43125c74943a180260c7c73e43798742004c73e83790e31102615882b71d123a1cbdd94ae86f30de439083a1062a004c73e8059005617dc2f8929d2c22094c74d8e991d123a1c15d86532f763a2c0f6840927e60e44373961890433a2c5d28e868eb7004c73e801f004a00843ad4721805a1c84207475ba67603e474592e1064a3a12390c3a1062a004c73e802b01aa096c38cc31f1d090e8699784a31d2e004c73e847f03de125c749927b01fa28ac24e8e9100fa496c0b580c30032493c1d045f98e325182204c07b002639f451580fd004a00ac01081ed08123a242fc8e85055e1c84bf78dd31d0205cc3a9925b2f223a6c2fb82548ea7004cc08472188123a242fc8e85055e004c73e81ed00f60164515802b08fe128c25280b90e1a3a5c74d87850fae4b5436c83150c7a175412d45f9802639f40f6807b00b228ac19285f908fe128c25280b91d2e3a6c3c292d48bf3004c73e8325043628ac016875b0ea6098a204c0131cfa07b402c802d08123a14192882108fe128c25293f31d2e471c74d44098e4239fc08a8113002639f40f68059005617e420480d508fe128c252825b27e63a5c74d8315238f1e1c96a44098e4239fc08981150bf210223add287261a5182390c0fd002639f40f68721034e1fb43ad8e85064a00b4410c40f0baa51843a4878526ee3a023f6c4a3093a3a5c2ab8e908eb728ac0098e7d03da016412e87ed27e61f5c016875b1d3610242ea85f126423a623f6c02d08fe18743adc5f7081d1c860098e7d03da01ec02c8a2b0e460de405c459f857a18721bcc47f265d0436390928704360c94122401380260de474d82bd1d0a0afc74582b91d0e4d0c00983791d360af4742810d1cfe0afc74582b91d0e0d7410d8a2b26a10de600983791d120ac415682af1d163a1c742859f0e8a1d6c2ea831b28c11d6e2cf874500260de474482af1d0a0ac474582ad1d0e1d6c747831b10311d6e00980d50811167e0868e7f00260de474482b11d160ab4743835d055e3a1410d8a2b0fd90de60868e7f0026167c74282bb1d160ad4743835d021e0de416083c3079e2c4a2cfc02d302a016cbdd875b0026043473f80790222043c515802d0e1a48f42cf8e8b0eb6043473f807900260354016840729d5167e06a80c1056e3a1c10d94770b3e3a3a3adc10d2f5d167e01091cf238e3a62009ce810eb63a6cc10810d1cfe077c41080131d1e00b498697c51d0a016c0868e7f00f228ac012801f0042208406b80d90e1a1f5c0098e8f0eb63a6c2cf8e8b0222043c01686370d2a5e7c74c85ed081d004e3ad8e9b004a007c010882101ae03642cf8e8b2f8a3a1402d810d1cfe01e451580fd0bbe124474081df01721c34bd292290f3648ec39187d71d2e0c5400984050c7a165c98e81a68eb70444087869510424d74324864b0042043408781110b3e3a2cbdf8e91004a007c06b80d91cfe28ac07e8331077a0eec1ad83bf23d23a24165875b0e3e519cbed535d8042043408781110b3e3a2cbdf8e910baa4d74bd68e8eaf7f1864bdf8694af5b009400f80211042035c06c859f1d165f14742810d1cfe28ac07e84892f823a5cbd697a580f248a418a97a4af83016c03c81eb245202e418a8723077a0d6ca3357bf866253babb4c3df2f7e1c3a410c8212ed24fee9fd8dd2aed349ecbd34821821a39fcbd680191042127424a8e8f1d26030c20e84191ba65f349274821821a39fc03c8a2b08fe5f14742805b0e1e1ea430d875188fe129425384a11d1e3a5c4108e908b3f5f14742805b021a39fc03c8a2b03d2167c3ea875108fe129425384a10e1e3a3c74b8e910f5220862ab88208ea3167c3ea810d1cfe07a4be28e8500f204440878a2b00421d442ea935d1d1e5ff474397690c323a5c748848f0aae5f02bfeca2b04360d7493793518e8a1fb693a82628ea3009400f802101ae167c3ea810d1cfe5f14742802d0fda) (q (ReplayFast.packedGroup 6 0x3a046e982c71d0a0de413c8e8704fa07740f297e11d2d077618a829b030a0f2cbdd862b1b4636940ee8e8d007653a494286f70df21dc43738353058a0b2c1c586272839077614d81852f760c549ab8e830442002c02a8d6700623a441f08e8f09120774ba3427d9d123a046e98e85081239f4005802102d109e612f8e891d3209dc74080f71ba6126c33382c71d0a102473e829b00ae06141e597bb001601ec13c83152a4a3a5c99181e5246e48cc741803b2b9509e612f8e8905360f2cbdd862b0952368c6d292cb239a4a1c3ae82c504fa09e4a0e4409863e200a1bcc27701ee3a5424d86671ba6030432485e906f10b1e06085eb0c9109de744849b00420b1c74a827707423a5402f80651ba60de62108e8e84ef5eec14b82bf05720af47458e871d0a0c6c1e192cb250e1d7416282771d061b946e9842d08423a3474783e129d90b1e333849b099e3a24bdd80210b863a5c740932303ca0b1c742805b06f20e8415f82b91d163a1c18d925505450e86a0780d686f3017c030835da472374a163c021057a17aca2e425f9d320936333849b01f20566265857d099d045e18a811304963a12089c3150cda0cb4ab58e8b077e4afa086c00b0042058a07ec0fd082e3a3a07ec2af00423fcc74c974f281e374c076c80b017310d474940ab8c562592053c3b71cfd009607c928e8027374c05580b5016e0094a07802100260acc97b402580c65fca009ce811ba63a24006847f0042004c74280a70b864e2c0128648814f11fc01085a8804b17dc2f58fb31d1d004e05580b5016e1d2a006c2bd057e3a143748e8a80170084012801f005a004c73e83791d1e02e473f800b08fe1244247848909063a6c74b8e911d2615b422b94e71d0212f415e82b3057e3a147448e8b28fe1ba46e9400b814e002c74b80ed1d36097c0068117002639f451580fd1d0207841ae40ed86f23a3c0768e850bbe002c74b80a7001a045c0098e7d14565e6c08640a7822e03b474283791d1e004c73e8a2b0226029c1d08e9b0bbe093474582b1056e3a2474382c724de3a4c3a6879d27da5e7474891a31d19029e06a811701da3a140058e9706f23a3c0098e7d01fa029c93d97bb1d263a243ad82b3055a056474d8e870e36177c4a043a1822e03b474280131cfa28ac07e82bf05723a2c74381ed064a4bc2089c11701da3a140058e97017239fc0098e7d145603f42b68e9100fa044c1d08e9b057e3a2c0f692da874302e473f800b1d2e15b47488553022e03b474283791d1e177c973411381aa045c0058e97002639f407e80a724f65eec7498e890eb6056438a87a70225045e0768e8500163a5c1bc8e8f002639f401085051d2a045c93d97bb001a3a4c74480d50b861d6c15982ad0b463a6c74385df28c2526c0894117802639f4bcd80131cfa03b4742831f002639f451580fd022e3a6c12f85fa822f045c0768e8506f23a3c51585df2452002c74b80b91cfe007c012802100fa3a4424f856d2d06035a08bc00b1d2e02e473f802101aa045c03e8e910ada16aa08bc0ed1d0a004c73e805914561c2494381171d360ae49658e86822f0de47478a2b0bbe092a076c0ed00163a5c15a8e8700f628ac1578e892f76004c73e805905763a2c0f6870f0f52044c06a80210b55044e05c8e7f06f23a3c2a9856d2a463a42076c0b91cfe04540168019003e009401582532ca60952006c01f004a008406c927b01ae1264749400b8056002c74281170576003418a8252801b002c74281170576004c73e81ef06f23a3c28480b91cfe04540898a2b01fa00ac42c871d0f3a03b4940800d080a1754bfa825a81db00ac076411780163a140158e8b0ea6045cbdd8e89055e03b607685d504a9045e74583791d1e03f40098e7d0ea607bc2848a2b2502097c74d86d912b5002e1d081171d120de474784091d36177c2fc80131cfa07bc2848a2b01fa03b400592808bf30de474780131cfa03f415682b11d0e3a2c19285f910b1102612f8e81022e3a2415987d5002639f40f783791d1e142451580fd06b9045e0098e7d03de0de47478509145603f4bdd8e81022e3a6c12f835d82ea2e7a12fc07b00fa097c7434117af76004c73e81ef06f23a3c2848a2b0bbe04363cd953f080902e608681171d3602e474280131cfa079c515802500420acc3ea835d2fde1d2c6e9435d822e3a6c1bc8e8f0942129c24d8e911d2e5f4c749410d802639f405c8e85063e3a2408680b91d0a0de474780131cfa0d7474584092f7a374c4018e8088133a241ae8e8b2f76045c74d80131cfa079c03c83791d1e28ac07e92810a123a5c25397f686bb0434bdd81171d3602e474280131cfa079c03c83791d1e0164515801f004a00841ae8707103e23ec3d385091d0e3a5c3a880d70c323a441ef84490aa65a0a1aec3791d1e004c73e801f004a008423f848301ae3a4c07b8dd30dd23a02086d7bb022e3a6c05c8e85002639f40f383791d1e28ac07e802101aa0afc15c8e8b1d0e0c941ae810d11f6069c24785530b563a5a08bc0b91d0a004c73e81e706f23a3c51585df092218f440c8e892f76045c19284091d15206631e80d506f23a3c05c8e850bbe004c73e81e701fa008415682b11d0e3a2c10d980f06ba0c94a3285051032045c74b8e950e8a49ec38f8e9329ae069a31ec3791d1e02e474285df002639f431e831f01d9) (ReplayFast.packedGroup 6 0x3a6c74982a90bbe3a3c01097910022374c02b802914a6128c7488e9700fa4912166c27d1d0a17540128e99059a4d1416e8e9b055a177c70f8e8e859b009413e8e85059a0e7c74980111ba60e8cb8b444989421882200c7410df10e8e01285d504fa3a141cf8e930042294c01484a30746129474d43a39d2e3a44240807d0022374c02b82a9248900a6032802901ad0e7e2ea802103ba3a6c2ef8e8f092e202c014c029081d09f62ea80251d320abc9fc93fd04fa3a4c336829305b909f62ea8021055e51741cf80ed9d1e02e60088ba2804b00446e98021281e02e42ea80ed1d0a018c13e839f1d1e175c0128e9a873f0abc0088dd305461c82076c0b9281e00842ec85db1d363a3c1599302817302e40088dd300ca49a205cc0b91d36503c302801100420e8c0768e850bfe0e7c97280d71d0e4fec158807b24de3a2c94380111ba610bc746951d25e6498c74b40ed81da1004747416182d60582076c0111ba60abca07802101d9102690f825488030044c0d43a38022374c1cf926900224c146e9439fa81e00446e9802101aa108c0768e8e8173503c0088dd30042009601280b8873b00446e9800b000600ec01c8e8d1d0648bc10f8a93062a0cacbec4247862a0436bfc8e8080235e9c008839e80df601c745401180de004474c839d1d360e8c07b8e93094a1004207406f80223a641ce8e9b00de3a241d180f71d26503c02f800b0baa17dc742829b021a1d749438247042a085c7418047006210061f084271d1904361ce8e9b00de3a240088e990bee3a1414d83a301ee3a4c32d810c87470e7474d806f1d121294a078e8100be008406b8297057a0ae415f8e851d0e3a2c10d83a30baa091c943875d258e5c821d1ce81073a3a6c15f8e8b03c60ae4743807b00de3a240088e99057a3a1402d82972f760e8c749865b104a1d6438284811d220f9c9aa439d80223a641ce85d71d1e176474285d508020304c00440180223a641ce85d50bae3a3c2ec8e8507bb46b4545978c874703dc8d2439daf4e0e741cfce8f0022605a1cec39d073e3a24061801126024d9c2e7439f873a1274748807d1d02128c74b81e5092e3a4c2d980111d32194493d847f018618ac160829f0cea227425d936718810e76a078021073a3a141cf8e8901ea4b821cfc39d1d0a5f24740839f1d2e0e8c74581e3078e51fc749848700223a6432982c10c563a4c33a88a1113a48d21d1c0111d32194c160862b281e3a0415d887704a63a4c33a980d2f26121c1d1439f80223a6432982c1281e44d43158e8100be008424981e5073e3a2c15d80d704a603dcbc98e930cea0e8e45083cb24690e7e24986d9104a18ec3d28758873b004474c940f226a3a041ce8e9703ca0e8c74583dd1d125eec329839f10490f761ce8e9707463a2c36c940f226a017c01080f525ca3a1c937874d0f1252221d1c49300223a64a078e8100424cd474482b12fdd0e760088e99281e44d47408021073a02d40f181df1d1639fcbcf97b8873b004474c940f226a0e7474497bb0ca604341cfc05b281e017c005875d0eb24a1c9c3824728f23a4410a8e8307ce011c018439da81e44d402f802101ea4b94bf78e8705623a2c18d926f0e921e143a287a701ea002c010839d07ba1e0c1cf83a287bb49bc3a2927504360e4c131439d801600843a3839d073f39fc1ad83b70aa615b4748848d07ba112213cc27903610436bdd97a880234bf4749927b1d02043473e81e100b21004744971b073e3a6c0088e8f0bd253b4529801d259e3a440388e97255a16cc39997d080233a040868e7d02ea0e7c74d92fd1d263a049668e910942043473e800b004200442848e97081201e473f94d50ada15fc2d1440980224bf4749927b0906043473e80591d0207842008e892e361c1439985091d2e0e7c74d92cd1d22128401084111d1a51ccbe885ad0b510046740810d1cfa4bf4749927b08023a24b8d848303c21e6420494d31466104400883151d1a10149b385d50182096438c4409a5fa3a4c740839f1d364b34748807b2fc50e7e97e8e9308123a3cc05839f1d1d102697e8e9308023a24740810d1cfa07840ba83cb25563a5c2d984090e761b9c53944019d024d2497e8e9324f6043473e81e100b203d42008e9b090e4c048d6807302ea3a0c00e8197073e3a3cbf88e85063e0aa4c0994fe873f4bf41cf8e9288034bf47498e81004201bc2008e8f259a3a42204d7bb2f9d100625082b32fdd0436005802102c6063c74a810d08023a3c20c8e9288030434747818f2f8e3a52086c18f1d2a3a049558e9703ca0434b928e92821b04347449369084a3a32086c4012e360b04740927b0952002c01084091d1e0f2c086816b031e4aac1088e970b8e1ccc8df81691d224ab4bc983cf123d10262088e8d08323a540c7947288033a0400585b30b6a4aec74b439f88020e7c74497d526ce030c747841b1d323a049668e91010a195414f805f0906017493d802108121b9cbeb818f1cfa07841e5870d1142570c44244099d020f2c53942c783de07c4c0442a3854612941638379886a3a62163c6231fe50a8e13b802128b909f6010827725c109e61ad937684ef3a040c2950d27f23a0c01c8e8101f23a4c02b80d9301a01a437a93fd2ffe3a1c15197fb3011097e2d28e8c83bb097c7448e990cce126c254802104ee02ec05e80c101ee)))) (q (q (ReplayFast.packedGroup 6 0x14014c0c104a500260068e7d1d1607b40088dd300ae001406c926b004a3a2c0068e7d0022374c000800900521bc4389817926dd00a600280d90022374c0058021021a01a2012c00d1cfa3a2c0f6800501b202f40088dd300160c540128e85005201ec03e80091d0e3a4411280a71d1a24047418e8102e6054c92092c2814f00140088dd3014e3a2407c84291d25029e01480791cfe002418a800d1cfa07b40088dd3001600847408173078e054c951871b03761e1c13c4029862a003473e81ed000a03640088dd300ae1c14384873324c200a40068e7d03da001406c80111ba6015c00580211d2603e47408e89067a0f1c9ba8e7f2fda4a0a014c00d1cfa07b40088dd3062a00a43718e8880df087c5494029800a03640088dd300ae003473e81ed0e12498418a800b004209dc74086b702e60cf4b8a8e7f05ea5fac9234025801a090c19a400d800a036405e80bb0022374c005802102d2058c0b5800d1d1e009474480291d0a0cb4199832b1d1651f4378878100de3a0c10f8a93082e3a32037c16b062a00446e98155301a3a02014c025001a3a3c00280110052056407d4029804a3a2414d80111ba60034747800b004205a40b18315000a105c12584231d1a494474c86f12fb900960068e8f300a0012006c005018600446e99315001a5fa407d400d801600840b1816b02d2001406c80c3017a00446e980f90e863a24b9392e9053a1adc0378e84800b02e4747800d000a128cbda4005800a3a4c05c8e8f00225f9c6e9400d800a3a4c0088dd32fca003405c8e8f004a00a4742829b0022374cbdd805707c2029c384807d2e45029e05c8e8f080e4a1c0088dd300ae0094bdd800d00523a1414d80b91d1e1274748807d0e0e1c7c2518e97255a1d640028e93094a3a6c32a82cb077e03540538e87004203b474583bb27620c541ad836d048a39fc00787ed034d03b601280291d0a0a6cbdd80111ba6015c05c8e8f093a3a442518e97255a1d640028e93094a3a6c32a9468814f0014749800d01723a3c01280291d0a0a6c0088dd32f76015c010807b043652bc9f985d50eaa1f5c2148e8d07c24d542078e9b01aa195491a82630c720efc1c983b31d15001600680b91d1e019401280291d0a0a6c0088dd32f76008424b800503ba503c06b82b91d0e029ca5785d5085e097a053c00501723a3c03284970042503c06b82bf0431001605c8e8f02c203b47488e9b01723a3c24b802100ca001410c8ba51d0e00a4742821b001a009414d800b24de1d143a692750f4e1e24131863706b6192c2658459088e154c0d180a6800b03b4748807d01723a3c24b800d00ca00940148e8505365eec0108247295e0014410424781723a3c0b0c5d52e4d0016006802500523a1414d80111ba65eec02b800b004248ec9148005062a0c9491981611cf90866abb8e8a81db02e4bd8400d81da39f405c8e8f00ca00940088dd300424bcc74d82191d2e12142458e931d2249940068e8084334bcc74d80ed1cfa02e474780112a3a3a3410c80131d25086600884291ba503b60058021043102e60058021017202d4076821982c649240b440b981723a4c0088dd30432108474a97a31d0108660148e8501723a4c0ac8025053600446e997bb00160084076816902c60c540b5974682b3177c2ed81dd1d3503b601280291d0a00441ae40c98aca06ca014c029056a167a014c063004200a474992651d2203b40648e8e81db00a474980630042125c1d040c980523a4c031802101923a5c24c83a0819300a474980250022374c21181dd1d365ecc14f83df091201f4bdd80111ba6015c00580210e121c343cb87870192205c2028e7d2f960cb418a8e8b07864afa064c29f2f7600446e98057270e1bc42ea93f104fa3a0a014c02900220de46e9402981da0094bdd80111ba6015c00580210be251bc3888e831d2e00e424280291d36188c14f825b062a0b1c5298e9100fa1b8c1669232805317c401084a5005100960088dd31d12009474c80c902b23a4c10c8e85055e17c4151421984323a0c0ac8e931d12009474c80111ba61724bf2421982b23a4c74480c900ca091c01082a90de2494410c94791d0e3a6c25292e4855300446e9927b04fb002c01092c302d605e413e41599d12009474c866d055203260128e9901920e743368158873f11bc265439d81da3a4a08bc2ad3049044e156886481933a3c123802502263a1406480b91d2503260088dd31d02038c23f80d5019e032474c8057001600840ee92f7092a5edc74d8e971d22079403e87090e1a1e5c943878727da205cbe581171cf9044e1cf917f004a3a642f58e9b0bde0e7c13a82470022374cc0180d5019e032401092f7092a3a5c748839d02250e7e01280d51d3200446e982dd0cda600a089c39f0de21d3c3c087930746205c0898e7c87474a74b0894c482270b1c089832d05563a2a1cfc0111ba653a474042cd82d609f60b18e7c848f09f474280251d320b341cf8e9b0bbe3a3c1238e930cda0aa624b8158848f009474c82cd073e3a6c13e8e850bbe3a3c2ea8a531d22123403e8065055200446e980570016008493d83a3055a4b9416c84a3050a3a5c741821700725ecc3849233250e091c12243a3804a3a64166839f1d3609f474285df1d1e1754529861e873f19a4b7042cd84fa3a142ea80251d320b34334866d059e) (q (ReplayFast.packedGroup 6 0x12cc3324a4f88f20a52515c42d082637ba512cf691ece0f1c7b04a05857e0ee2146c25527fa0abc1464a0184ba18724e4c02d003a052a4b2c6470c3521160d084d7108a5c424a0c123276921de5f58a97024632da162c81f14e903a60f180e9058a1d7c108481f903e21dc55248fba3b25e1a43bc39714ed219688c829d21f921663db9424904b2094512811d0236305a412ca091322048c4e6468387261b2440a920b24fe1a0c3a8482181ba023a40fc39307222a1a224d0290fb61a641f884af0a5611242de881b8386514a40cc6990d362fba40bc6990d362bb2405cb3113520d2c57b4803818254c461647f9964a0d3457547238e4654823f9cc61067e301a3f6d42106111f961c9970a821f043cc0e47d789b2165c28547d5872e1fca3d8c6a50d3e31f23d4cbf30d6232523d3cd811b1d1e96095813900611d260ef87488f371464aad417782ee5e3a3ccc6a92b911e5e14396268f1306448e8478784ea2c5a3c2c0e52e6d1e0e169828e80db062c03641838d76060a3c0c0771d7906e60f981b888f303cc23c4775891e379a3aec2f92b491d6e31394028eb31a5ca9d475387164ea23a8c37b188d060e34f81828a7b14f4500474f86865b723a6c05123811d2e0f0817504211d2606e9766873f12541cf474783ea2e92064c1f7020e075406445598d1e4d920c3c1872d3a108420c84131ca5061e0c38559085a109472f4559a25610cc7284187830e44b212cc2bb04b10e8626b881d2b9a1f441d085588553598c15447458dd60a823a1c4c71ba11d062c888408e4b18542e5472399625b52390c1a128251c7e2c88397241517e631685f88e3754046d342a18c4a0a8238cc25104551c569af83d68e1f1a649d9470982c65bdc0b44707826a0672380c3c30ff1198636e91e10cc108e634c82388deb0e34313881a8dc707d40da467fa3d6143a33ac6bb0045190e1fc95dc830f061c8a5463d8c22524231dc07700ae036ca4c4639a5ea04dc908463783ca078c41146238c525d5a30fc6210c3617ee15c86488bf350c432e453d8a4a14f20bec17d2d0a28142938d3e8bef01ec92645f59936532a2f7c2710455178e02984fb23b205220b0c2f5074a05848cb45c3861a1a449d245a58576096a2b2d6d30619156e29f86c6897b1a4c26d84dd233e174427a8310891718b424544998d92466a24bc67f285e1872245d22b0dc1122626a86a3281911d628f858b24e511be2f5944888d71ab43e087e52949117e35693f50bc50d8641387770f96156c1b0445b88b6293c1bd8a4c88b70e141bf8a8888931a649ea444788c23fea221c3e9080d103e00d802b028910165568405023a048c4e44405940e046c60943df850a011c65d9207256d0ede247850908090ece07294e907964b121d1cbed17f50e8622d845f24e50e7613681af2b2a56421bcc23b1a090d7608381b2867b0fa4205415382a61742199c6030c0218ac30294f2865f188414984a108e90b361c891850eea0f32163cd811b350ad6017827305725392154c52d25350a9e0c894b4854709b414942a18966197213ec23f278d09e630a968927b109de169867684c7190c99b425faa1e0c42125d54f26a5091e3129672847304749d9421b805a00740a14219823a047c53441fd8b1635e20f8cd630b2235f20eecd7f2d4236320e9c2f51b0d069e0d38fc902f238820d3c18502ea381a0d2c68f0d260ce20d1c4030bc906260688254830f5a742148e6082e75a34ac1966682c31ad40acd42d067105560c3818882a70fdc1fe84fd1a0904361c6862908d503f61c686290f6103b6315861c817307f42d440b784da188205ac44f0c4101be11c81410621009624281f10e09008608381d2800f1214070845d0aae069439287230f521c0422180070119004e0fa81da802303ac9a7400da4220902005c04f1acd00262248648800b002c18a806f1d0a003473e8009000a00449178e83303e5eaa008c0111ba600240098004801700446e98009000a002c009ce8901f60a7c0098e9b1d1e108c0ee400b80de3a14004800d1cfa001405e80bb0022374c0058277016a3a2c0108e87303e0a947418e9b245e087c2fa83270049008605a8e8b00de3a140068e7d0022374c7408173000a03640058021044a029c73f9291006600e47418285118502d600280f91d2601bc742800d1cfa00446e98e8102e6002405b80b301b20aacb788e9b00d21bc4bc4949480df00240058021054e0a847458e8700de39fc053c36d18f6332a037c00d1cfa0c7c0048005017a5edc74980111ba63a040b980d9252200ec01c8e8d1d0617241bc401380120a7474582991d0e0a7c74d829b1d0a001406185f723260c9c19796988013002400880a7000a03ec0098e9100de5ec2009c00d1cfa0044246848b0025029e00480b5001a39f400280d90022374c07c8e932fe601bc7478485090e3a5c74d85f70e2101be0068e7d0022120c248848f1d26004e74d80131d2d009603780fd1d1900260068e7d0022374c0bc800d1cfa5e6c00480251d0a02e40068e7d000a03640088dd300ae48cc001803924b63a0c18a80a68173002c010807b00fa01e47438e911cfe0db42b483b6804b003473e800501b200446e98e8103c21d2a004c00d1cfa001406c80111ba63a2c0f68e8102e6002496f8e84801300940088dd3001200e474180a7843e) (ReplayFast.packedGroup 6 0x4fc410f80290d6e03dc06c80bb25161c2c757901d20223f1c03b84910caa065c60383cb090a0c9c96084111ffd12167418ff10482078c13a92588533017402391ad01824fc410f80290d6e4a2c0b580f701b2030c05f80bb26021c2c02f972b0316063c195970f17b639442e495dd0b56171c14c87030ec2121479e85031e911d862e38fb50a063eaa381c5c7211e140c84d448580ee01740e1870322e644948b48485248d1c0e2e3805d0922140c92391188a07195467f841124bd0a6688390651e1e43f48768f93090e01dc6c640dfa6024a2c06f8fe1031e43e206fc047235a03049f8805f251602ec10f80290d6e05ac385829904ea4ac4745830105da485472885030316063cabc8fa31e5e438c06f90488a073aa413d8fda853302cc02391ad01ee0364945870b0532401c8068fc31d5240140c886551eae4de41e587610e050a66945816b26021c2cb95818b031e2f6c7d18f2f222242140e18ca28167011c945821f00520c54980870b01660a6474582750a063bf47b0972b031e444414e90f89dfb381c14f8f3522ae422c9be81911f4d381e87c90611e1606447034503a60202cc02391ad01824fc402f80bb043e00a4a5086b701ee030c05f85151ebe184430d8e991dfa514422a85ab0b8e140c155829f21d1140e8a8850322b53d7e02391ad01824fc410f8029294218447af4f61a01a0a7c7f04f5f8a2a02cc02391ad01824fc402f80bb043e00a435b80f7018602fc30d8e991dfa0cac80682ab1fd93bf628a8e511dfa1a5274cc21f008e00a48d680c127e21adc945972b064e3a640cb4f07a31658d4751d6830b8d02ce059861d1d17017c023821f005246b406093f10d6e02ec95882ed1ca24a2c90a80bf23323a2c34a918d06e53a2e02391ad043e00a495882ed01824fc435b8f69118502ce02391ad01824fc4945821f0052528418a80f726021c2c13a80b31d163a8c14e8f071ea23d7c2e4841121013d7e385928b008e46b407b821f00520c5413a8f5101824fc435b8f5f032244941938f689ebf0c542e48f5f26fa10447944f5f88223e7a7a8d169212a3d0c0c8937d1f5d3c1e20984190b9244f2751d10108323d82745c047235a03049f8821f0052528407b9301053e3a2c20c84130b9243ca745c29f0166011c8d680c127e24a2c10f802904ea1adc18a93010e163a8c1938f071ed23a2a783c047235a02ec10f805f01824fc401494a10d6e5d0c8c583271ca2030c30885470afa335c30d4ea3853e0aac783905d21da4df40c88f8a81674a2c13a80b326023d7c155829f1ece3a8cb95818f21d93a8e02391ad01824fc402f928b0176087c01494a10d6e05ac980870b1fca3f747de8ea303225d0c7a8918b0c2200f40e185470b5a4db27b3cf5f053e0aac02391ad01824fc4945821f005209d435b93010a2a3d9c7ee8327032e3da674c861a9ecf0a7c15580b3251605ac02391ad01ee4c04385972b03163c1c875905d1f1616d401e81c326d93d7e02391ad251603dc9808f5f1fd244040c78419220d3d7e02391ad251609d405980f726021c2c14e8f5f1ece3da4b958419223d3da67b38047235a03dc20c90169ebf05ac0c781911f9a3ad47af803d03860f2c9c14f67a03a5cac8924f61a20e3c54834819126fa3e5a77ec5ab23160a962e3963485330a6487d82a521b50a6614c829f21c93b1e04097429d7b07840f6906e9d3701dc03e8ec68e2f01e438b4e99810a1a541f58c069d2f3a5420c914308ca3d2274ad13308ca3cd2040c081232a39441ae4ab995922ae42cb8ab49d270684af54e91868e2b32747c3cb2d8d16be8a5865521f1140e28185af16ad1ec635187b09d1b3cf47d5937d211d3a2e787906526fa3e4a3bac0790ee93a265828b29068e2d72743cc07032d094e15e82529d0b15c42c34e838d6e3a0617683389cff06eca6a4e7d810a118431c4e518d2a137e27084df0061387e5188a45068e28d2230c3eb2d01111e23084471d5611948074e07a6fa3e3a6fac65b1bdf2de4598834d23111d2687c906120763c2c2da87488903120c24384812291379e20c90fa9ba7374c28283c721ed374e7f78505221d369e5bc8ae105862cca6d2cfe326fa3c326c6c1c3248d2a86ab580d5174525964b2861e953f13d47d24a9da9965e1c2e84a9badee2a7454d8d871532363454f8613154212d46d193bb1549368e1f795729b1b36349f48aa09b1b5bdc54e8a9b1b0e2a64552879b105a59da6c3c6b52885358e05b84a1273d34fe1c0837d14e134162628672992b1b243668cd498f75ce470581e11be9311e135861c83d307a40f381e103da409a0f4cc4703be07a47df4c479f763ee2620c17902e237aa616cf53030237f254bc26d0521207e1e2838f0786407c7bc43ddafe217c401783dd018209521b5c1f506d6404a162c2c5103e2a5a014c0292359305e18f8ff4980f017c022909e949b0df45264653824e076a080d1690ca643f206fc03d01be09ec080412583f20f4c6cf4101820207040924bed97da076a5fdc1db0af25ae25f6c57903712fae34a830f02162a4a5d1c0f9099d2e7e03d80771df92c5e28c91db0a5210e2556c7d90b6d2a2e250946c9513189440a4a7585f24bea115c26b04552706353858d23fd14be102852f2db114ce4e085390a6630424e0c9c70a562702539d1f50ab9216642c880694d3))) (q (ReplayFast.packedGroup 6 0x4c0438580b302ee065ca6581bb011a16b42d485792c7e074c0c5904c811b09d404691d30316219487e80e92231062e20d8df521f1023680d912321323d1c97781ed011905de0c885470afe404c06fcf6d1ee6106c7b740b397b606442a38a250afe404a046c0032705004602f8047043e00a48d680bb0a2a4a2c06093f10d6e003c2f580110b96010404692c11d0d023628a945105f246e40cb90a9299615fcb1a4041865639443b940118a2a1adc07b80bb00be0bb4728869523723c1a007c21f008e00a48d680c127e24a2c07b94a10166172406f8011001e10640204059864e3942020c041082641ea020c5d502d60c5406c80410a0a05dc38e879d00b21244a4b8a3280b3104c89e404188263ff2007c047235a037c07b80c3017e003c84180410b5a16c42d4914c8083011c8d680f7001e4544841930121ee03049f8928b043e00a4a5080df0022401428a816b062a036406180bf0082124c246914d228a3a6488785ab078e15b49778103208d010602f8047235a03049f8928b043e00a4a5080df002203dc0079005210607843858f2d00ee016405986b702d60c5406c930114661c1492d87170e6603fc823820f29523e840dd8dd3064e3b1a007c047235a03049f8821f0052528406f870b0b92003c2128f20801f011c8d680c127e2087c01494a101be00442e4800f084a3fe2008c515008e087c014928b235a03049f886b70b9203dc06180bf0176017c0c5832b02b6394401886110b5651c4152400f81be011c10f8029235a03049f894a10b92003c2129078801f016403b80df0a2a011c385821f00524a2c98091ad01824fc435b94a10b9202cc0b5831501b207842da83db001e3a5c6f391331f4e010408483cb1d1e52a408187350e66412c37e8705002202342408e7f22b5003e3858047235a036410f8029062a4a2c0b580b301824fc4a5085c907b6037c2da81e1029e016403b848724b61c5c382870d001e1bec3998755262e52a40dd81ef084a3e620f7c047043e00a498091ad01824fc4a5085c903de3a2c13a9363079643c20f7c0470e16087c98081ef052209020f7d28b01be145402391ad01824fc402f821f00521adc0b593010e160bb47418ec7206a1d2413d826081bf02cc02391ad251603dc06c93010e16037c02c820d053207bc0c88f2f21f242148ab807703c20f2c2d7848724b209d413d8e8b21c507be14c820d01be011c385821f00524a2c98091ad01824fc4a5085c9016605ac18a80f701b257740f78edd1e6a3c2c00281e12e12195407f88a124b507be14c820d01be02cc02391ad01824fc402f928b0176087c01486b702d60c5406c8077088e3dfc84580ff090e496c0f681ef20da12ec84344478532083406f8059008e1c2c10f802925164c048d680c127e252842e480b302d60c5406c81e107b63e9c7cc8f8f090e1194020924304ea09ec7458f8887b7078403b80ff0a76496c2438e948533083406f8047235a4a2c10f8029062a03dc980870b21ee3cb48a5908303223e849be827504f63a2c870420d808e46b406093f1251602ec10f802929421c2c98080d901ee0c5435b80b30b92037c14c820d0baa05ac2238f0d1e463b847a1800507b6078424883cb01fe204438b925b25de1c74764807d0b5a1e7479b83b729ce3cfa223c047235a03049f8805f251602ec10f802929421c2c98080d901ee0c5435b80b30b92037c14c820d0c2205ac03b84471f02425407f849124b607bc75e84bb2121111e03b928b02d6087c0238029062a46b407b80d92602078422391011f221244bc5444780ee053c945819702d6087c0238029062a46b407b80d9018602fc385844709223d4413a827b1d16439a223c1e100b228cc382925b0a121ccc07f8fad07961d2c2d685470aea168a106c05902d6064487e9169211e3cf4603810909220f2c0f080770e0a1c5c5198733209a14241069165037653542b583ec85331044241821f0e16011c014928b260246b406c80c127e202cc06f829902d60c5406180bf1e4a3ca476d81910caa577445084468907087c385804700524a2c98091ad01b203049f880b301be0a64241805f01761adc0b58315018602fc03b8411090a06442238f7d01fe496c0f681ef20d641fc25dc3271ca25a0a223c48300b20784519870524b6142439980ff088e3e72242c48300b205ac18a907d03c228cc38285090e6644fc223c5a90b5a0f2c3a542998532064420890f4853305ac18a829908223c2214cc48300ee104482f8f8d03c25e2a06fc0b3008e46b406093f1043e00a4a5080f72602037c14c84471fc617242088fde888f011c8d680c127e2087c01494a10166037c14c80f70b92111c80b84112005111e02f8047235a03049f8928b0176087c01494a10166037c24281910c22172414c805d0d6e05ac07b80d901861c2c24884bb1f8a3ab47ac807703860f2c9238fef064e5d0c728918b0a8e16b42be932d19ae111a25dc0df0922011c8d680c127e24a2c10f8029294202cc24281910b920a6402e816b01b21c2c32a84bb08223a9c03b8fc11d4e3fac6c68f548977017c02391ad01824fc405d821f005252842e495dd0c2202cc06f829900ba1adc07b80d901861c2c19397431ca2134c8c585470b5a15f466b84471a6e343c69289330976346c351841129b61664a2044858532017402391ad0182) (q (ReplayFast.packedGroup 6 0x168c32d4015802a0a9435a80610a76523200ac061054a14ec00f80150d8614fc0a48f4f106d018602f83c90b5e0f5a02fc89100c2018c02f815500c60194152853f0df61192031c063054a02f44298894817b15ec032c6ff054a15ac03283c9019a02f411d943480cb018c15282490afe019435a948c80cb0a9436085c90d860054031801f029220cc2e2865880c70a9429d8249054a14ec35790cd09221c0c478870d12a2018c4a486150549018e44a80cf017a01844a984cf096a1824031831f0a82172480a406380ca018c02f90cf21861944719471d882e42f2386c9cb05491c0e152853b0dff21241524491854a14ec36382a500ca017c41e85c9030d123670481851f951196030805f02aa3d3c27d846500ca017c47b8541082210a4bb2448982f205d471142a589120a9441b806100be153c0aa4489854a20dc030805f02aa15ec2a642a5914e0a943028489112a224429086a30d7a201c3db97130232124409d824889130a9430288a72e260464b1b8515091a2244244888c8a0719f4342940c8977135438742a5914e58dc1e483d30a2a1bfc281865b0196018402f838f0da2064c8fe81190a8e22b4152806500c61c0c2ff862b0dba12ec41347039132486c40387b70afa2234448966b1111140e90895d5023204ec28146ff84925c4c2bf94bc8df71604b4a454180ca018402f94c12dbe1504802465b87ae0f2232cc06500be37b47d08f9b082e37c2328c4170b9242f22dac6170b9516be1e480cb04924d4c8e285a38da20f4a2ccc381108915b620b90828ad71854a5685ca8a8310a4700453b8a8a58da246c5412c6d121689490b90bb6445a240c099052910561ca8cce87bb189433043c991061204246841507ba220c032806100be5754a7e92070a76255c4ba840307921534428813f10de080c70d81791f850f2644183dd082a522c24694fd0a7625ecaea897512ae100c90381190d3a14548fe83c9090a250a29dd2070232575428a8351106e47f4281c8992436201c25dc7b709232244818888c891b10541ee8883091a5754b1b849106a220da248c06500c2017c428895712ea149c2018e6102f2401a246c883090333841ee88a6882b1054240805f00c20f7446f8977033620ea240c3dd11060d34453441580c2018c1ee88e9066a0e3c441851529fa571c17a833b0d3a24ec240834b069a21444bd897512ae15042018943082a121624287b50f821f5c2b98962890b1354b4b44818a2a238c46f88db11a625dc305921b10761fec41188070a8218ac2cb87b7119e235cb358de911951056030805f11dd0f76031806107ba1564aec94fc87bb21f406680cb07760f7444180cf0c2a272c44f8649115a0e5403188990c5a50fc7fb43dd819a032c1dd806500c6018443e841507ba12042118483a2da3fb2240c06300c2017c716831f1bf91056032806300c2017c20a831d063637e42118fd288cb018402f845daf2a37fc223c1751c3110560318061063a0c6c7ec43dd80c6018460b90b687b70bd41dc43c980c2017cb7e819a878f45b47f6831b1fa50dbe28d90d885731a541b78228854b1a8c35288f0853346ac30e426182760c4c1e9921123f6043c13083d684f704ec9e24261a602064a109c2bf07a1083e30d8621057208a2106c66d07ad01661c5805883df189499441ed8cde19c4ad880c101aa132495a41e1843e17320e9ce6b22c210748a340e981d23d8a0e0c1d3038206fc7c041d3800a06f4770418b9f0a36040ff834d19dd05de328865b220d03fe0d08c6e81d33dd40e181bd1d71037e2b9857b09c502ce3ac8f8480531b6488c401181120012007c047235a030c00783dd262a172a007c21f008e00a48d680c127e21adc05d805f001e17ac00882ed17d6172a047c4152ef502368a091550822459a008c047235a003c06093f10bd6087c014949100210166b7f81230fd900f640f940080234c041eb805f008e087c01491ad017603049f8800f260217ac2e5803d04821c2c54b8010807b0fdc6284011843e1c2c9808047235a03dc06093f1001e09042f585cb0c7e017c01480bb0d6e01041f7827500220c54046803d00b23d0480a937d2125016613a831500b236941e580e880b3087c8318def01d2196430683c907862d44ae6906f00b22d9a01ec047048209d49458315235a036405f80c126021c2c05980df1f963b9c01e80ff011e1bfc9309463077241d207fc45908ba516484640b3a51604640cb8047048209d4945816b062a46b406c93010e1602cc06fc41b1bea381c7f040b3862a02cc2d68546816702cc07f937d1d1e3c4a059cfe71d660f2c0e1821326f1023610f870b2602011c8d680c127e2003c12085eb0b9618fc02f8029251602ec35b804100220c5406c808d033e037c0bb81910a8e02cc2d68f871eba3e540818e8e82ef017c023821f00524a2c8d680bb01824fc435b800f260217ac2e580410482004438581970316301c80d90991e8e4b0495083272245037e02391ad01ee0364980928b01be064487e908f0796459c074cdef0c1a2cca06fc16b032e3d647c08f910a8e040c1e585ad25dd02ce0ed841b1eee568a046c21f008e46b407b80c127e2003c2f585cb00be00a405d86b700820044046805f25822a4c34a8c07022a037a046c047048218fc17c8047235a54c4945816b062a03dc06c80c3017e) (ReplayFast.packedGroup 6 0x15f49d384c50cee0b544a1823d022623dc8ec86510c41131600680d70d76008c302857d274e503c26285350ce2219411d926711ee23ec13185c52699219652785d28a6b003426280d7274e19ac4a181130c39035e35d8023001a18144e58bbd0d92281406b802f005a00742e685cb28b20fbc30d977d0c8214d431095f32cc2219433b84a9143921962b982410cd6367c16c97310b565414432838f11861454ad781192939287634b860b15ba2904a2a8b3e81af281430280d6940b15f400649cbabba56844e583e52d02489a4e5c6050afa035a4bdcf4520a206fc84b4977a7fa458c30e49718c8251b24b1c25522c6515a4abc6cd196d24ee5ff8629170922461d688908ee7049c4b8463982b60cec0078223821206620f6c20921a9035e2e593310b990036006822312ae035c3d281ec8aa307d450241ed801a088c6194149ab520a4206bc223001a255c35d8223001a035c2a380230aa2484430285cd0d76008c11180d7001a4f042a381490aa208ec8c894f5264a07b45ed8ca683db18142e596d103da181433587f08aa318142e5919111f618e20a4c6bb0c0a151c2e585cd1276066a006d40f0c0a00348548149025f4d4c908812f01d9052611180d702921dcc2a8800d12c64e9c30285cb0b9a326c2ba816301a651b44f749638c0a2544b2384fd0b9500360a480d70d76008c9d388f72cca47644a18055028a00322a8c1490d76154427b88f6829305244b18605128623dc49d819c82931aec011822301ae258c0a4897711ee13d44ba49778c0a4f044ba44c38b9a489c99885ca829318140a485cb09fa065a0a4c605274e503c9e0897726a6484409482370986516419a83a5075a161c0d88571114e4f340a449778b9a17d40cb4975a64a0f4a4b1c6bb0c0a151c077c4f70b95035e077822301ae255e3b98351194d254694594730ba51dce30589a681af18142c080d7281e172c1fa89430ee6484408280ec8ee7181411180ef0b02035c2e58943281e0fd41fd853b0ee620f419883d281af088c07789510d76008c06b477383c2458cb7c824081af181406b824b05da2f640388773005a53e42e5895388ee1fc206bd3a7281e18142e583fb2da251cc2e6824103c20cd41d583ad01ae1fc24a8c0ef0d7618142a8888987f2172a31cc60b11122cbc57a8a412a6a2d32077d40f11ee0fd41fd86bb0b02151c0118605128618e4077815b01da2a7449d86bb1293151c0ce40efa81e250c0cb80ef025203b2077c1970b0217d40cd91ad01de4c0400780c1017e0cd4148826d0771250e30285cc8c7323dc30286391277489498086768c731aec01188f7281e0fd431c93a70b02151c2fa819c92674eec5ac4639846e18e23b9c33b0ee60ce2480c5912da9130eb7384bfa7f20f4206bc4c3097e035a47bc6050b9522263058b6a8ee70784b734223a81e181435b95dd2b42015447b86bb00465774ad087731112088c30293c12d023362444c0550d6e503c30288f700aa1adca0786052cca0ffc2a383e10c02003c8db801503311dce35d82232bba568402a86b70046503c30283f907ea151cb1a95fd0a76094400787550b422a343b9890111125dd484b4901abba568402a83f5281e1adc30295fd04a200c429d86bb07f2151c00781090eaa1dcc0cc4223abba568402a86b7281e181411188f7a15257f41288898844723dcaee95a100aa1adc30283ff27820f843008a8d2d020c9c9d1822291ef5774ad080550d6e503c30283f52bfa094401881092422090423b827691e30fc4314940491df0e0c5fb48e98716048c38748e389aa1644b618c430232053c0c948df869a307a43ec3c50b71116e22d887d07020e345ce48dba85a0cd246bc8cb1f61234e57a834f134d22b6456838906fa2b3a467ca1d1695232e507834f03fd22b6573837f1595229e05f968e913f082451d4899819e1bea44ad3cf104d22460ae8334911b285c9f148899f4a379450743af875e0ec406b4883867621161768163020a0c3a0a0c1411089056617a815906e521f61c3845a90df006404b8bfa90cb53ec262867690a7041c0db485185ea0e94abd91969093053cb994845825e00c211cc4d504710be617c96208c9b164434b864c8db71894b51464d8db619343f1483d8eba313a32bc3930b2232e2326c6570c9a58023f6c4d502461fb4275483b8a761a521b0c381072e59442c681a106c120deb088bbe9067165c411481f8c8a191c06b47c98f92157a3d2c13b24211e760d4865a8ec3162c2dd40f1851e0a4c07882e08083103c1884015802a0102040c01501011d5600a8e5089bf005426f474d802a39f23a4c0150e991d1e00a8bea8e6b00543d244bd802a12f2399c0150e8d18e600a863886f300541bc425f802a097a0a9c01502a5098e00a82628e1b0054932400b802a002a381c01515251bfe00a89008df70054b2946af802a58f232dc0152ddd196600a92f48ca300546b345af802a45aa2b5c0152679150600a950e8a770054a284491802a570a232c01522050f2600a92e485bf00545d242a5802a46ea124c01523d1052600a91bc81db00548cf40d7802a035a018c0150061033e00a918a819b00acb4d40cb8146512c02685d0817b24d407882de80cb0464903406384ba03b2030c6cb2339017eabe860d17c207ba00fc10502c5005606583c9054a017c00a90cd238a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1844b73430b861604a47684f25a45e48c41e8463987fe131c31c4f23a17e105c8624eeda82a0c4c09b8eec9dd70c4c09b830d05e247149a98eea9e27131ca038d8c824b297c09283ce8e971d2c1a94f0b8eb22d4a3a5cee10ede1cdc3b587130e96494ca518429205d3c26c0e83d29e0f2eac1768e8a91070bb435b8337075a0bb435b88829dfb0114776d70723593bae2e883f528321962768c5ed1d3f0fa48e184429d3317b41f4412583360494a81479384764af415883d28dff08dc37f43b79d3238ca01cc03906b23b143b580350f263a7c77583b71dd900e601c8ed09d3338bc2088e309d2f0c3c08781929d0f0f5c1e9847d88fa483c52f447d846e08fc11d82b105ba02ec32c802d017e4af43d98ea90b921afc743816903260c2c74b86950b0e0fac23e471d8e3a10a420e90ba8e3b1c748614de1806e00d40024ddd9bba37842088dde9c7f3a6420681869c7b38f42088e3e9da30d643b5877124a21bdca748069268202a47688e9d2a123b4a70ac175063e3852773c1791dc33b74b6f4447888e5b7a073c3590ee21bdc034934101ce3cb420b8f229dbb10a420b90049d8b0d643b886f729d24d047624edb81ba084273fc05300aa0c4a6edce7f0ae137566ea8ddb2636375a763c43508463cb2762cee1083a3b72705cdf71c2a4c6c7054e8f896a3a3a6b6d4b32955288e07c93609427288c29c851f1425288e51185271ad93af6946928b06253aee2638186820304048ba91050caa459a0fec0d5018650d20eec1fd03b93ae60a88b5c9d530f5cb7b85450aca4c045c04e9b895e34da74ccba307ad07766b58d990b2e07720fed6a103fa077274bc6bf046e1d5274ac0d524f93a3eb3a86649d170c34187805123653a1e9a9921105da08dc0c683d32dce0cea741c417208d2efe2e48bbf061939fe38883ec9cfb0bbc90384f189e21a5264cd48f0476230e64c83128da30f5c1e986d10562230a735c3f1162d39861f88e5188062c5a70cc6a10d4633ca703c6a30a424a6a50eca1d15d133861e1865e994733846518bc883571aec0d54df5872e5502063c08300fe02ec06382e105210a7e259862505425dc4a8d8665298e0a7c0f2924a9be3020c03f829284bf511c11d825f026e523c1fa8d6684bf08ecb2e823b288e551c12f4def847637b61868de785e60bc42e883f507f600c26f2c5310a4a30326e9c70b26d20a526d2c3772f060d726c6ca3301da17326b3c541061933fe50f84b313f133be1fb854099d348c4b089392972b2c9c8188b2897272e4ca128b9499c30e0c1c28b7e94a30e1c1c28a50930357044c042d5a88e42a42d385d307fa0b523d4c6a30f511f5e35487d6999f14848ef4a9386fe2a4a54fc3e5153d32de01c94e8994f01e474d410f8652043a154c52d05510cbe197861c88eb1b2c23a4ca580ae48ca053c1f5014d2f661768bd8859b1a5cafb41eb86f60b32003c1eb000d231eb0e88c688d318a42344ba99d8a1e0225ed40f09791abeb0e86ae8b5f16bc5d44ca387122e3a4c0c98114d5326602993389757521cb71816495332eac1c68a988997126c26544f58d2a4b0427a96e497ef14942988d46975f136c0a04177ac560e241c18ad0820305dc08048ef91de2ebc5fb42e38c565aba145c28b05c52e061e98a5faa0607e40cd4a49970229241bf8a5e971329b41c68b88992f048c8184c6f840a16f23cac1030f293146a96952898673d9475d976d2041305e08f89e083e307c42c6955696272c4c51a838514592ece5d98c0787160e245164bff94620e345664bb3945e0e34565436b86d607d40a6830e97530c34189813d0a812e0e6528ba917651e1ebcb87872b362e0a5f5d293166926be4d789d080830bc40204b81871a0e045c04be1805a19620a4c149051d2efe1fb82f102812ef65de8c9906922bfa5decc9713352e965d283430692265a5dbc54102820c3a5d2d53915c92e76a6d8c2a970b022409180048d0b1a142744b13871a0e1c5684acfa5921b722ffc66f29e217fa3f6c38b0fd92a4e1c6838914bd293e1d4849094670fd42e5488da7fa2232512c109028928761be8b12940b044419c48f78c020f84afe44c587ee131200ac6270c4a2eda006c0150af60032432d40f0c0a42a4432453580121872006c00d0a6a18142e586b711ee4d4c11b82ed281e1d1a47bc00d11ee14d24e5c5972e5d23de006962311ee250c30285cb00aa1adc4e583ff07c21804007800d2c4600545028ce907a60cb40c94a058afe23ea4e5c57d002923de1a79640802b003400a853491af0344461c0bf05b9223612a82af051d14d6306860b16e50de6ae88ae2822b22345a94015a81e181429a85a70b96005485484c4802b18142e583790d76151c00a8951022a18e61f087f0822b1aec2a396350c0a14d400a89510b9a08f4b9f85a706f21adc18a940f006214ec37d81090eaa044408a85a12c8e235c5079051203239d48b2803701ce4a4200ac6bb0a8e14d430285cd047a172c2d386b7281e18e41f08601001e00540cd46398d76151c30285350b9a08f42d386b7281e00c429d86388a6b14d417686b7281e4d4c11b823f0eaa2a3447b92c1153e4842432d5fd04a213142e545358d6e18144a192272bfa0944b3444c587fa22621bcc00d0c0a172c06bc477098d0036006857b01ad0b560a0837881af003430280d70b4e) (ReplayFast.packedGroup 6 0xc117820d049a4d4c908824b05da08ec11b812d0c2e220c76885eb0d6e0f4c1d29642849b000ca47976f0b5e09340c3801d005a00bc10686171da20bbc368424d800615fc001820d0b0a131a117c1330339084e72a8213084e10a473b42139cda10bc8b3420d8006074c10686150b0615fcb3e420d8046000a0e9c1330be5051630a8022825f18fc66e883727ed00fe4d58eb9161d000e00182611d7a00fa08bc5a10102283c8b240918866107479740818102288425889f6807f00fc2e683130006503c5df85d0807f000c01f805509fa4844903830f283233ba01fc5cb007e000c106809104c215ec2a795dd030e039e8df8cbd0c35024630a803f8006039c01f8055012100fe2e585c900060984073976f007e185c25e8237047e03645db83ed089a15ec30b80d90a9e3aea081d61108de187201fc23b000618442bd81fd1c7e000c073823b0c2208dc130857b03fa10342c080cb1e4a1aec5d583bf06021afc27c8e7d02060f448f284c7007d040e2638cbb007f248c06e83b7007e0c7c4d78ddc81cf000c073940f07ee04ba073c00301ce172c1768617097a2a32073c2ed2422483c35a84f081bb5b7c76e8e8681235dbc04840db8566084a062d22d097d028ea61844702ea3a1a01fc3b71dce00fa048c23707ee2eda040c4af096a27ea02fd61b142500fe1ac87710dee31ec0739341053100d671884131c5d001e0038e33085a42f2003c433084a38ba001c0031d7a3bb4001c03f0b9a0f5c00182cf05a600fc003805f0c7e19ac65e80350a9a1fc201ac0352cfa32cc2be85e680bf000c01f80070cde017c30e8cbb240e57cc67485ff0d723a5c2e5405facfa01062e286c6807f001c01f804100064e9c1eb91c5001100fe003800307ae19a401f92070dd900fe16b8051028a1854307847d020e042465d91970d71001e00385cd0006001c2f9812907ae0f4c01f864100be188437f85ca80bf020c5278cba807f18740418d8d0981001e0018007061a471417893a707ae002633483c10c39001e2f983d707a60144334861d0106088465d8659149e114430d40038006001c46185d0800f000c2e68003061a0bcc9a980071e12066a003c00700060c341788313026e0bcc2e886510c360f5c16083d3071e14543158eeb0c0a4d4c72b80090f62017a004cb7916fa12c43128bf30cc1001e0018313026e0c3417882f30d2647149a98ea907a60dac00394190ba200c432883f50c36161c9938570800f000c18686910d8203642ea8003062615941e983d705620c3417893532e5247141b58ea90d221b0435d813705e61a4c301824d0c8a02e41de86d1018a09d401883d9000e18842b887970b0e116418682f126a60c4c1e99729031a05ac1df8301001100e6200822e801300e41ac876d0ed61bf43898e0b1baa208406e803f012206fc70640078c321134baf40038006036c00480350a9a0bbc9038051028a041c1bb85cb07ae5bb408b84730c3603e400387f0806b481cb3e857d2dda172a001c00901b64f4c90381290006172c1f080ec800f00d465e400387ae036c903812900a200242e586ff0c3618ac310826f046e4f4c17787470d3a08ec6c680a306a605ac1ad83bf06020c2c16e8a230baa020405f87f12666151c1e9838f06da16fc00181d3074e386c7008ddf1cbe383c7318e5d020606fc00343a7883638447018e6f0f2a39a20e9c423086a3cb484190b5208d000e3f8851522b2074c1d380031cae017e3fd805f16f50e9e7048e650f2a384a1a9c0db240e04a400491f707a60f5c1d3830b8476172c16e86ff024b030c30f40d9a37e17a430d40098b9208fc06d92070012185c06c8a250bda15341eb8793030d036606d8237047e002430b8081047603640924081a40e0bbcb4086b70102465a06cc0090c2e036c177823f27a608dc32c83eb240e0c2c0b585c904760efc1808547031a16b42be83d707a6171405195f31d66045c1b680d9076e1d2c6ee873706a60c7c762474b876e1dbc3a54ec59bfe3a1ea5f8e009caf2d0c3fd8b448013036c90385c9047e08ec308800904de395c0a28a25005a1afc20583d7257a061a72bc6111d0d00269c9861d074e00223a6ce5729ba398a14cc03b063e3a9a06dc0db05325cfc1eb80db197624d431082dd237e03e43f8429981b60a642a3857d07ae32ec2f3d4590c410a668fb949107a60f5c74a8cbb05310fae310861d07d6179a23ec23b268a187206dc3d708fa32ec06d854d0f26172431091bf030d036e06d920f04761b4206dc3d305620dac23e8f070d7632ec3d983bf0602152435f85ad04760b7495e8f2901863c9411f85c90c222894206892301b6377439b835888fb0f5c65d847d0c2e188411b823b0e9a1b4223ec3d30c2211f272ad141226e10d472a4eb3a53a5ca41ea4e9780a62892715ce2b2146107485045ff8cd617fc2e545f39d2e0f4a01ad5fb0be60fa2001cec506b2000c01a876b0e263b1c8ac8eb329923cca499cb6b169a24cc5bb4e359db638d274cd7271d32468276dd0bf0852432a63dd30706a61dc437b93411df610a478040db876e036c3b7c31f1dc11cde63d876b0ede1c4c39b8edb1c15036e1db874b260e036c0718ed499433c8c71a471d8e3a0c7c18d8ff08e3b3284859448da68e0c4a244c48909190ede38e83b6991f323c94d4f29a4220bb419d8339081e)) (q (ReplayFast.packedGroup 6 0x1af4403880f0f5a1edc3f0846d09da070cbb847ef95da0fbc3f788072b012e4631386251721292e1c583891495301e5fe94db18011fbe3db8aed145e14c42b987ee9443332460393a70af6301c0a98d291bba28845868ae5160228c4312838b059a2c42510c5d107de054c4a186a506861af45758af7007e201c40686250f5a1bac2368a210cc913de27b85d09bbb59545794da58d0a2b2c51797570d922bea603c57b02a6301c694d565068634a2603c9431b4a0d0c6038b01159a18a46edc759162136960a98acb02a6250c3428da49bab1d645eb4da5945e363e1c6875915f5360e1f791769b032b5c59c8623147535b68eb8ada9a5314dc5844b87961a0d0c57b4a6b8d9a2c8a52ac537170e29541c48a6a970f0e341c58b8685431b2436582a0951f1b345474cc982a65922657c26d065d3266ac3834d1bc92aaebb0804f05451fbea6d96ff15e11a165758629159517be56a8629166d0a8629b8d8284f71a143f1424f8fde02ac150415380064d4c0a940f1a7fa093c078415382a60502135c5e92352186a0a9cd49177905060a9948f00064d4c0a9814104f61aec1f789431a5105060a9831300a6511c64c93bf04d605020a9d1c502a5083e12885ee82a717441078152954f094438c95c5195e05749d84aa3941619ca426c84d164d054e9a9815294b7332459a45ed8cce468c30d4541955618a452d4153a38a000ca0781530ba20fbc15a8541277e250c5f596bb06221a7c29881190bd9054e0018d6d02a61734302845b0d3e1b24b5d8aa3153214c494d4aa3a5925aec2e686050a621fec315861d0ba25bac5518cef018203542b98aa69adb000c5f54d378a4657d2694ce8917d65aec292836faa960dba693c99f20622682677c61d0c3609cc06a946c99d30834333818699830fc4b97483d84a220f263dd40f01da1742620ca451686022457049af935e4f1a4f6cbbd13d930b6094813700612f76372808c97870fc42018f20977f2b5c8188ad497732ee456d428b809a0a2a5dccad723022b625dbc25d17631104310451b973618a463042338a362682037c06f061a08cc5db429f931e20d414f89848207095c08181e095332a6456f862916812eae22b861a8a37146c4cf4ba39d222b42553c4c92cd92a8e65996eb04e52836506836f140527de4fb8bb90c4a2f0a54cc6270c4a2b4a52cc22f079615b2528c53f241d08be720822f1c79293e1368da4944b47e4a1e4a2391b617422a0c54107f61742510c2c12b39284e06981b49423165c1b549fb8be600c2278c4b509622a9a002cec32e3e0012135c26b09e127de31486271a6d26bebb0804b0545249ea6d8d0e8dd33b8c7878de31de63abc3748f1c82830fdc0a048dba5825332107d40f0b5e0c341f183e50d22083a371c6e30669230e46d83729107098c30e45f389be17ca41bd29b0d421a8c70c83511421187e253861e8bff1b243658d8e88fb11f45d8847d0bfd15b6a6194a3085215b2410c57917411ec6b7d93e503f20dca064cd2701924f923d3c3712f060eea12dc0d504b502460488de28f2f32f4b93866e8edf294c2058181805e59120bfc17f1bd606147bd417f830205fc70b417182e205fc0ba8f5282e33dec0b88fbe88631e5c3b784308f2f4424722842122191e56a5c95028f270ff4677476f885a104c723476d9f7e0c7c82a474b988230b23a3c0d5124d1cde2c58d288dff1a443c546fd8bb2175c85746ed8d260fb215ac2b5061519ae06080c30c9118fe31f84190866399a31fce73084245421b5c6c9251107c60f8836a8c735ddc21a8e7b1cc517fe1c38a58883f349c2e3408d811a107c2ff913b083244c2047c6c90d963212046c08d011e44dc20d912c8bff1094209914e8bf3034ca8145f388aa0fb22f6d49f0d79179e727911d083a44522d1ce4d2226107488d44f98a8a1592278d75f051d12fe34991bf1bb6102a25eca51153111f61c68385154511ce239818502ea37f2239cfbf02f2385a200c2ef0a820ad420044478ca2591221bd6fb26120dca218ce4b082e4442217d05d20ee1954837442babae1c3a213c6cb0d9a3302200c30b0a810fae65d853487b309cc29a43a78d4e17e20f8c1f11b12162c6ba436b83e23652163cd81058e1e9c2c58d7a81473b9c0514359933a18a43ac43538b460f5a185c44d0c410bc614c8ba2859f189474742b3a6160f3a003c0071c6902460488f3c8533035406182dc8427424c20e908883a71fc498981d3042610dc21584311ca50836ad694b3296e35b20dfcf771bb2105c7618005041a06fc7b5424da8da187a117c429083a43c2106cf7d082e3dfa0e9c21303a610b42128e7083a73964219913a827f10a4741403f807e12bc25a8b40807f59c45b640038006505c01f4003807e000c099928c807f000c2bf800303a600fc08bc5830a9100fe1068003045e00fc90786c30afe2eac348830f027e05f42c284c70af2055408b424ba0222f74702403f8006161412580030b0600fc106857f1cfe18e201fc0030b0a092c73f8003041a160c1ff83e1045e17249a991d902ca15fc263805f049a0204808914b007e26644d489a513421a942849220849b000c12585c90b064764117935302ca0552125c299049608340018583045e14f42bf9211025a093214cc24b0006160c117853d041a15fcbb785af005a093678982128497) (q (ReplayFast.packedGroup 6 0x8aa506c30b050a0f5a4b8c8cb0b42454ca8890d2924f5d24661461f8c3e186a46fc44d00611e7e5a58b4f168e1e7c59b449181861242463d1150bbe42da443c4b518dd21663658a8e908b5cd4055944e9063113c05b409584da4e646b180950ad5191e136939f0c8e1e9a3f7c59115611e7e2c8951a8f3b0bbc13693bd08fe5e0c01681b28e831b243658b688e3f1104a274719964a0d444ce471790b2516a383ce0721dd1a9651a835112fd0d7e12e835e8d072bac1a18b008ad307e42b442d584760b5233ec667218d1936354864c8317062c67c46758c4a50da31fc37b0d051476354871e8473147411c4569908a4dea0f3c1e70e2d159e06a896486df1fe45a142e98d521d02151c2e705d22bf203fd4e10546554403f836f1ac615aa27bd761003a15d423fc0b71ac6115a1b7c26d016e0dd49cf84a10f390cbe136939f2f06207c29a41ef8c5a07ba107d38108f23a8a0d5d68329f503860a980e103560dbc197847f0d76336410785d107fa0fdc262853b154e1bea107c1ab01c20dbc197815308fe0bd42e8820f098909ee29883f104f5134686c84ed29b60c1460d40f181e222321cdcd5f21b235e21b7c15301c20cbc1cd836f128615d427a86bb19f21af4402918f100e1f2c8778f8503161b7c3cc84d1078a18ac30d844123022caa27ad17d069a559223fd773110d0e6e2bd832e873318844b8861c84f71a5c13d88070d7a19f4b31427b8f6e09ea1b7c6a30d42237c70c432f82a6038464c85d107de03840a9894305671aecad390ef06de3e1214fc831053d0a861fb85d0850303a4a008dd92c2a30ca135c38f042b208cb33417394922a4c1c58a4c81ff0bdc38c40e18356503c2e8817304d60fdc1fe853b05661454b0d83d726d2038435b84f5033903862e883d726d209ac0b982b32c36145438385cd0d76185c0d5826b0ba20fdc1fe817305660f5c2e693690aea5b4449a82c102a655941f789430bda19a4169861b0c3a5d6452a844128da097423f832f04e60854070837916462da407f8a4681c31684150961b02d61a5c27b87e3102a1ffc3cf91f124fe1d5c3f78bb91ae6547c1cc839b050218ec31f86d91cc639bc71b80e12e0113de29b8d6c85bf008c30b42b3856606ac2e8826b07ee503c1fe84f30df50ace13584f71286054c0b981ab0b9a1aec2e8826b0c2e0ff40c186bd101a1e8c40387cb0eee0b7cb68802305664da416986690c365d74bac85670c3a097422085a10bda0fbc2b488ad17721fbc9c88d73071e19d45b481a1148d19d6611875904fe02422b4c8070d2e36922b3c5cd0cd218742e883f707fa0cbe1d28271118e0cd2159c5cd0d76174430b818305be17b4339862b2de61884197825d02e60fbc4a183cf071e1fec35e81531286201c40687770f460acc6b987ee865f567c0d542df8aea09aa159cc39184a302c8bb8c34855317748cb93fd2af20cd2135c6bb02e658d41354299983230546069677182109ae0b985d10b9a06ac0a986bb04d609d46e993a70c2e0a64aca82b30af20cbc143854723b20c5416f969f17da0aa216fc19d03362a7c4ba42b3aaa21744a07829527ba186c7ad881e853306ac2e6826b274e17440b9940f07ae0b449c082930b0e0b4435d861705320f4a154c4c712460204746901085330eb416f881f08a6186a135c5d10b9a06ac35d826b0046185c35b82b3053215e4154946d074a544c296c5eb0c350ace0d585cd0d7609ac01185d10566567c15442b38af209ae2e6826b0c1e032c2e8815311f64764b3281730356250c35d95f30b0e0f5c49a82dd26d20f041e980bf0c4218741c781b10ace18ac2a393250ff606747b88923132509ae2e686bb0c2e1744b3281730356161c1eb86690012186c2b4919682e715ec0b985150afe17440a983d726d223ec0ce85312d19099e3148625178905ce2bd817284335a34b33945b100e1edca6d84ed043228320b9c2670ba215fc1eb82d10b9a4da42b981ab281e4e9c55583ef02a6250c35d88fb0c2e1adc13583d3075a207c301974325c6134c0c9817284cf06ac35d82672be617442e685730551099e2e696eb04cd0aa630b966519de1914323946d04e61882133c3d72be600220d5c2670b060acc352826702a6250c2e895950cea15fc1f781ab0a5a2c245c38b0115fa2c0c31286cd06fa0aa2296c57f0a591a96133858305662c540d582b30d4a1a7c58846a59286054c35d8267162a008c159851b163217441f7852d0d7a201c51087b70eb215e41828389172514b65ea892728b62f5a159c2670b06250c0a98b150d76099c0118343056617441f786a50d7a15e42964b1997aa324c5cd83890eb12c562bf82669443322c1278c64924f2f2c1278bd08a372e4428d47ef96322c6c58a9177163914b640387b7184e301c127852c8ceb19d41334685924e3492296cb9d1829093e40686eb100e1eb4127426794421a14581852d14421a1466481531286174447d826728961fbc5188b01170a2b323f7cbcb14ba2dfc298838d0c523752342c52d1442054c1a18aed145e33244a185d104ce1a1456585311b1d1e0e2928b468567054cb26426785a62aac98c878304ce0acc9c0452d82a62e1c2e88a2102a6250c29687ef160228c4312838b160614c46ed47ef9286054c51085d115ca14b61f786a506862bb45178aeb0c4a1fbc6ee852d0966) (ReplayFast.packedGroup 6 0x163425b8b5102462504a1284410f6a186c66e918f0c56573c5ba44b796fa2d9c2ff8b5d0712229434d84b70c5216e62c08b42896f1364354858d2b2e482c1b5806103c6081c1559386839b017c4d5921d040a046c3ed8729039a48640cf9197164111d63538cb8881318e48ac427b9b8a370a0bbc177004a2dbc5798adb0c4e0e245ab800d0a4a1d645b841ad8d461a846b44177804a06b40bb84092a5e189c1668f84835b102432581ad0c4e2b8c56b8591156106b6204800d0a6e12d425b8475035a0b345a9857704f62d120d6c8ad035a2eca25bc74109562bec5718b5f0712381a255d06723b911d62ba8409001a1d042c18bb3059a381c5af4427acce232c8ee4409804a2be457083890c4e1a6c25a8b5d0a3e2dfc5be4255896a109c12a8cf508ea33ea12ac4b5178a4f7a0fed45b101a1bac303862d071e54543314025804a07f49f48b6c83fb00940fe825527d218f40b5829996b62d3c5bd8af7113a22845b980a38a5616443cd8ad5290a20b43e187c5096e12ac3cc86df0f6e1f7431a8a910b72048c923402583fa05ac05186bb062a0a645b8863d04aa578456d8627004a2daa14ec58d0a650a6612a84b5014618f414e82990c4e197a14ec52b0a3e2d1a14cc64b05b60a742048665070a0a64304881716462dda14cc385058612d432591870fea1ff48c787e10b7a0f1438086990d360a645c84701896a192c9ef8dc50aee131a332c4b50cbf197c56b4409896a05dc3a088170ffe55c493986eb079607c43048664853b206414e84090c122cba204c4b508121e1c5308b8d11de529c1c783a6881312d42048b348cbf2b8c56e83d98b2214ca14ec4b507b22e3467b847519f9009631686a70c121b24380869916320daca0d87ff0fc612e43758a750cbe247c4908357053a00943b547019822339c34d87008ab35b442e545338b6e32c4ab644098d922f1c58c927327be16441e58cf287b312d436484090c1223bc1ec4409881223bcb52972c88131b2458c83d983e249ca178c79b105909566c381fd984e4fa42c181fc843f087c4bb41fd8d6a4a7c0518a6b0146202c1a5862703f908a6299852b1b1d07f60518ddf10162fd4530822904aa549c0fe8209040a299c4f542558146202c11486b514c205f42a486c51b72181458a42298aea33bc530977517ea1b246f185a10b1a36eca1941fd8d321a6c4c08bee814718f49f480a32be60f4c1d58cb30a69069e1e788d727f22712051d3e90145033670785d08147028c35a94432be60f4c1d581a7019a1ad4194815b1445069e2e8857702c759941ec40cd8d6a14d406685590451028e90785490aea07f41e9920f017210341eb82f126be0efc35d831502c64efc12a8923034e13ec0514255941e302a0b1c3d3075a05840fe930f02c600ac8f2861c819b095406684089c270fd41fd853a9c1f483c41dc6b507fa13bc1fb883a87d724d41f5423984722d42706cb33070e2912705cb6f16662df45a88dd516b9195ebba8b6f16662df46b6805f16ba195c5904a8f8d6e2a3a702c9ab16de2df45228d3716b925b626c806090a3098c33743a583422f7cb86862b0fa61dfc4b642a9874a0aa435b88509bd74ffcaf345dd82462d420acc2f502b217741d286b727fa230a4cac38b2be10d2e4ca8acb06962b426f2cb25133a0d2c5754de393462cac1a58af09bbf25fc517834b1469376e6c78aec8ddf1bbc3da4a4d8d8606345264dd598860f149064a4d85da293474047018d920e0c3804d579aae2cba6c7cb270696267a5dfcd8f15dd2c565fa86c9162a1f8c5df8827165259dc5974da5a52a331a6c7c9a106962ca26b6c6a70d522d625facbf51669287650e837b07062b9a58acb151335356e2c886a92532482a6abc9a706962bd2591cb6b16b22c8c5a64d3f989e48b49f8833901a2058a677d62f19de0d2c694c51f134133be29c899a962b268458a89ac94d72694579834b1659103e3648a6a8313103c00fc01f2dce5564627401f86720cdc0c4801e99c31a9c3548d408ebb1ad401582550eb933264cf897f00b2265a5fcc37b06fa2fe264cd5f3173931be0d0970a941328246ab8205155d30d61638fb0984f15249074c2386ae495c9294c0b898e0d5c04087712122429473786f7196d028e0518a0e980f192430d8457005e0f625ecc5a1058e131c4e3805f0a9e45924e2c9c52c6529d63fb882714e92efe36487e3104e1fdc53a8bbe978b0f2cab84bbf86962c5460f4bb98c8a5d525d3cd3f17d20e2c54a4b9d973a2e2c1bf8be8973b0e241be8ba69727135447449578d92255a5c8cd411ab62e1625a82e896ff1b24a264895912a1e62591c51716291c06353862d0ffe1c04a0d4b198d9218b4a0e487d8b2221f436f4a758c5a29d258ac6a90b221b24b43959694cf1b245334afd895e4eea56ac52b09aa16449094a7599c255024e3d1791d36365a371c15b0dc629d24e1cacb069e26524dfc9c3138e546c4df41bd837a4aa2516cbbf15aa048c5164ab195be2b6c56b86a324412a4e1a88d26951f57140828c4e8f0714c43c1490195c62b5c56d8901145929561a68af7230e2b2a2f8ca4116b22bd464b8b4c8487144412196c082171adc1768bd91d16042cae283390bd617c4ba14a4da45a0cea524c69f0d462d7a510d42520622d52115c9a9069e2bda0acc3a502b1089607f82f7044a)))) (q (q (ReplayFast.packedGroup 6 0x1ad451181ef07561d720bec0cd0a9205f490781fd035b090c5ae81ad0f6e1f6c7024219ac76152c2d08639001a08620fed20f0486003411588d32cce12d40fe43ed8e9a1074214912e819b15d406642259ba60672066c0cd00220fb411a822487db0044bb184911132131485480d907da1144154c3d307ae0eb432d40cd819a004422582a908bd12ae11a85d089235d8c067445f8c2e169c85487352152169c2c085cb049a5d8c91f81968553033400882a90896185c2d390a90b021cd485485a70b96258c126976309de1b8c8e1444b8aea033400885a1088e112c35b854f00be21948b8845f277e03845ec445faec6172411a8899043651c2225c0cd088e112c2d0861700be16048b8800d17b1090e1218b6e889703342a7444791960b1a066c01107a60f5c1d5863d019a0a1429a439b8b1a4814a1243798d92381cafc85210c9e47721accbf92b162fa21a6c6cb0ec10cc626a84030c5a1824354955d0726209c41487770f8a1f9c3f28d730a1e4bac0d141ef940a1a52050c591004b12d4299401180221aec0128023014102ce2018cc08143028400883590d763e14530952f0ff218a4877800d0a4a1d62012c0110142026c87786a3004a1494abe88070f6e02cc3fc966b0af6569a059c585016505ce595834d15e102ce0508a610022026c87786bb0a4a54bc313800d01650286008835901c2009435d81730142008c2bd85f5244e326c1eb9301032615cc271897482e700942bf80252be605cc008800d0af61e0c1ac8a990eb22d7c351929b0d9a255c43b8502814300942bf801106b22eccb3389c3001a07bc34f86c9253602843148aea83df004401285310af65a32008c0250afe004401281ef2dee2d745708a610afa15ec1b78b510c520cc21a5cd9f141616aa198c4d51f0a1b241f88519280907be5308cd917ea0d2c35a86c114a24fa436486050c22376c405862720521fdc6ab81ef02c715f46f24011804a15fc012801102c615ec1ac83d7066217441e9922719364c042fa80df06674c940c943318d6e476447d9369032615cc1e9832911b5069e57c8a4511d22d420b1c02506b215ec0b185f511f617420b1c1a7004a00440b1835905ae57cc2bd857307a6064c0ad8331065218d451142d7a4ce4d9c2e84239add656ac2e8802d088d058e0b181a7804a0d6411c83d7034e0b7211cd5f3018603042b98c06834f0eac1e94163817e1242008c163004a32640d38825028e08e42be83d705ae004429e854d00e63e0c0c28df2847305dc4d58b5d16fa1b2411c8a44834f15ec0124163804a15fc1ac80252dee29440a3920f0a2a4fa431e86b502c608b40d38c9b25160ccc1d6870905ca248c664899d07e2267a0b1c359004a5bdc52893e90c7a05841e983ab02c617421acc57d00490cce64d8d3e84ff12c458b4011802226e20e6c60903dd02861a7838906b100464fe8147104a02840088990835b152cb1d8147104a2a445048f8282ef2de43138ae081234a6436f4025839a024413f817716da00940d6427f8a4a2d5a0d6c66516d606b4011800d0d7a09fc40388050f6e1f041998c11183a524cb3581ff0aee2cf2199cb4b16ae325c51f427f8cca06b400686bd100a1f045ab8b71198e15d45b0424395e60d3c4d2409b96620d3457b4091839a14dc0068025066619940c186bd101a20143f4918f0f8202447c290ef2f0a1b7c2018591071e090c22f4091839a003429b83330cca060c35e880f100e00940118685012209fcaf98173013509fe1bc87e104fe24ec2c8879b2c122ff213fc6cf0f6e1a5c5168d810c521e6c59b409b881e4a6a048c5770666073429b839b039a00341998665004a008c34285470d2e14dc0c186bd100e0aa40b98cc30fc61a842d08805231e1f2c3db80e7013602442fa81972d6a0574220844b0985024629b85cd0ba20fbc1fd85ed012254da04dc66501ce009401185a1039a151c0ff91530be2100c57740918a6e28b483384ab214e0b5c9b4827f01360242350c5a10a6e086446584270822039c8a946858aea073429b83330b020e6e33281cd01c2489c205802500460aa431a821f0735130e12484ab16d246045af44aba0ce12acade93e28737599c2a7897111a50cce0e68537001a05dc01296db0d7a20343758a5516621a843808547066615dc07084c3098e03642e49415030d0cce00685372db61af440787e1100a463c40387b70b420774b0491710b6e03648a9833308221a12199c6b722a6104420e839b227e39d490b83331c264da41c7970f06711c060bb81cd001a14dcb6d86bd101e1f842ba81dd2c1216045a046a182ee073400680250c2e1a842ba971d13dd1a8629b96db0d7a203c3f088050f8216840ee960922e21a842c085468d4334cc68d8d39198e34920e6c1cd004a2dba332c6b72bba183cad088f700aa4c4232fc713102118e64128147186918d691396b5043e115c44880d5018632cc44141cd804a2be40e68177004a2de45708b7d00460e243648a450c6a2d4422485771685112631484488c6b15d40e644b78a3e18a42578b7e839b00940e68af886af10348a941cd82ee00942ff8b7915c22d9c5be8023148a07345998607041216341c4869b2daa47bc3ed8b430f6e16045a88123284907360118a4516fa2d9c2c68389062a0efc0e6816b06ae1dac25b86078a3e2d7225bcb7d16ce) (q (ReplayFast.packedGroup 6 0x13aa07fc00f002203fcad095dd046a08f408040ff8102003c9f4808d041a33e40088f8502e608d4bad80fe82e7020400793e919f205747c28591011a1ab4201820d002216041b784af2bbe21043ee838f0f8a14440a78963066905768778b5c81ff250c1b780e116ba1644aef87dd0f42360c2e8400f8022003c17b8235005602040b986b704a203fc627833b066e09a4132815d077105ce00780110b4e185c35a86c30022003c2d38617095605cc41d966482e7004400785a705ee08d4015975b0c2e1ad42134111ab4e2d42084c17316cd00ce1fa803102b604240cb400f83de00cc35b82152c0602041068cf90222062c1b784c7034a00740e086050b9a172c47b800f03a5070604d86251f0a12d410b81c107e229920c5c08100661adc10a960303de0444008818b0b9a172c47b8a33001e112c0ad8222831733e404d84b5041a181410b83ef0ba203642bb85a10316454c8b284170dca39d210bcf8505662d749dd8b50842b07bc019863d0a8d07be01986b70222020400884911b0e33e404d84b503de15d42c0836f098e18941068dcf1b9a2194acc8c510e0e0952106ccf909ea181a0f7c01100660444bb181010b96181428a80811b0e33e404d84b51f0a16041b78625038255d42ba818b23b9070604d84b5059a2d745bf869b15f104061fb8898811b5e145ba40338022020408881ef006658d42a3809b0c2e156404681c1296204045ee85d082034d9c912866b0201026e04d8b7883831fc406b820c811b030406a84cf011a4d9c3f8417d800a3ddc20881c102fa40ba09fcc2300d204fc70841bf896a52120bec1c128123dba054c03f00d202a41e583c521d502a683183c320dd01a65978b271ca22ca202bcdd91bc2015a019c6b50d8601a435a82f50022044401981ef042a55143aa8586813b4ff4b73837080d3020408886b5006600440f780690ba208f40fe89c9032605f4933406980220854034809d051256a40608534813b00cc2e84069a6e204440c6818f0d6a00cc00881ef042a174411e85870eaa12fc0df8a3714720fc40344033842a1ad4008811103de23ec01986c5007b172411240338022020408881ef042a476435a803d05ea1c0c9ac80f1009e0124a898293199600ca01ec011010204440f7821511f600f40c9880326cd00f6088818f26e200f4008811103de08548ec8963013a013c019409d8ca2137c30f8570806723ec1f7816b04ea0c54019823d00ae01a651b8a47147228ec57e8a3e80af376461980e9042e08c439e873f24a21bcc12280a900d100f6088818f0a2a5de412183e507c600749b88011010204440f7821511f60fbc35a8963049a1a5430d932501860b9496c809d194e08ac116803d169628fc02c8af2807b05ac01e8219148d00f66ec9401007a015c42683a3166a2cbc0518b288457131c1154243a6e20204008811103de08548ec88fb098e1ad41d584e3047a013c146822b82d60c54126932501aa030c1708243153628fc1158c4a848737643c28280845728ec2c58a3c842b044435a8215002202040f795470ba207f44e4822b0326003c933833b066a0bd4a98422b8102044435a80112a8e07f410a822b05ea56d405b422b82ba1ad42e8830b043e08ac9d883368457039c22686ec84530fb489c42199536114462541fd8a7607f210ac3f51c260fec0fe41ef9b0e185cbb190a900621cd40ad80ef032d05f600795310669044608880810c7a3362066ca6b045212d40668bbe822302046ab880b14d612d45df8cef019b0f645fa408180224e9c066801102220204b3284aa810304440be863d0d6e0334b1a85470102069400e89c9043217442e581970c0a053c10a95ff04561c2c9808f71079e0e3c06c97550be607bc31587fb16f62d7c55d8ac109e2333a115c17d0d6e033431e8547022258d404081a51392067210cc6b707c2065c0d685c90c020cac96041ad898e06b20d2c1a502122a720d2c4c70022069411e81ad81c2271c7d592ff21450696018815b032d02062a39635077e051c12181ad001a5a34115966728b6203440786eb0fc202041a7879b15dd02062638081137e0a7c0918faa822305f435b863d019a00442a38111034a086411a82f7084f15dc5114219802205f4066863d0a8e04440d2954700620fd450685d0842b003c0ce41a58d6e056c17c8223001e374c2e841118c7a151cb1a80112a8e1adc03881a50a7620f408841a5848628cc2bb86050b42111c10c86391cea10a421341118c7a151cb1a80112a8e1bec01884e1022206942d08447071e18e4006821483df2afc5578ac92e662ad20d3cb4316f218940d3417d819a07bc4e4802d005e05f400895f308a6031444881b108be50541e9801d005e161c26f833288bf17441f183e50c3e3a12062c0c51119114e0f783f50ba257cc1f5c3eb07ad11462c687ee83df033400881ef0c2e11441e483ff0b950f2630b83c888a3185c2a3840b0b9a172ca0a89528897169c01883c9847a17320f7c17d019a004435a81ef075608f42e888fb241e006c11e888d11220f4c28a94910c0a05ac1f7804f00920a4c14a82c105a20f242c3819308a64c9430d84d30c5600fc225866305322db2225c7f70ffa1edc3f084e90f3e2d4a1d5c53b07fe0eaa0f7c0112a8e1ad4008853b03de0eae25581fd8062056c17c96e7067107be2bb94910b92) (ReplayFast.packedGroup 6 0x1b24352845b10a620dc4bd8629177624045d640b3846e02342bd800302764a2cadd82ed0cae017c2a7809d11860ec42ba856906ba1684163815512f62642054c57d001e020411b8057003e160405480b3185a292400681192c6a1af440388050f6e463c2bb8a2129ca18ac08a40b3801a000c08c82ed1d1614f42a6928b14b6516c40387b7152605544f3903113d102a6007801f00ae160400181190afa382a04bccf1012d029e6768d0319ee2a94aed8bc319c5026eb93840d197a2a8a04bcb4316a22d7457084d511e1023611d9352803f003c02b86b5003e0bb40c48a4d26a5007e35a82ed0f4a484400f823726a502069a9800e80af484400740118006003e007857f001e0234008860f0afa15ec0b74011801e015cb7b808102ba023404d80970222135428c8f850d92029c008836f2782091cacc8c508023003c02b96f7010200442e583ef0b9a08f42d386a90d6e28cc709844b0eaa056c08483390b2e536c1c786ee814f003c02b96f701023e14364815d0136025c08884d50a321814053836f07e2091c1599574814f15f4007408d801e015cb7b808102ba025c088808d0d5a100c7c285190afa15cc1b7810907e2272a034c6090a3201a204bc57b001d0206007857f0022003c02b83d3010215f41eb82a90af6025c2e882850c8a187204bc6b726d223ec0c9832d177102061eb82d107a64e9c2bd96f70c2e0f242e591ad0afa4f0447d833280af003c040949100ae1adc00885cb11ee173411e8cd90af615f49ac832707a50206007857f00ae184466c8011001e15cc49381590c1e1adc2bd853d0a9a051c2be80970ba208f40408bb9055102062e8928b19b215cc1e983d7075a0cb4bae81b50101025e2e480e11a9e069a02bc00f00ae524466c81590afa15ec2e5857f028e2544a48853d0a9a4f0466c857323b2083c0db83d3264a0206b238f7112fd015e008805719b24e9c30b4057801e15fc02b8bbf001e29446ed8d5727d2202c35a86c30a2a18145fa806907e2058a034c62d09aa100c35690d92e5e2c5c3dd87b50b3a12e43d187e9231e1f0421d81a32a82558c2874057801e4fa4008816100ae0fac2e840578ae6058452881470d6a4fa43028275062a1724a39857d2cca476406281b707a6313c1c7832912460f5c168938100ae263c4c98985131a12c431283a6806716141b7400f80d2004405385cb07de173411e85a70102025c0ae8cf90d6e02cc007803306de160c0888afd1f0900ce2c085470065029e040809719f201a4007860f014e02a41b784c70b0604442a38c308153161400740a78102025c67c80690c1e026c25a820d016605ac008800f037609d41f785c91ba616141b784c70c4a029c6e681ad1b9e39b409a96e501160f94acc8a1d28a5029e2c18546812f18f4034c081001e01a404b8585011a05742ac8403004633e41b784af0136131c304914e812f5244034c00f05be1ad436193e900d20204008800f012e0ac417095952a61025e008800f01661ad404b806909565b9c17c860501521c2c0c88291014e076a054c0b30022003c2e880810af2161406682890152004425580b30ba208f406e40a9865202a206ec6b503fa56d431040cda7d2131c35a84ab2dce0be42a186bb02d60c5414880cd2d722fec0c680e714b2037401f813e819b0bd41b6940b0675025e008800f0af202cc2a193e90d6a01a404085c901e2374c17c809705620b8405f83db11b5025e35a8481052a599404b81fd07ca4c94054c1d9032501a600782df01660204008800f0d6a01a436185d10d6a02a419a9513031a4ae45f640a98956258a034d3e90d6a02cc0408011001e0fbc2e480f11ba60cdc709920f27d2131c07885830d6a544c302816b0a2a15e46618101019a0a6425a80a900d20b041e280fe819b05ac40b8a1d02020a6436d80cd167e18b45a2410182d60c545a58b71165a2dac58d8b5716da0cc457940cd902e0a6436d8b37168a225459c40b38102336435a929f0102355c66c93e91016003c2c180cc810302041eb936926021742040c00f0102004401180b30202151c0b98585098e1adc4a48773033604c41e9832926b212ac74f818682e702040808547001e00440118585098e05cc2e68951047a074a0b9c00f010204042c296350c0a008c2bc83d3088e09ac5ec41018b06003a059c00f0102004401186170b06151c2c284c707ae172c9b480230c2e16141e481d281030044007863d27d2524490786050a2a15e449380810b060f5c1e995f30b0a0b04168838f05ae03fc0598d311ade36546ac8d992cbe100c13f40b382021a640b98d2d03ba36446b586a7016505ce0b98625031612c41d3418b9ad230bc6628d7d06fa54aa0b9cd2b1a2e34846d295408203354c50b8d0b1aaa189424540ff81fe04040b98d391b3a35e42578e6082e71a640b984b50316189453483f127be1fdc3db84d083171cdc68f4173859e34d40df8d1e8203351c6a88d131abe162c16740ff81fe238c08081dd1aca59ec68d4101820207c42c6862d0d4e12d41ee8d1482030b3c0128d1881ff55846708841095e12d46874081822e483a007c081001e4fa40ae8cf9041a03fc08881010d6e57743078f8507de1644354889505c65cba080c00f27d203fc040820d02ba023408884d519f23e1456a879b0f861f14407882d0f6e1f7490d887d19d6))) (q (ReplayFast.packedGroup 6 0x3e408a807300b6392c12b9071030a00e4099812d1332059438e405b81f20454039825700da1c740d38999026600e6039825701f2045485980391c9601b408390710e3a3fc457f8a3104122c2402d857310a5016e822941125da5d4486f403980e6095c07c81152166016c01c90ed053603945ed907115fe2cd44428a350e3a0c849b890452822077c03386f10dee1be438287390dce08441658595095a2102033d4e9196e00ec84e910d08f2446421a85c9224500e6033807304ae03e408a90b3060241c401c81130d762ef470f819b26e25042089c0f9022a01cc1808257216641c401c8f1d26821bdc3b881130e3a0d52089c11500e63c749b89411011609d46cf933280731eccaf2909d04ea00e465b410780e6095c0368bdb056d03e60399393238a481ca8293d304420144083803103e6044c14280bf01f203d416d8189036615dcb5985750cd2074a0f9c07317b6481c039950504ae2bfc0f9871c856f1c7457f41f383e64cca147ca830c5a2a02039c07329c60afc15b861c80e701cc1da828f238a5b5c933819a851f5b5c1da8073238a481c028874704ae493c0d6930902aa26649eb9605135226b498789a70c5a435c18f901c81bb044c06e4073adae0a3c022d1ad00e6006402282fbb03a065a15dcaf5165e0cfc585428f851e2fc40689502851f538c0cd833084af095cb6b972905760ccc1dd801b235a0cb212bc28f066a159419a828f066e584417d962906761b0c36386b308de311c12b42fb822a0ce4b0882fa86772b2c566833f15a10ce6147960504ad0cd619a828fac220a3c2cf88be851f592cb0883332726045419c9629051e2e8c5704339ae824a7219bd6052a190cd6b02950a86670ed491891c4865b07e4196833182aa584c4cb432d801a297a195cc3b06fa3342194d0cf22de177c8a74327a1a2176c8a842538afe4dca0a5c6912d9103b6076814a83c307841294315801a5aea185c33f15d90506076814085fb28e4576811b133d0be628c9492812b565404a4149926a052217bc0232dd24e04a4742e585a609dcb7c849b0ad603cc54b42e384da14d2170c6ab072e57b216fc25d1762157a167c00d15f60d0458842c7853e0aa41a280031651037617780dc85671644936879885532bbc1a089a0853f0034582429996ba0d0c57740a981525b442059727005a0594125421384260a64211841b1c390a6684184351c350a4e2a985a0851b37ac9ff8a708503187430d91a905f909fe9d08752812b551c418826d273e02dc18586af08ca5d349de80952f06191c8c686fa84d7565413685d1195e02d455542698476054a132c00d07690956ba9956884a338ac71484330832389a123ccfb1a1233d42cb82288487003412142458cd20a1430e4243841a18541e9964a84672c3cb6e8af88463115c23f8a12841b021410a92d3041a115c06180d310a108ae11e82350061084e1098e22844b08ec111c00d2c9505865e88bcd179e05844de4219997619c210bcaef067e2c1210ac5cb092a51b4106c57528b107f61cb82e883df2ccc590839316f9070662086e8836f06dc2e8922526d219ca0dbc6e5260219ca0d6c00d13d9069e006816b26564a340b841a5801a1ae20c5c00d27c906260118615030616142bf85830b9609e41ff967f244d060e1108273197656e20b9c60f025d05be344835f092d05b631085671965058e26a8519048d058628b859109aa1e64b668827105a1edc3f0816d2845057e40388050f96463c422415d8bd232f20accbf71b2504fe110828507be47546168240826b034405f82e0822b4b249cd410b95ae2ca41618b5a821358443d382bb2725032606485c6820315f4ada80ff8ae6115a078c4350836391a06ec7a705624e4a066c0c1267d031657f8151165102a6206840b0186057a04eca2908062852040c6d908e5015e24d8648803f0fe42e9401187161142006d40f0019003e2bd95aa801b003435b800f05da0044ad095dd00aa08dc3aa8a8d153e0c3a008c00d001e0bb400f805700222a3404e8c2d0276020451993c0813b0bb411b91c5154d02063028011001e003435b8057003e04a409d82ed253e04dc90a8119011a30b43aa8e9f08c214b419b8603071e18ac040869714921e0c3fd86bd10122dec5238ae30e821bd2040c47d19e205dc040401f801a1adc00782ed00ae2a3c128801f26a601443aa8a8d153e172a00fc00f05da003402b8a8f0bd609445468baf021616bc230861a801b0274007801f242a4d4c1769211025a34fc35a92d7002200342228351046500369a9921505da48440968d3f001a1a7408c92d70d7a201c3db8d2706a22e5204ec00f003e48549a982ed242204b469f86b50046003c00f921526a60bb4908812d1a7e1ad496b853d001e007c90a935305da48440968d3f0d6a004404692d71b4e0b6c2a6928b0c2e16d472191052da2108c87c40818bfe10ac5a8401f801e023405480570232000c040801f0d2e00340c18783013a140c35e88070f6e40c46c0409d897a17bc785401f8102003c001808d0152007c23e80c5013902ce23e80b2818b15cc059c5ff012d02760078057003e000c04081191c1502060078003011a020405495bb00ae08dc00f813b01661c642bd80030276296c006928b05da017c2a78575018a0274461838f0ad2208c0aa8a0e818b516c40787e10b42) (q (ReplayFast.packedGroup 6 0xe24313881c812f0e5caf54031806209aa038c62704f501561618b34809f18ac12a404d87e25202024c3010445011e006981c801f5a242e6400bab6219ba004c57d0ae6002c02480550b960074004955508ae186c333800f04f2011c026823f281e03ec13181010445012600492af2aaa1034005827901c217440248097004629141fe8673009e014c007940f01f601c413181f50ae60f5405940978ba20bc42e6407185963dda007c009001608f42e8804f04f24c64b74822280170024005800f04a601c4b748615066101c60078009001646b48d380710c2a008c0db862b04a618149579555081a503c04b80e10b92037c00182370ae65a0c2e385150322196490392110302116c0538859058a323c3fd854081bf03842b98140812f002400586150662003c8d38071235a025c2b996830b8e06449034097801615ec30a8023000611f464a8096814f029c01680fe814f02fc4fd81b12d0605f40c885c6801f002c30a8009001e15fc2b9857b0b8a029c07080df04d60f5c5228b5d16ce2df40f78e931641037e07085ff0ce6503c065823901f6098caaf847d012d029e004800f0b8a19cc315800b0c2a15ec2a685bf0ae615fc30292af2aaa1034a07864b0b5a1724117856d04525cec0f280df019603ec131810114b215b411481e52e7615340b585150422091c053873b2dea1fea0a0d227256e541a080d5550006557c19040df80124abcaaa840d0b9208bc10f83b7053605ac32585ad04ea04041df80de820308ec15b40df84221d7c164401b80060502007c00b00124abcaaa840d0afe15cc06f800f0c3a186c68296f319ae0404218801b04de050600681148203185400492af2aaa503c13283af06d21ae4080401bade617449fe8d050c2a090c17b8cb32a0a55e4a9982b8801f15ec2b9857f0016185400492af2aaa1034a07866719d22a2c2e385c90732083c1ff96830b5607dc0fd80e1052a4ff415281c1001e14f400d819481bf00241eb401b91f627246748baa801700241eb800a801f5ba4a8281808017003400485cb0cee15fc2e286c70af60ffc2e692af0d7246dc0d6922503390026004818b02820b4ca6882490c2a183c334800b0c3a006c00c83c1001a037c12183690f21002e0c5800905a65344005800e8283002415b8248801719a430e8245256d00260c5940f0afe092430a860f0cd25d6400191bf034a006c00c801d028231ec5ba800b00a609f4004857304624f242b1946d05da3a544f2912728022ae20d2c2490cd218740c580030c2a183c16c826d05de282c0d2810085b30924334861d031632ec2e883e30af60ffa124c3030317503c310861b0c8219a42e685cb19760a1416c824913de0bbc2bd91d92e62062a16cc61b0cd217343108285126a02fc4f7800305b10cc61eb8222865b282caaa4321ad6a489c22b42f18ae617b210cc2190c39012e025804d278d0b2e5ba840316b90ade30a822285570034587423582d608ce0d680030225041e083800d018a2c2210ac00d1605077e40f939e820f041c00181de83e731942598c9283bf044c077c0c52cfa03bc36341a7801a2c42083c1070b06069c0d64107801a2fc408381f30416077c006973f14622c045888bff159a2c1404484b7095e1c6c6db41f383be041c0068c4914ee316462682050d9234dc29185910d5212bc3ed87dd0f5a1f140f18bc92e7e2e3c3148623204a19e4b5f8dbc83c70034b0941df835a22240d34107820e00340ef81e3111227420f1c00d0d8e14544f080c513b227542c881e3095e577c15987db0c561eb42e5861b07de110423341e3801a27544f08107001a077c06289d90a3e22244e884af0c4a0acc4ee862b2b66085430d40eb8d52164426a85170d921a64acb84bb16fe20741b5920b03c603ac3e3848705565e2c28641df820e069eb3e80c5801a03140d381df13be1b1c2ad86c10d6627844ea851513a61a744ed84032d965cbc2cb857313ad077e2be80c50afe077c0d389910d821acc4c6898908061a742ad89870d8e14544c9898507e25cbc2cb85731315077e06281df03e61b1c2ad86c10d66145434e857d13f227fc4f996cb018a100c4f8972f0b2e15cc4fa41df83be07ce0628107835a000c08341df83be1b0435986c7018a5cfc2e6823325160aa42ac85730b8a16fc20485971345077e0d380c503be26e4363855b0d821acc4dd89b30a2a26c434e89b708060fc4b9785970ae626d20efc2330d9207cc0ef4233818a26b20f9c1a7018a1a644d5855b133d077e314838d034e031440e87bd1356156c4d0966b133d069e35d81ad00061aec0628106822700345d28232818b069c089800d018a2e9458740c5800603120d3c113018a0d041a4800315f1044e2bf800d022628c42ad811323ee1b1c28a800d034e2c120e9c11d02362f32089c57f0ab6031400186c10d3a1b1c28a91f7022506ce3da918f0f761fa4304862d0dba0c6c2f24113868228bc57a82a902262bb2062c57f001a06b4363855b0d821acc28a869d03660d1451a8b29165e2c9c062943d0806135433f41b3801a2c1451881a796162c0c588815fa87a100c3da87c10fae15cc583411389aa50f40a884030cfd041e0068ba5139a1d3c4ef40f9801a2fc2078c5e701e2443c2118e4880e70bc4af44031816e08d411e81af08aa00c2033c4d702bd016e0068b868073) (ReplayFast.packedGroup 6 0x1a441878bcf0a3206740e1c70b1ee1023e36386150d861a4408c830f241e2f5c34d8c7d0d1e324c1238a8702460e2c638857b0b0215d427f8c8b18ca07cc04783ef040e1894a2981c30b75091e361869102320c3c9078bd70b06090460b8c7084831b0c348920f07a60f5c0cb81fb0562298c0fc80190ca6161466994ee8463047c08c920f037a2774117c3d3071e21240cb41618d861a4418796050d8e483c5e68bcf14ba2f5c5e984d50afe2bcc2c885170c2a2f5431696cd269605820e9c6c30d220464187920f03a608bc0cb8996845f483c361869102320c3c0e98123032e274a10ccb4b0c2a06f463642078b22162c6388575190907ee90782fb07a507de0068b0883cf2b4c1618b2483c359bc56d405d8702164436481e100ba147c33a405d83c2116425982110c6618c42d6864b043216849f78553045e0814103820100ba02e42d48dc703ee07ec1cb8db503ce36ca02ec49f0946372c6e4807d00ba5da2117c5ad0432078422c864b27de12cc6db421983c2116425985ad0b22192c3a142118a3e0aca0f0c1dd070207842c881f5072e003425a81bd0a3e0acc2db862b0fb61f2cb8682112ade37a464142119bd231fa0fac51f170907b628f8b7e83bb07b4ab781dc83db0e040f0864b0b5a271c28f82e9072e003463141e18b221b24118837883bb12d40de851f05d20e5c0068c5e83831acc14041bd8a3e02820a4c61d0a6a19ac0a4418b95e612cc01384d509b230a42ba8c12804f148ca414017804e005c120417d8c2a05f20c0c1bd263d03e60a2973e809f013c0c58996809f03e4027800313360e1c0c0418b81f2013c1c581818afe25fa07cc9ad01f226742be804e81f3013c00480970d92268407c8163133d03e62bd804f934226944d680f90466164402786b3134e028404b80730c2a25442ac818a809f08cc4d2804f012e01cca0f404f935a03e411989a5096a0284159804f134d03e669489a4813718544444073801a025c03981a50c26026c30a818108c5026e04b809b00e6069430a851516ee2d4c59a8a470d5a100c10485cb07de5cbc86c858b0f6e2da43ed90d50aee2d1204dc073034a18542a189510c2615649f4872507f2160cbba8213129a059c5bb8b11135a100c0a88fc280e7184c00681a5013603e430a81a5013601cc28a95bf0f6e07040ee8b03072a2c9a0e0c6a90b2247fc416879b16060cfc593407395ca2ba407c807315d903e62a180f88137069430a85150382150c16a89510136160cbba82130b9612a427d82e9240e04520e0c6a90b22069430a85152b7e1edc0e081ddad9643620e0c6150a2a2c0c59383950e46210451c84a90af25cfc9ec866f0cee0d2c65e8d9f2d9e4c042d141a5834a03be30a80ee834b069400186150a2a150c9d395bf0b96173400787b70f960fbc95b922723b60ffc3108577088246045a441a58c2a4fa4001851516222bec17381a50a864e9c5a985cb0b9a003c11692270fda0ffc2c28a46834b000c57d83411359025e0d28583012d067e0db8b78812f03b40e08a43001a2c340768af70716067c5b68097034a1a6c5ad83411352510c2ba869116f607745b2858109b2078411780ab00c1025e0d280970aea2d9204bcb1f034a025c2c18a4283c30e7454c41b781da016a0d8c0ed048e2bda0d2cb5b169e067c5b680ed15ee06c452181a516622dec94c94f683632d3c5ad819f16da2dec1358585168106960768af7077e091a09bc9a9001a06c458640ed801a2c340018b3103c2067c5b680ed163e47f45a78003166206dc5218209001a2c345ad841516f503b60cf8b6d036e290c0018b3111460d6c0d28119026e04a409d8b4f01da07b40fa8b4083db14ac0f683f1240507d612f82b481db03b46b341a58d9a06945bc819f16da000c59881b7148608241c38313061e1a44a218b4f0d3214ac0fa83011146462411f8400836f160c0cf8b6d00062cc40068b0d169e1a6429581b713521e2c90481331a920bcc58f86cd06f60e442c28b41007e131c1f881f5079608ec58f86cd16622b7c16d979921d6021c5fd41f5833e2d045b691ef04762b7a0dbc003036d06960fa80031661067e0d2800d16622c340cf834716f107861a289a8833f2dec0068b0d034a2cc41ca8345135215cc10c854516ca2c7c5ad95eb033e084457b82ef2a0a0c349f28a5f0dca107a018d40f0061063e23781e0827f063c9954083810604fa135c3f115f9098e006960a843f0e1410f4255801a3a22129c00d1c3d09260068462848f0034ab34245801a2faa121c00d177908f602d8c3a84731914ba542318a421932117c6c92c0d08a63149024843f189c9d6421d82f2385210cc57316ca15fc5218097834200345868b7b012e2d6a108c00d034a559a0dbcb31068a06da107cb3103eb00348bd41a58afe228c52181a5135207d4b7b96c90a8a2d6c586869116f615ec5a7857307ae0f4c5b281ab071e0ac42cb859905ba0cbc58f41f58006070602d8b78834b06940dbc00d161906961a081a483630d141a08b31034b000c57b4195801a595a0c5c9692c5906062c180090d821bfcb3e416f872605ba0bec2190b99050613b942b019a25349d182e5077904360d0942927950406315939e81ff00346ee40fb81fa2edc08640df801a2c24b498af281671b2c1bd86d70efe18fc3a893cb0b3608742fb40a78d36))))) (q (q (q (ReplayFast.packedGroup 6 0x68c2f0831f0d0e144a022c57d1671007600e8b71002a00143638605009e2d7c5a980110806146426a858908d65b12013c301241e00541a080070c5a00745b88efd0afe00d45af8b53148e146401340358682013a00ec57b16e1001e3258015000a1b0c3479605241e029c047862d006a102cb93840d008a00b400e80d3000e05a418f824b01d2066ca3a40e989fe06646724035811e03a407a80350636177c218981d020a3e645158fa281eb460c30e40e981d200d40a78121023603d4803414f83360272090c0f51c01046e21684211ff203d618e8259086103a618f85df200e38042168ff8806b328401a842d084242ea053d6050d8e05740c380db00ad023e04780a722ae450c20b8e78814f029c89984211cb5029e209842d1ccd023e2059727081a011401680d3000e05a418f9003203a109480b404588161034017825a802b58140228b6b0d8e581430a8b732c0a2d6425a920f2c0a00540478b770d9216440fa851f056616dc1c7862b0fc2029c074839715ba4e7c58e40e997321744a9e861c811f023c363960507de011430a8b6b012e12d4499408fac0a0114002857509fa16840f88fb116d6147c5ac40458af60114b0286c70c2a2dca022d605008a18942be8b3e808b15fc00a80052c0a2d345bb8b590d92010c1c58a408087146425d40158006581457a4011a41e171c5c080830dca1742002c6c30d22581408c830f011e0014022801518724f5c61b80110afe090457989970b22062c2c28c0480230014361869102320c3cb028011002a304c022851914da10149078027832e067453181c2802b03d400880050d861a4408c830f2c0a10142c28011000a581400a8d0d023e27e200ac011000a1b0c3488119061e5814202857f008a023c1a08a07145209ac50f40118d8e1854002960502321b0c347857b0aea07c42d084ff0b02160c022808f0d220c3c36386050d3a004461c8af3180a29b461b805d096618940c58be523c6265c1268d630c562e2430d801523463742008c1190d861a3c27f83ef000a58142bd857503e216042c18045011e1a6c0088027023628645148a27143e27e4365836119fe278ca2a824d1ac626da013cabd15522adc561898d0966136401340118d361b0c347811909fe15d42c08583000a58140088ac515522b0c31280e90712010c1268d6314ad00460b5869b02321b0c34784ff07de0014b02857b0aea07c42c083bf02420e2c0a78d951b3a34d46c484b30c4a1b2c008414f87161a6c08c86c30d1e13fc1f780052c0a15ec2ba8581011e1b2400a8d331b2236141b08ccd049a358c0ff8bc0802b1b0c347811909fe15d42c0857b008a0014b0280e9002a18941268d631a56077465440e9800a581408c86c30d1e15ec2ba81f109fe1a74905838f07a24da40ce4045800a1b0c3488119061e1a3cb0283bf1aea307c364869b03a635042c1857b0b0215d427f8ab31ad234640f883ef02420e2c08d93d71ae212cc312801182c216ea002d3d72c0a0464361868f0d8e1a44187800500222d1c27f96d10af6160426385c9010601145774083a6d20f5a022c30704a1004600286c30d22046418786c7241e00440dd814f16a60bf457683070356065c0ce8a630afa0f4c1eb81fb26e6011400c802d01d2020c1bb41ab969606f430a8096829f0044361869102320c3c34783bf0af616042ba84ff07de1d040a78b7115f60b3c5a28b690d360c1409093d7012e12cc312834d02c35154a298201299d053e36185750b0215ec348830f0d3a1b1c30a80970c5a06f45798b3d16c21a6c1c586251421011690786d3032d0046022814f000a1b0c3488119061e1b1c302869d147215ec2c08575147e28bc51b801127ae025a0a7c005011e1b0c3488119061e160c07a8aed0682267a022c005148e160c5a9400582c20014361869102320c3c57d4005829e01142bf86c30d220464187920f145e0474027819d032e298c2be83d726e64da47b884e7000901160a78119023e483c027819d0ae60f4c1eb81ab0089053e0a781d382c21b0c3488119061e2bba0a7c14f02c3047c02780f5a41e0f4c5c083d701ea0112048c79b105a02420a7c4d5011e1b0c3488119061e2bcc28b8591029e265c8f387c50fba5ada0a7c119045d023e907808f27ae0584103823103a6048c53d8a83029e06f453f414f811e4f5c907823102c2074c0918a7b09aa047c4c19605051e04640cb814f0a3215ccb66859714f9074e118820703e6058408c9605241e29e408d81d313a6298c0ce8c670e16100c073902a8463081c0f993d7011e483c2bf823118ce31b40de8b4a846315fc08c93d70482081c0b0808f241e047c4ea823113b1081e0f98161023258149078c6b0246047c540824113b507ce0b0869b27ae023c36481190d861a3cb02920f0b0615ec2c0857509fe0fbc0f98c771502317c6468c8718fe0e2c31284b310360d320f9c6c30d1e046490785750b0215ec27f858302c24f5c047869d0d2258143638b0907de1a6c36481f318f22a0c47f8c61190209341d280d5018631141978b9b03ff0c1c07d41f38c0a00440de8c5a802318b434d862509662c6400891e282c34f5c04786c30d22046418786c70c0a1a74b02920f17a62f5431681610af616042ba8af3179607fc7ea4161a41e1b0c3488119061e2f340b0811d03a6265c531920f0d86) (ReplayFast.packedGroup 6 0x4f2c059877d0cf24e72049c07900fa01dc03d80910f564ebc04e8916810725cc041893880eb075c049807512424ef417a82ef11f20cfc579407580ea01e403d80b704da4f8430e903706ea0a9481185b3207102d603c807d12d624944bc8961014e15742c687d1105a548447e82f528f60ddc1c782891382587c44d409d9212027449740a780f201f403d892512f224444b0809d94e64f2a048c07900f649fc048891d12ce4f2c4874091a4fe47c403c807d00f615742af891512521a2c64f408380f201f403b897912ce256c9d79397255101a677a8f4b0bbe3cc202ec007132d013602e857f00ba22a400280030a8a1454034804d132e216c08e8573276e2362026c0050a8a14542be80830ae6013441a95931095013603c8077023e4edc026886b0f7e1cc43a9408380f201dc4318843125a28943a9406980ba22a400285450a7e000c003884680bb017403488a90006020c00388388107020c0028543127e252c0488966810700142a1851500f201f403b80830fa61cc404e80b5127a47cc3a980a70b0a21a205ac0050a8601e406b80b5128d035e2c584d9000a150c04187cd0f8a145403c807d23e60fbcab99213113502d6b5683d2813b020c3e687c511aa23442c582f92ade226a041c07900fa4e248c0893c80d301744b7895d129e136403c807d0006157c57987d30efe547c58d89732be623e44a786ab000a145403c807d09b2165c9e895ef0f9a213c3dc87c50a86142c5a5840323b6368c44d405d80f201dc04e8005000601a402e8af3109e150c4a78b4b0af215dc43689310ea647e4b35405d80ba000c04185790aee02d4439886304d621a205ac5790aea219a041c5750aee020c34d838b016a251c495893d096e00c445a40b5800a145403c807702461d4c39587b909da2a44053c3f11259020e47288d1119a09ac46a40698006001a02ec003014e001428a805d1636231448a869b0d9201a405a890b0a86243441f8591132a020a05ac8c500f201dca1380838af2217a034c6250aee242202ec0a700d215e4041805d15e5020e03c80772a3e1dec3be87af0e5e1d4c436938f010501a600280b51696150c03440b5814e0174a8f877b0f5e4e3c2ba85771255017647288d50af2017442d40a7814e25e44b58911016a003447e40b580f201ec175839706ce1dfc41786df12a902a603b85d90bb63cd430c8b9e814f4fa430a93d9014e15dc0a040a783065ad405a820c813b02742bc8870813b027400188e0813b25f4364807900ee02740549427014d02a645d86290aee24da04ec09d014f15d44a2409d80f201dc3a9872724fe547c489808f906200c2042c00d10b9020e2bb886280d3001c427405385de0422008c5771655001e03485ad046a05ac0298005022e014c0348235000e02140024007800e0d04517887b00d208d40b58137096a00443ef86eb2ade2bd430480830c4a189c5758acb0b0215dc04a8aed15e214bc5734083800e0d04041408582d6069416340838cba18b457d4069800e0d0411a80692ade2bd2034c007068208d45798aef00a6001429f8aed09aa145435881510806143c3e187b7287a15fc5174007800e020c006956f1615001e0b580690106023c04e8085001a078c0038515059e2c140af8b02813b14fc00281e2811f01a40b581e300d2020c006800716120b3c58281bd00e5021600680850afe28c2042c08302d6041c0068a310c2a05ac02982cf0d4e003458481070c0a04dc31683d3071e1b742c2882b0e8a2c02041c16b022501a60068ae480a700340b58bf0808b021446f4035966629141048b6e804b2fcc3d48d7a803b3ac42828f30802b1ab43588b0a802314e444340058d8e18540018007241e2b94002800715dd001600e8097002a001c0028997037a2bcc008857b0b1255b441487c505f22bb200ec00715f5001600a80052c0a483c0b582a902d6054420185270152401ca438fa2800f1b1c30a8097000e014c01a4007a41e001400a800700a65814b68801d0af615fc1808147160a100c7d18527009d00760038053003a00549078025037a2c22012c3ef002a0014363920f13aa31d429c80250b1a31cc2bc8a7b0aea08140228c7518ce12d429594d8808b01a410c401d803a011402996ab2c0a192c00e80072da201140298015096a020c1a08a148107100c28f80d72295014e9078b810106001a022c007010601142bf9605000e5b4400e8301000a483c04780a700a6521c0a1802b013a401c18e831f2222169486240a79f4602761a0809c811f483c3ca8010808b001c022857b19c90116907801101061e5200ed20f1621001e003920f003a2c42013c66b0995007600a80070d36483c00e81bd008a029c00a862d0d8e1814361869d241e023c01340a78712292c2bf8b96811f192c313851b0afa2e5a022c64b2c0a174402280db28ad0116171853519760f5a013c6c920121f8c92e401d800e483c5824007a41e581400a864b000e16b400284b5003a2d7c28f840301ce040c8a58fa3218a055c9999704803b0054325862d003a50542e8401dac0a483c053808e800f0c0400a80050d861a743478341000e009c00e804501ea2d2c5ab8403036603a207ac3d726be13fc1eb8139235d03a628c95b6808b1b1c36180150682009c00e86050d3a00d400885892ada20a441587c50fce1bac0e680450806)) (q (ReplayFast.packedGroup 6 0x1d4026808f124a012c0008861122e4e3c31287ab0f5e49fc0488031120d024603c807b07020d9433d9518811f0134000807510c222a403c80770aea2464047890727b208ec464827f2a3d01d6025807900f601a49c6872724fe4f2c2bb8031110101a60008856809715cc44b402f80f201ec48893cb12490086000804d00f201ec42f93cb10c1007611d961e800322a4026857f001a00042bc8885004200340008885003a01f4017804b120a328c45888c111e6163434d84d900c218a42c288ec8097011419f88e4808b0e54009402f80f201f44b988f92d52253a010c8f5067e2362009c07900fa157494b96508003003400082ef061e000400981a924120bbc3d881090af22214010807d00ee01ec2d088971072082c76a8ee51da63b7c74e836d0c323b6477483250db22412009c00124120bbc442801d00f201f403b950506ee4f94b6b8271002604b409e8839005e40b475b8045013d00be10588968027004c025935a80030034000801d00f201f403b83b5005e01d448a88e7072a01a203ac01d000200bc1da807900fa01dc03a8905072201a203ac01d000200bc1da807900fa01dc1c98069a082075c78c402f80f201f4459890712522484475837f10021df43e8855d0af22472000c01d00f200042c4802f001a01a4459890711d60dfc40092a50fa901a6006802f0002162403c807d00f622049e583630efa1a0435587d10ac215e447a402f803a00bc00094e712e6003448a88bd12522e0c03c807700f60ed448283912e221dec3ab821f12f20624813820b10aa0cfc6a488e4805f0004a73807900f600bc4948915001a0ed44828391206500be00094e7005e0034483807900f60ed44758397206500be00094e700f201ec017800d076a239c1ca9032805f01e403d839304ca40ca000c07b00d200bc000807703ae3c0a034c069113600bc00e807527ee02c203ac02f00d2226c03a807700f6003430983b51df24f8482d85b321b901d6017800100ea024c006809081270e541cb8906812323ac1c988e680eb01dc03d81d700ea099404e8ef880eb2454494807700f63c142a880911df101a62ea802f00020074529806900ea024c4ad81d708062e7a049c07900f61644353890d193a246a034c5d514a600bc000806904ca0274315807b20b6026486e85b3016501a603b807b173e177c777809d24ee3be2017c00103ae007430c8093014e00bc000958f00ee3c7c7a58f3f014a195416d8f10805f466403b86132cda02d444d827300d200bc20540a78126007430c9199000201dc24a8099014e184c44d8a5300d1029e00e80a681270004049801d01521614066857925b902a62c2894c81270074049966d04e600bc1968762812702a4049801d00020b6c00e80b12b1e01dc05685b3015e01dc0528ed8815f195476b40ad80ee3c3478d86d9014a24a416188bc8153075c000409381260002053c4cf098e055c0608de925b9024e03b801d00ea024c30c81d71b5a36ac05684a91dd202bc05386131136294c0548f4d0cda3c541e58884815f02bc2c888b70eb6246a057c9290eb622f2056c61900ee3d0c2d98ee8814f25e42c88954812718648cc8ef7013241642d990d0800302b430c801d00f201dc0008ecd20a602cc04c904f016a02f481f8655014d0006056801d0126000415695b0800306ec03c807701323afc75b81db00023b2c2d880b280030004057807900ee0a9c6eb83cb24f1026624a80988127007403c807701263b2405a80bd207a40bc03c800d07960ed4475890712520e5c82140b58ce659b495940b3803a02ca049c01d012602ce0be80b0812701e403b85b30126029c339966d25663ada049c4b30af216140498938814f15e405340b180f201dc03d80b0815b02b430e40b1924225cc58d88b912d64f2c9d5821e815b01e403d9039094218ac3c0801d00f201ec81180750b6640dc04cc47101e6132203ac07900ee01ec4908973163622e464e93cb0d4e1dec44d87570c26087c4b5401d816601d400e8ca700ee01f403d8eff2b2a026478c95310e65026603e801d00ee01d404c8f3b0af2565405680b11e71026603a807700fa0074aca8ca70aa23c64059857903723aac0568f390132142479593152ae632f2059c5792b2a01d400e80ad00ee01f406a8ca703723aac79c958d1e32186c25280e91e55007605695950af201d403b801d01aa034c250849d0772036c05981b9174215bc34a86b50d6602d444d918301ae01a200ec0ad2b2a15e403a801d01b61e0403b807b0aa23be42c2807b00ee1e040dc8ea11e0646a45cf80e98a12026206dc0750f02565406d92a70521036e03b807500f63c140568f032b2a15e40588ef8816702b4aca807500f201dc7668ecf1d82027636c8929122a02461c8802d801a241200ec6190b0a02b4aca857900ea01dc8d4946d08ae00b405981b92d7202d404c80d71e623c9c00e8091013a2482048c0910fb2204a06bc09900ee02c479a85091d6902d603b8f1f1e2e3a94284894f12b616344a540b380ea2ea2058c6d9013225cc2c58966815b15e42d040a5924a25e41c98910813b25cc1c98b1a8133246c4ad8393121901d603a817b05124f62041c07900fa01ec490895d16362d2cabf93ca80eb075c04c8275014a02b405780b100f201f403d8579016a020c03a8093124224c44ae8b1b0c4a) (q (ReplayFast.packedGroup 6 0x3ec29b860b164a53cc2c68010815f01ccbbe800b0c56172c1f785cd045a003405786c90d2e00240078023068e2b345858b09146203ec3058537160253cc2bb84cc815f0914039d77d001618ac2e583ef001e01cc5be800f004611f4004800d161e2dbc522803515c20e54ac28827105e20b43d6878f0fc20f341608677095216f411485b92cb501ce599800f81d2185400480b9000a4fa428a80ef2c1e000c075800f27b2172c95b822d19360fbc1ff858500e6298cc0e8375016202cc1518059015d01ce05c861501de583c074800327b2326c2e5800f01d60ffc2c2978700e65d3c0c940cd800e013a05cc00d27ae1854309879700e65d3c0748d9f2d9e0024325977d2b6203c410983c5019a2cb205ac0b9090901ce30a86c700e6185433b89cf00120034392854907f213ec4a681671246013a039c6150cee12a4338862b001252440c78613281e01cc07992070d82024408c81290d3a0f5c3638d8d0b965df428a9727129a0fbc1dd8933016a02c427687b5231e1f0407a840309aa45b428740f5965256145af40f38c2a03a4338867701e618842e591a3089e1b1c2a1945881e718644f7407380e603a430a86710cee02442e182370cf901ce1eb861500e503ae91385cc81d302f42e6823b274e01ce004864b001a037c363807301662ca419f80b481bb0c9c2ec85d72185035e5ba8b6f16fa00d423a40cd80e62ca2059c0090c9602cc57940bd8c2a4e9c11280cd1be202f406b40dba74e088a06bd3a7056d033600680e1019a18549d3800904460aac59980f92dd251148e28035058209740f58b20819b03340708615274e0024111965901f247144f283b508f200d483740cd8c2a4e9ca47822280df523c150879300dd02f66f393e681731bf446340b58012192c5828073161102ce0398aee8017002c33840b180122d2c3258073168d02be51f81a5147502b62a38eba81534a2ca3985d08003000407540a78002329202acb7b00aa2b8a052c66b00ae126c1cf8964814749fc8f881a105be4e4204fc8bf044d027605f878b2412208204dc747017102661da96d701b9024e2e4830c8123510c09d93ea811f1b240b1408d903e077c4ac861c8113150c0024085801a333c2c084af0d05020e0de8b6880fb0004051407b801a2c1a03cc00d06862c1a03bca03068231a203acc5d068227d2034d68b15b1019698782bf05c63a52026c5dd15f1012e0068902808b0654576403185320a7a017c4b30c4a17442e683ef0c0a141c055941c805b1a6436b4021981229c40448b8a8003003443f8001068e22140068003000221fc1a18878802709b404a8148800300040268884800300040098874800301a4026807700f6003401082090406225c41c80010e5a1d5c10f800903610006454854500d20e1c0098001009a01e403b857b111e1d4c0e888790232481c0ce8197076a045493893711d810086034838700f201dc0e788a9009a008416181b100d20e1c03c807d00ee01ec39687270eae47c4016822d050618a444585770136224c9c4888e805b01ec006887f0e4e49fc8c28881067e471443c4021801a21fc034838700f201dc03d833f10f222bc1ca81eb079a22043c692070e5204640e54013806222a4000804d00f201f403b80130042259c439892912e60e1c01689472712135c3e987c90e62080c3a981d110aa239408c814b061d00b600980210af625ca010c013006201e403e802d12ba008439391f1005d0086009802d00622574026892100f2008458d83932bd6253a010c013005a00c403c895d00fa0084017d3d1129d00864548013005a0084026892100f201dc1c3803103a204649038af30d3600bc5a5951723e216044988a8912d609b423f861525a61882017c95d009a24841c3807900fa01dc272938901061f4c398875303a20194579402d804200c44548001009a01e403e8077001200bc48e8925005a4e243e987d10e6220b43a988c9011a15f400e879d11d6226c6fa8906805b00240268925006224744548079123200b429f8bdf2c0a18b444d402f91520084018951700ea012c017857b127900be03a8387001200c4000804d00f201f403b807b0d324e2426b87d323e20434398877f0ea607442be8119008a2a24017879d11b901d61c380090062000403c807700f625842bd893f0d3215f44978a890c4a49fca1393cb11b2243c11d89ae809701e403e93d10fa220b42cb84d900ee01ec1c3810d2a422f7c3e4862b04064e7c02796f711cd011603c80770afa01144848753240e2332022c57d0af624aa016c04d1235008601687d1001a0082016c031000221ac03c807d27a221a2010c00110ba0134430877d105a00840809584802700c4000804d00262184439886b008a0212009c031000201340168381070e0e2c4838929123a23241779395149e0e3c908801311d500b6026804b00ea24a401688e480eb00c4025807900fa01d49c6872723e2157446c833f001a23d203ac0311152013403c807d00ee232448e855d0f9e1f4c3d787310efe1d4ca8f8919120e09b42c08917271e24941cc8724809700c4026807900fa01dc0258075123a15743e9873103a20464908920711d60d844834075809600c403c807d271a1c9c8f8855d1125012e018804d00f201f403b8967125208243e484d912b500c601888ae805b0cfc01640318aee) (ReplayFast.packedGroup 6 0x5ec30b819d0afa15fc03b857b0b9a172c0098149031e08ec0da85fb0c32034c253819511f63ea47db85571ee506d62bd857d098106ce04b862d022501de2bd857f000601dc0d8804d809a04820d8c545000906ae0d5841d0836388a0d5ce1b086a42220d4c109230204f20d2c0bd015a023cbbf81208113022403b41a3adae1d1c267419d8c12025a0a3c14701e6162c07a400b801e002a0ccc55309c506562a981b4803b115400e418f8ae60072058c00f01610626006825682c305840c44095a81e02520c5c4b3026d008634d80211b5100065818b1100022c220b1cb2916be0e54582400b8016021a0b0c163274e0582025c62b00950046042811301b21474057400b80160042010c00b00410136005804c804b002c012418980160caa0c1c00b055505f600582ca82f7002c5ba4177801607ba0b6c00b2cb1059e005817682c7002c1ac416180162e720afc00b051905760058ba682a7002c4e34151801627da0a7c00b1929052e00589e4828f002caf1414380160d520a0c00b1a8904f60058d768277002c68041398016318a09bc00b181104be0058d1c825b002c69741218016291208fc00b157d04760058ac68237002c62b411780162dba089c00b16f9043600588aa8213002c6cb410780163222082c00b1a11040e0058da081ff002c69d40fb8016335207ac00b1af503ce0058d9a81df002c6b040eb801632aa074c00b19a1038e0058cb481c3002c61f40dd8016324206dc00b152903660058b20819f002c56440bd80162d0a057c00b16b902b60058ae0811f002c57c408780162cca042c00b161d020e0058ab480fb002c542407980162d4203ac00b155d019e6ae800b801a002a02dc40b237e337202cc0e3014d012e26c8799104e1f2c38f80b6808b036407340378af20072005c045001600dc306860b00b605cc02540458d76002c2928030806f002c35d8037008a00c42ba801d010a15ec07f403f8aea007201bc00b0d76088c131869f0d7a203c3f0880d0f46201c3db86c9077e001c01f80ff00ce00742bb80e10d0608b41f884af21aa554c12784e9087e18dc01b868b00b64a1402c93a7017a1124565403f80161aec131869f0d7a201c3db80312cd615f4341400b8d76000c134815300ea091434f803f062a14c435e8805231e01e40b980090016172403e83b525922b3c3b7862b0c3a32cc06082d70a8e10c203ec0790012000c35d803f062a14c49038547007101e603a8003048a1a7c01f83150a621af440386c9048609a403c9209240e2c4c08c90290e2e2a6403dc577003901e6001820f00ea091434f86bb007e0c5429886bd100a463c40486c9281e054c1348697076a4b24567816d0c56187465980790afe094c37a8ba280f3054c11f80c1235a035400182450d9209a435d84cf00f216bc2c283e707c602b203cc20f05b61aec34b82530dea10bc568820915b500fe0018245048601d40a98237047e503c13480cf0b0647f42c0857b16260ed4964807905b6083c54c803f059a078203cc003048604ec12281530d76002c2e4857509fe007428a883304a901d6302860d001606da037c04f022a11ca00ec07500f6007403c806f1692025cab78b5516c6100c3048e6a803b160c00e407b80f601e425784b11afd01ee2bf801c80f300742c28b3a80ef000c0664075801e01be5b3806f00f2000c578406f801a5af45b3406985de037200ec07b003a0cfc595800d00de01a45b3406f80f2007600e8af080d301d4002806f0a8a01a40078a1a80eb01d4002806f0a8a14fc5b496a700f901d6002806f0a8a14fc5b4807d00ee01bc5b480e9011e00142a2853f00fa15f403a407d803a03a46078c1b011e15f4600406f803a2d840378c1b001e30acab78083185101be5b0806f02d6021c057800f2ade35944af8b6900fa3612057cb6916c255bc5aa81bd16c5021e0448d3d001e55bc6a680831a9501be0278069800e0076034823b288e01bc03480eb003a021c0578d8a810f007400780ec803b01a411d94471bda01a40068003010e036c00e8b4881b7189459d40878c0a5cfa00ec69916d21b2407487e3104e01a406d801d010e348c62e94bb19b5021e34c84b107e23444a2982c1010e5ba206dc0eb16cd01a607780eb01da2d9c0018b2b000601a406d80ef001a2da454c8b3b160e12c435583950cc218ac31681c116c5036e001800d01de03ac5b480e916ce2b640768b071656189c3558395068a013c0488b490d3212648048b630c56184406d40ef81d6003c5b340eb80060034b5e40e981d22cac1c38a3c81d3000c51e838b15e103763c581ac81b708e4a72861d2c2258e201fc03f098e43aa06bc31d2d2102f625783f10daa02f427687bb0f6e1ebc3ed846d038e16f205ec4af0daa07140e490d5278611b205cca5f2a09004ea079595002502ce5f380c4801709a40068003025e002a058c0bd2e7e036a057c0bd2e7d01ce09196c480bf162c0df403581ba0ca2008c011077e088a008c009077e2dd45be8b0f072a00440a2805f16ce02f40a280090aee00d202fc3bf148a2df41ca8b6f0b1a0d8406b8b212cb647f402f403595c200d47068a4516fa1b245b78b432cb211245a880730aea2d9a039d1b513810046b9f83bf001701cc12280af00e61a5cbbe800b0c56172c1f785cd045a002400780230d9228d45688b2d165e)))) (q (q (ReplayFast.packedGroup 6 0x9c00884fd0079009e26e84db09e608ac2e840258012181401f857b000a0a4c0138b2d00120014594803f0af616042c5851f001e002400284c7004a4592013c009007e15ec14980910b0600145308d870b0200bc01884c705b6009c257803322ca43fc28f810a80670b6c2c6858b04ce015413d8d788063003c004402f801215ec048800501bd009e004800514c21fcc004800505b6079c25a807121fa147c5da4025895e12d466f40118af6160401080108047521c00f40218012003c26340118af613fc2c180110ba1007e0aa804e8023523c00486c30d6a1acc348803f052600140089267251a02fcb6b812b2e320dcc06f8009000a007608a96168023061c205840d0bf2086a005d1b90013002c0048222801700440058009035a47f408980d902ee00fc0578e9302410026005857b001100462c1800a8013002c00e802f0012160c0ae4009803a003400480110066054c08f80ab00421894081813d003e0372010c12f01fe04e400fc51f03f9004600e800d005e023c34d8010803b00cc017801f011e01a4004939f0c560074031838b01fa033a00ec01f016e11049cf862b281e00bc047869b001a0094004801d0042009c07a8023007e002a013c00b06d6051c01f4021823e189409780ff02a6084200ec0b7001601a427b813d009600740d7822a803f00cc0048153004200240198151005e01a40af801f020604f40f68108804300cc0348009005e008200fc02f00d2002400f80218d36041406584c70041007e05e811302be02b4364811701b60482004c0090016190c00f4023828e25b2008c011022d007e9d3802f0046057c00f400980124e9c30b85590085007e04780ad022602bc05e811702da1a6c31481ec801300bc00f8027028a002c0048581011e1a6c018404988065e02018c02f02be00c403381171ab6044a013c02f003e002c07c85cb07de00242c0802301d9007e00586170092007c01396d10b9d012601792270816010e019802782f6067430b81b302fa04448ae8027229d00ce2c0800a805f002c1308232805b0344900400b8066070403c800b060200c2005c02d09aa01cc00581170a2e03ac4748120805b0034017802d01b200cc024864b02920f5c1e9810d05a20ea4046402f805e0c0402180ef00c21b2c0c740438d920c04039815f006601dc043402f860201cc0af803300ee002c03a80cf0d92010c041402d80e6002c1be800d005a01d402680ce805b00cc94c802d06fa1a6c00586cd102a49fc637818e805b0df4005802f001a03cc5a5802d020d013603e802d8d560e5c016402f80e61a6c005837d0d9a1b5c3b48301009a08b404280bd0d9a1a6c1be802f0091021603981210d36002c1be86cd102a47c408980790e4201ea039c0732b2a15fc34d800b022e044c06c837d001a0214170803680e701a40394087801600c4021807880e700cc024864b001a1b42024c097001202bc024808f0066025c9d380ad0712044caa1800b1ab6045a031c23d02c20e2c1c481b7023901260018033809201e40198253010e002c0318387022602bc364804280c70e1c34c800b00e6053c36b877f0306044c06c974500c64612039c119240e023a030c00b01ea03840ac8b92805b1b3434d802d20121dfc3158a011ae5002e030800b00ce02c40cf4067815a18a405e405b81ae1b7a005c57d00f601840058109027a162c6a180670a8e016c1f785cb008a06543ec85b70822025202dc13d21b206543da400b8012151cb1a8073001606fc02d807b012a028c0068172814705ec2018030812b051c1499152801700340018173001501ce058809700c304ec2d696350c4a02f403d864b281e04dc6f7808f0b0a025409d80e900e6038c030839b01f501ce09d80e902ce58340a08137281e04ec07481671bde023c2c284d72772033c051807282cf03a4a0781371bde023c2c2813b0daa1104310825d02ce1df43b393910342155c03a967907de1744116804c82cf1104310825d01d2503c09b8def011e04ec3de87e10b6e16342ab855527221de43b2940f026e37bc04785850daa013411685d107de13a407740e9896a04ea026c00d009a03a20a5d0d90a5204b209dc13b0afa045a09dc625017904de3258166825b100c3048438823f0424312812c8237003417f4111812e12c405e40fd823e020c25a821081f31b2c01f40ed82da0692075c6c9022503a618482e70109036e3ff802f0f5e08b42348bb701f9018606d812301c500ce2c28061006502ae075862501d1018605e86290c4a088c07680f9015900ce03085830afe00dc09b80ab0066550c08886cb036a33e2082c18b15e500ce0198061806e15fc2c180ab026e01840828113072606f2082c105164e04ec34c82e10352046a030c137015600dc034858301f6038c34c80610352052a0dec0610d3201e2030c6cb102a463c905868100c104de2bf8147006d02ae055806901b102ae1bd808680c3018405586e080d3161401180690afe00dc2c18079036e56540a8800302a604dc1c4811702261a64365852b0b1a49ca09bc1372c9e03840de8af280d3021c0068085067e01a4047418b831608f20e0c003011d06fe913965c837b16341f896788373147ca1c41b7ab2a02b20dacbe3074106a690a8232832b47c48c78109027a06a4220861b0c561e64081404b82124e7c02581028293) (q (ReplayFast.packedGroup 6 0x3c004801f01a6034401d96d1003a008c04880030036008404b8157026a1924078842f0b9235241898119031a0104015403baade0022013c027003d008e00f801b009e521c011402f803e00bc189933301a2027a017c01f117e0344013c16926665b8a00fc02f009e007c00e96112726009c00d80210326385c099809f1f7e034406a8297005a0abc15e814d20e6417483b81e9204e03942498775014e41b401d931520d5009e0228009081e00840488003003600740c98119026601040138b57165a2dc45a596b116361a6426a84eb05d6010a00fc009005e013c04880030036008401f8fcf1b5e36c401e804b003a064c08c81330082009cb588317003d012e0178045009d00fe01e8009005e013c048801b00420c0401f831f06460c646e08dbf003e011628a801d0335007e0048021005e013c04880030036007c00e8193023204cc0208b57165a2dc458d8b4b09aa13ac021c7b5231e49fc0b7868c808301040218c43113e2ca2021cb27041228e2020cb350412291a01fcb0516122c440a18b030ed6197c621403d8042006c01e8009005e013c048801b00421db45828b090a2e2c0a01ec03f007a2c2201fc01b0ed900f65828cbf162100be00d802e8073000c01e402180360024001800d004200e42a296c917ce1acc00f801d076a172407384308073003401c803d803e0ed201cc00d009e008ca43802f803a11ca011c171265605fa010c00d0006471408a80210006007400691c5076a008c18882f302ca1d2c02740238042000c00e800d238a0ed4a43806e804313e4004401d803a03dc010401d9d7a1c2c00e8d490266499c04e81da803b0074010d2670919007606180bf003a229cac4818e803b00240108091001a000c2e38023003a00ae5a580390a322d5a00ec00d0006007c1da801c8047008403580bf017600340cb816900562f82010c009017e030401086bf032215144538023061e00242a28191001a04fc048870b0006007c1da869326d651ac00d9401005e3f5c2418a3b147228fc52385092e6500be0068a308037007c00d40238012030c308840c80435dac004401fa7a6007c010920700464a340948d8c804700f400492070042007c1778003001a1b1c011857d005d00f600f85cb08ee00860048021003e00349038041007a00fc01781910d8d00fe903818d007d00be004803d0122481c08c802f003e000c0068053008a012c02680432016107480a404da19e1074864404ba40e046400f8003001a014c71c80431c110116004803d0122481c08c8003001a014c022804b083638cc0218e028097481c08c802f000600340298e3100863802022c009007a02449038119005e000c0068053084610d4861900500870c7c013403d807a00bc00f82ef000600343d88ebd009e5dd424481ab1c3a108c84140418012007c05940218012007c0208020807b48240278ebd05de003400187b12c62007c0aa80c50a9100ce25a829c805f0024177801f00060034029802f0d661562017c3e90bfa0cf2011c18d0f61007e021801f004600f400482ef061a481c0068003004600e4021802f0826007c048811900a600cc0139267008a5b5c1e340438046003401fd20700da0bbc21b8a63017100be011801f005e00f60cd802305de0c349038051000600348d380c8805f00240179207003e02440068003004600e4177830d00a204640298033234e499c05f80c32dae1b0c0048003001a1acc01385a9081a3f5c1e385010832058c8854033803e008c0cd402f85de024a00fc0231d7a007a011c009240e0464177830d0006003435f85c9005e00cc3d88ebd009e008c22e403380125b242a180268047000c006802f15fe0bbc1868ebd009e008c0c2817507960f146fd809908e500be177830d0b92000c0068053005e1ec475e804f08ba08740198023030a380c2e2804f030a000c00680531d7a087417787b1007d00be00482ef061a481c35f85c90006003402996c90322063401e8043009650ec20e804d063e0c6c7fc802f1fd501367e890bb063a110c3a390ac80970024001800d00a60bbc18692070d7e17240c8818d2d9200f4021816b1d32012c7e8905721760c748568099013642ac96890c080970bbc1868003001a0c7c18d8fc11ff23fac3a396d70132026c2648fdf200211ec14d81e5091e18ec75340439bfe0c7c717403d8012481c0c6819102521afc1778003001a014c0198043063e0c7402584171c6600f4716404b80121afc903812903220634006800305de014c0198043063a0c7c0258747088600f4861404b878e3a64858404385de0c34903805100060034029803f0076105c02183c72726088474f404385de0c34001800d00a61d1c04c84431f863f848028fd305360ecc32581a2807f0024001800d1c0637e418d8dfd007b003c0d1403380121afc2088429006638046fc83e9080e0c6c3a38dfc8067002435f831f063a38c4716802f87d21d1c2034027800600345888aff160a2c246ea8b028047002435f82ef0006003402980231bee08740d380270822386c1f494ed080e3894251874701023882013c00d05de387474c8e1b004a2c2c2018b04804b184400440238852105c0bc8fc31d323f12008c0090d8e002400886c30d1e1ad40548025004613fa012c00900221b0c34884fd061e0332008c009001e00240128005018e) (ReplayFast.packedGroup 5 0x12d458c839b0c4a01ec59c40158012007401d80050a2a006400a8b4d16a6028401340158012006401d80070046001428a8015152255340078017148e29041ec8096802b00243da87c109aa006400a86b102d600ec0028515003e2ddc201850f063e0084013c00f012d008626a87b50f82100c285858f0b261edc3ed87bb0fd21e8c30484b5025a179421e85bd07e618bc02c401f8f82463c2c8805a8033002400a86b1003a06c401d80050a2a2dac00c8b4b16e2100c26a84eb0f6a463c3e0850f001e0c74aa08096802b00240d881f700120a7c01d80070046001428a801d001a2c0c5888b0b146200542c8840323da553200cc077000e008c00e88ce802f01dc011801d012e12d44674007806216142bf84c7004e0f5c2c2828b0afe4c04018800d0056025c00f8019195a002400286bf00060074093818d000e005c9138749033200da003c00d245e000c00381bb04ea0a140ea802101163b247788ead25da3c0200cc0090b0a009c1eb828b0afe00c404b801f260200ac00c800d245e0f4c00e91f70b960fbc98989330066019401a402780060334013802f07ae0f4c01c828703ae07640c981f9021e0ddc023815b06a500e600480270b0a000c00e8005003200e42e883ff0b9a1afc08d403980fe00ba013c00907ae00bc16883d3000a1c543c491ad004e21bc1b695d2805f0f4c1eb82b10062488c004803107a60f5c2c2802f0562000c00e80052ade1744b3280330bc6076c3f58534806700241eb80310b0a0f4c15882dd2ade007400c93db0249006600c83d30262064c5fd95f3303900be1589624804f1c2c8af40238012000c01181b115e6009c57584af005e00745768aef000a1454007956f012e052c57a402f804e000c00e945e8057000c06640278b0a00ec00480050a2a000c013802b005e15f4579807b007230940198b588073002425a80050a2a000c02f81b914da30e40d082b302022f92017c0090056001428a8003001e15f46108a6f186e30f457986ad0b2201ec02487c30f8a1edc3e587dd03022a42015c009000a1454001801d181a304c007857d182a2bcc0508c18804f000c00e8aed0012003c0048699000a1454001809715f62bd45778acb1766189c36484d514ce1c3c03b8af28047000c02e40219c7638cc70192ed1c21007e25a9670803b0224004401b800e000e0068039004200ec00e801b004e034c2068023003e000c218818d27890086004801d003600ec01380d3081a008c00f80030862063418980d114c65414659800f0a69000e004801d007600bc0118091003e006c01083ef2da2000c9998313001e172407884a9014a02d449940038012))) (q (ReplayFast.packedGroup 4 0x6c0114005800a0aea01ec005034500ee002809a8073001406f4037800a062201ac005022900ce0028aa0805f0014ad84029800a1d1a004c5450011009e0028afe80470014594401f800a2c9a00ec005164900462a1800880030024015801d0006000400a85430021006e006821680030014004801d0002000c19f8afb072a00ac0068aef0a320ba406f85452d921acc57a801f004d0006001800d15ca0024002829f0a32000c1248023003a00ac006801b00021514ab7801f1616009e201914a80030014124838309ca003400080df0c4e55241748acd146256549644023804e002200ac00d002900760028009007600ac00e8543164e2ca426a85150062000c011802f00520922017c005001a315400c8d0680530014006801907b2314a011c009000a00ac00e80030a8a037a00ec0092c0a0072010c597031d007e0028cbd0e2210348b491650e8e00a200ec005003a00c40068003165e2bfc1248097031218b48659169063e0c6c808911903f24be200ec00500062ca428f8519164e15ec06f4019803e1644556400f80125814007861b0ace187c02b85c6802f00140018248802b0c2c5814007842a0014593833f00062bb2002c003019a002401d800700461a6c0028515003a06c400a8b5716b228ec5af8b470716048c0188097033a) (q (ReplayFast.packedGroup 3 0x9488890c522a60c6c0168027005e2f6a009c00b0002000c00980310045004e001801b001a005c6b680010026146400a80310b02025c258801c8027008400284030062025c258956d003a20a42c087c52e060052007c00d0062000c0058005001e006c00b8097005218b4206840322ae01948888013006900a6001801b0a3e146401c801f8af60052007c00b01aa003c01882e2801f00c401a80290186000c04b801f001e0004258857d003b0074575833f1601003e06980c301aa1c34007401f8006006c00b80390046147c2c880012362448200ac015003d0096014803b06ad002e012800a8047025c25a80388037) (ReplayFast.packedGroup 2 0x680050006000400880cc800300c40048007000a145400180390046000400d84d5002e055c0198591003200f46018c4b004d0026002800900550016009800b2e4e003400780170006006c0028403002a007400d80210a32007a010c02122a500762e08012802b006c00284032e4e00e428f8591006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36889 : (runProg 6 (evenMask 217) (s36889,get4 s36889 0) p36889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h94 h100 h107 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s36889 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,Z7269,(R u1 Z4 1)⟩,⟨Z762,(R Z4859 u107 107),Z762,Z762⟩,⟨Z1765,Z5365,Z1765,Z1765⟩,⟨(R Z2663 u113 113),Z6757,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4135 u20 20) u84 84),(R Z7467 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,Z4961,Z1100,Z1100⟩,⟨(R u7 Z1981 7),Z5485,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z6886 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4362,Z7726,(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5091 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2194,Z5636,Z2194,Z2194⟩,⟨Z3376,Z6977,Z3376,Z3376⟩⟩,⟨⟨(R u28 Z560 28),Z4735,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1510 62),Z5194,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5821,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3606,(R Z7077 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R Z7294 u80 80),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4886,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1827 36),(R Z5387 u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z6790 u80 80),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z297,(R (R Z4179 u20 20) u84 84),Z7548,Z297⟩,⟨(R u7 Z1141 7),Z4988,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z5516,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6905,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z457,Z4443,Z7791,Z457⟩,⟨(R u28 Z1350 28),(R (R Z5113 u20 20) u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2248,Z5725,Z2248,Z2248⟩,⟨Z3445,Z7009,Z3445,Z3445⟩⟩,⟨⟨Z609,(R (R (R Z4759 u20 20) u84 84) u107 107),Z609,Z609⟩,⟨Z1578,(R Z5226 u107 107),Z1578,Z1578⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5872 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3654,Z7153,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3998,Z7364,(R u1 Z42 1)⟩,⟨(R Z911 u84 84),(R (R Z4916 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1871,Z5418,Z1871,Z1871⟩,⟨(R u117 Z2854 117),Z6834,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4255,Z7609,(R u71 Z321 71)⟩,⟨Z1182,(R Z5041 u127 127),Z1182,Z1182⟩,⟨Z2071,Z5564,Z2071,Z2071⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6923,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z486,Z4562,Z7813,Z486⟩,⟨(R u28 Z1397 28),(R (R Z5145 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2281,(R Z5756 u107 107),Z2281,Z2281⟩,⟨Z3495,Z7029,Z3495,Z3495⟩⟩,⟨⟨Z657,Z4789,Z657,Z657⟩,⟨(R u28 Z1607 28),Z5304,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u110 Z2482 110),Z6415,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3716,(R Z7194 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4071,(R Z7437 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),Z4939,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,Z5461,Z1931,Z1931⟩,⟨(R Z2902 u64 64),Z6865,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4307,Z7668,(R u7 Z338 7)⟩,⟨(R Z1233 u84 84),(R (R Z5071 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2128 121),Z5606,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3235 u64 64),(R Z6941 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z540,Z4639,Z7835,Z540⟩,⟨Z1470,(R (R Z5165 u20 20) u84 84),Z1470,Z1470⟩,⟨Z2321,(R Z5788 u127 127),Z2321,Z2321⟩,⟨Z3550,(R Z7053 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z710 7),(R Z4812 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z5332,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6726,Z2634,Z2634⟩,⟨Z3762,Z7241,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,Z7275,(R u1 Z12 1)⟩,⟨Z774,Z4866,Z774,Z774⟩,⟨(R Z1814 u100 100),Z5371,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2672 36),Z6762,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z267,(R (R Z4146 u20 20) u84 84),(R Z7472 u80 80),Z267⟩,⟨Z1108,Z4966,Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5492,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z6890,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4379,Z7769,(R u65 Z421 65)⟩,⟨Z1313,(R (R Z5095 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2207,(R Z5652 u127 127),Z2207,Z2207⟩,⟨Z3385,Z6984,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z566 28),(R Z4742 u107 107),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 Z1518 62),Z5203,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2401,(R Z5831 u127 127),Z2401,Z2401⟩,⟨Z3613,Z7111,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7299 u80 80),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4897 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1831 36),Z5392,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 Z2792 62),Z6801,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4183 u20 20) u84 84),Z7563,(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5007,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨(R u57 Z3030 57),Z6910,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z469,(R Z4467 u127 127),Z7796,Z469⟩,⟨Z1379,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1379,Z1379⟩,⟨Z2252,(R Z5731 u127 127),Z2252,Z2252⟩,⟨Z3452,Z7015,Z3452,Z3452⟩⟩,⟨⟨Z628,(R (R Z4765 u20 20) u84 84),Z628,Z628⟩,⟨Z1582,(R Z5234 u127 127),Z1582,Z1582⟩,⟨(R (R Z2452 u107 107) u127 127),Z6081,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3670,Z7161,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u107 107),Z7379,(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z4921,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1897 u53 53),Z5432,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2876 u127 127),Z6851,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4263,Z7616,(R u71 Z326 71)⟩,⟨Z1206,(R Z5056 u127 127),Z1206,Z1206⟩,⟨(R Z2078 u100 100),Z5570,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6927,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z490,(R Z4590 u107 107),Z7822,Z490⟩,⟨(R u28 Z1404 28),(R (R Z5149 u20 20) u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5761,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3503,Z7033,Z3503,Z3503⟩⟩,⟨⟨Z669,Z4794,Z669,Z669⟩,⟨(R u28 Z1617 28),Z5314,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u114 Z2602 114),Z6633,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3733,(R Z7199 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4087 u107 107),(R Z7443 u80 80),(R Z162 u20 20)⟩,⟨Z1054,Z4944,Z1054,Z1054⟩,⟨(R Z1948 u46 46),Z5465,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2911,Z6869,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z342 7),Z4318,Z7698,(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R (R Z5075 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z5614,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3328,(R Z6945 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),Z4654,Z7845,(R Z545 u107 107)⟩,⟨Z1484,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1484,Z1484⟩,⟨(R u110 Z2330 110),(R Z5797 u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3570,Z7059,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),(R Z4829 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5338,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6733 u80 80),Z2645,Z2645⟩,⟨Z3789,Z7247,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,Z7283,(R u1 Z16 1)⟩,⟨Z783,(R Z4871 u107 107),Z783,Z783⟩,⟨(R u36 Z1819 36),Z5375,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u114 Z2694 114),Z6774,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z271,(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7480 u80 80),Z271⟩,⟨(R (R Z1126 u94 94) u118 118),Z4972,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z5506,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4411,Z7778,(R u65 Z428 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5101 u20 20) u84 84) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2214,Z5715,Z2214,Z2214⟩,⟨Z3415,Z6989,Z3415,Z3415⟩⟩,⟨⟨Z587,Z4749,Z587,Z587⟩,⟨Z1554,Z5211,Z1554,Z1554⟩,⟨Z2407,Z5844,Z2407,Z2407⟩,⟨Z3620,Z7123,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3973,(R Z7303 u80 80),(R u65 Z34 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z4906 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1835 36),Z5400,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2833,Z6811,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z309 7),Z4195,Z7600,(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R Z5021 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2042 36),Z5546,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3034 57),Z6914,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z477,Z4527,Z7801,Z477⟩,⟨Z1386,(R (R Z5124 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u36 Z2256 36),(R Z5737 u127 127),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3458,Z7019,Z3458,Z3458⟩⟩,⟨⟨Z646,Z4774,Z646,Z646⟩,⟨Z1591,Z5245,Z1591,Z1591⟩,⟨Z2461,Z6199,Z2461,Z2461⟩,⟨Z3677,Z7167,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,Z7392,(R u65 Z69 65)⟩,⟨Z958,Z4927,Z958,Z958⟩,⟨(R u117 Z1909 117),Z5436,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2884,Z6856,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z330 71),Z4275,Z7626,(R u71 Z330 71)⟩,⟨Z1222,(R (R Z5060 u20 20) u84 84),Z1222,Z1222⟩,⟨(R Z2082 u100 100),Z5584,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 Z3183 62),(R Z6932 u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z503,(R Z4602 u107 107),Z7826,Z503⟩,⟨(R u28 Z1413 28),(R (R Z5155 u20 20) u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2294 u100 100),(R Z5767 u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3519,Z7042,Z3519,Z3519⟩⟩,⟨⟨(R Z677 u46 46),Z4802,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5320,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6677,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3739,Z7219,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4115,(R Z7457 u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨(R u117 Z1067 117),Z4950,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z5472 u127 127),Z1954,Z1954⟩,⟨(R (R Z2926 u118 118) u128 128),Z6876,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4334 u107 107),Z7705,(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R (R Z5080 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,(R Z5618 u107 107),Z2166,Z2166⟩,⟨Z3351,Z6966,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z549 28),(R Z4670 u127 127),Z7849,(R u28 Z549 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5177 u20 20) u84 84) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z5808 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3585,Z7064,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z725 7),Z4849,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),(R Z5343 u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2649,Z6743,Z2649,Z2649⟩,⟨Z3824,Z7261,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7287,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4878,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1823 36),(R Z5381 u127 127),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u117 Z2761 117),(R Z6785 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z293,(R (R Z4170 u20 20) u84 84),(R Z7484 u80 80),Z293⟩,⟨(R u7 Z1132 7),Z4981,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z5511,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6899,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,Z4431,Z7787,Z440⟩,⟨(R u28 Z1344 28),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u36 Z2244 36),(R Z5720 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3427,Z7003,Z3427,Z3427⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4753 u20 20) u84 84),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1568,Z5217,Z1568,Z1568⟩,⟨Z2414,(R Z5851 u127 127),Z2414,Z2414⟩,⟨Z3647,Z7145,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3979 u20 20) u84 84),Z7340,(R u1 Z38 1)⟩,⟨Z907,(R (R Z4911 u20 20) u84 84),Z907,Z907⟩,⟨(R u36 Z1839 36),(R Z5411 u127 127),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2849 u53 53),Z6816,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z317 7),Z4227,Z7604,(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5034,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2049 36),(R Z5554 u107 107),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6918,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z481,(R Z4551 u127 127),Z7809,Z481⟩,⟨(R Z1390 u92 92),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2260 36),(R Z5751 u127 127),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3472,Z7024,Z3472,Z3472⟩⟩,⟨⟨Z651,Z4782,Z651,Z651⟩,⟨(R Z1603 u127 127),Z5266,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6333 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3710,(R Z7173 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4058,(R Z7422 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),Z4935,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,(R Z5442 u127 127),Z1924,Z1924⟩,⟨Z2891,Z6861,Z2891,Z2891⟩⟩,⟨⟨Z334,Z4283,Z7630,Z334⟩,⟨(R Z1229 u84 84),(R (R Z5065 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5599 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R Z6937 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z519,(R (R Z4618 u107 107) u127 127),Z7830,Z519⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R Z2316 u46 46),(R Z5773 u127 127),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3545,Z7048,Z3545,Z3545⟩⟩,⟨⟨(R u110 Z696 110),Z4806,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1659,Z5327,Z1659,Z1659⟩,⟨Z2620,(R Z6716 u80 80),Z2620,Z2620⟩,⟨Z3758,Z7225,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4127 u20 20) u84 84),(R Z7461 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1078,Z4956,Z1078,Z1078⟩,⟨Z1963,(R Z5478 u107 107),Z1963,Z1963⟩,⟨(R u57 Z2936 57),Z6880,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4343,Z7714,(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R (R Z5086 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u110 Z2175 110),Z5629,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3357,Z6973,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z554 28),(R Z4727 u127 127),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1499 u125 125),(R (R Z5190 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z5815 u107 107) u127 127),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3593,(R Z7071 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z748 71),Z4854,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1755 114),Z5350,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2659,Z6751,Z2659,Z2659⟩,⟨Z3829,Z7265,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z7271,(R u1 Z5 1)⟩,⟨Z770,Z4860,Z770,Z770⟩,⟨(R u36 Z1773 36),Z5366,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2665 u113 113),Z6759,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4138 u20 20) u84 84),(R Z7469 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1101,Z4963,Z1101,Z1101⟩,⟨(R u7 Z1984 7),Z5486,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4366 u127 127),Z7727,(R u1 Z398 1)⟩,⟨(R u28 Z1299 28),(R (R Z5092 u20 20) u84 84),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2196,(R Z5646 u127 127),Z2196,Z2196⟩,⟨Z3378,Z6979,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z562 28),Z4736,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1513 62),Z5195,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5822 u127 127),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3609,(R Z7078 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R Z7295 u80 80),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4887,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1828 36),(R Z5388 u107 107),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z6791 u80 80),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z298,(R (R Z4180 u20 20) u84 84),Z7557,Z298⟩,⟨(R u7 Z1143 7),Z4989,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z5519,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z6906,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z459,Z4450,Z7792,Z459⟩,⟨(R u28 Z1351 28),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2249,Z5727,Z2249,Z2249⟩,⟨Z3446,Z7011,Z3446,Z3446⟩⟩,⟨⟨Z615,(R (R Z4760 u20 20) u84 84),Z615,Z615⟩,⟨Z1579,Z5228,Z1579,Z1579⟩,⟨(R Z2449 u107 107),Z6029,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3656,Z7154,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4007,Z7365,(R u65 Z62 65)⟩,⟨Z917,(R (R Z4918 u20 20) u84 84),Z917,Z917⟩,⟨Z1893,Z5426,Z1893,Z1893⟩,⟨(R u117 Z2855 117),Z6835,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4258,Z7613,(R u71 Z322 71)⟩,⟨Z1197,Z5048,Z1197,Z1197⟩,⟨Z2072,(R Z5565 u127 127),Z2072,Z2072⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6924,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z487,Z4582,Z7814,Z487⟩,⟨(R u28 Z1398 28),(R (R Z5146 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2284,(R Z5758 u107 107),Z2284,Z2284⟩,⟨Z3498,Z7030,Z3498,Z3498⟩⟩,⟨⟨Z663,(R Z4790 u107 107),Z663,Z663⟩,⟨(R u28 Z1611 28),Z5310,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2485,Z6513,Z2485,Z2485⟩,⟨Z3718,(R Z7195 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4079,(R Z7439 u80 80),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u53 53),Z4941,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1934,Z5462,Z1934,Z1934⟩,⟨(R Z2903 u64 64),Z6866,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4310 u127 127),Z7669,(R u7 Z339 7)⟩,⟨(R Z1234 u84 84),(R (R (R Z5072 u20 20) u84 84) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2131 u107 107),(R Z5607 u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3318,(R Z6942 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z541 u107 107),Z4642,Z7838,(R Z541 u107 107)⟩,⟨Z1471,(R (R Z5167 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u110 Z2323 110),(R Z5791 u107 107),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3563,Z7054,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),Z4821,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z5333,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,Z6727,Z2637,Z2637⟩,⟨Z3763,Z7243,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,Z7276,(R u1 Z13 1)⟩,⟨Z777,(R Z4867 u127 127),Z777,Z777⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5372 u127 127),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u36 Z2674 36),(R Z6764 u80 80),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z268,(R (R Z4147 u20 20) u84 84),(R Z7473 u80 80),Z268⟩,⟨Z1114,Z4969,Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z5493 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6892,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4383,Z7771,(R u65 Z422 65)⟩,⟨Z1322,(R (R Z5097 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2210,Z5710,Z2210,Z2210⟩,⟨Z3386,Z6985,Z3386,Z3386⟩⟩,⟨⟨Z574,Z4743,Z574,Z574⟩,⟨(R u62 Z1519 62),Z5206,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2402,Z5835,Z2402,Z2402⟩,⟨Z3614,Z7119,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R Z7300 u80 80),(R u65 Z31 65)⟩,⟨(R Z859 u113 113),(R Z4903 u127 127),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u36 Z1832 36),Z5394,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2825,Z6802,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4184 u20 20) u84 84),Z7580,(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5011 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2035 36),Z5540,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3031 57),Z6911,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z470,Z4515,Z7798,Z470⟩,⟨Z1381,(R (R Z5119 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u36 Z2253 36),Z5733,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3454,Z7016,Z3454,Z3454⟩⟩,⟨⟨Z632,(R (R Z4766 u20 20) u84 84),Z632,Z632⟩,⟨Z1584,Z5237,Z1584,Z1584⟩,⟨(R (R Z2453 u107 107) u127 127),Z6097,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3671,Z7163,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4019,Z7382,(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z4922,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1900 117),Z5433,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2878,Z6852,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),Z4270,Z7623,(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),(R (R Z5057 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2079 u100 100),(R Z5571 u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6928,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z491,(R Z4591 u107 107),Z7823,Z491⟩,⟨(R u28 Z1406 28),(R (R Z5150 u20 20) u84 84),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2291 u107 107),Z5763,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3505,Z7035,Z3505,Z3505⟩⟩,⟨⟨Z673,Z4796,Z673,Z673⟩,⟨(R u28 Z1623 28),Z5316,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6653,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3735,(R Z7200 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z178,Z4091,(R Z7453 u80 80),Z178⟩,⟨(R u117 Z1056 117),Z4945,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),Z5468,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2914,Z6872,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z343 7),Z4319,Z7700,(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5077 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z5615,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3335,Z6952,Z3335,Z3335⟩⟩,⟨⟨Z546,Z4663,Z7846,Z546⟩,⟨Z1485,(R (R Z5173 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2334,(R Z5799 u107 107),Z2334,Z2334⟩,⟨Z3581,Z7060,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z720 7),Z4833,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5339 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,Z6739,Z2646,Z2646⟩,⟨Z3818,Z7257,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,Z7284,(R u1 Z17 1)⟩,⟨Z784,(R Z4874 u107 107),Z784,Z784⟩,⟨(R u36 Z1820 36),Z5377,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2697,Z6777,Z2697,Z2697⟩⟩,⟨⟨Z287,(R (R Z4159 u20 20) u84 84),(R Z7481 u80 80),Z287⟩,⟨(R (R Z1127 u94 94) u118 118),Z4974,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z5507 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6896,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4415,Z7779,(R u65 Z430 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5102 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2215,(R Z5716 u127 127),Z2215,Z2215⟩,⟨Z3422,Z6990,Z3422,Z3422⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4750 u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1557,Z5212,Z1557,Z1557⟩,⟨Z2408,Z5845,Z2408,Z2408⟩,⟨Z3642,Z7124,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3974,Z7334,Z35⟩,⟨Z895,(R (R Z4907 u20 20) u84 84),Z895,Z895⟩,⟨(R u36 Z1836 36),Z5401,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2834,Z6813,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),Z4203,Z7601,(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5024 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z5548,Z2044,Z2044⟩,⟨(R u121 Z3046 121),Z6915,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z478,Z4543,Z7802,Z478⟩,⟨Z1387,(R (R Z5125 u20 20) u84 84),Z1387,Z1387⟩,⟨(R u36 Z2257 36),Z5744,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3469,Z7020,Z3469,Z3469⟩⟩,⟨⟨Z647,(R Z4775 u107 107),Z647,Z647⟩,⟨Z1600,(R Z5246 u127 127),Z1600,Z1600⟩,⟨Z2463,Z6213,Z2463,Z2463⟩,⟨Z3696,Z7168,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4046 u127 127),Z7396,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z4928 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1911 117),Z5438,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2885,Z6858,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z331 71),(R Z4278 u107 107),Z7627,(R u71 Z331 71)⟩,⟨Z1223,(R (R Z5062 u20 20) u84 84),Z1223,Z1223⟩,⟨Z2083,(R Z5585 u127 127),Z2083,Z2083⟩,⟨(R u62 Z3190 62),(R Z6933 u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z514,(R Z4610 u107 107),Z7827,Z514⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2295,Z5769,Z2295,Z2295⟩,⟨Z3521,Z7044,Z3521,Z3521⟩⟩,⟨⟨Z683,Z4803,Z683,Z683⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5322,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6713,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3741,Z7220,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4119 u127 127),(R Z7458 u80 80),(R (R Z192 u84 84) u100 100)⟩,⟨Z1070,(R Z4951 u127 127),Z1070,Z1070⟩,⟨(R u110 Z1955 110),(R Z5473 u107 107),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6877,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4335 u107 107),Z7707,(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R (R Z5081 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2167 110),(R Z5620 u107 107),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3352,Z6967,Z3352,Z3352⟩⟩,⟨⟨Z551,(R Z4671 u127 127),Z7850,Z551⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5184 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5809 u107 107),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3586,Z7066,Z3586,Z3586⟩⟩,⟨⟨(R u71 Z742 71),(R Z4850 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1727 36),Z5344,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2656,Z6744,Z2656,Z2656⟩,⟨Z3825,Z7262,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,Z7288,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4880,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1824 36),(R Z5382 u107 107),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z6786 u80 80),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4171 u20 20) u84 84),(R Z7485 u80 80),Z294⟩,⟨(R u7 Z1135 7),(R Z4982 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z5512 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6900,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z452,(R Z4435 u107 107),Z7788,Z452⟩,⟨(R u28 Z1346 28),(R (R Z5108 u20 20) u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,(R Z5722 u107 107),Z2245,Z2245⟩,⟨Z3428,Z7004,Z3428,Z3428⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z4755 u20 20) u84 84),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1569,Z5219,Z1569,Z1569⟩,⟨Z2415,(R Z5852 u127 127),Z2415,Z2415⟩,⟨Z3649,Z7147,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3986,Z7346,(R u1 Z39 1)⟩,⟨(R u114 Z908 114),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z1842 36),Z5415,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2850,Z6824,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z318 71),Z4247,Z7605,(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5035 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,(R Z5556 u107 107),Z2054,Z2054⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨Z482,(R Z4554 u107 107),Z7810,Z482⟩,⟨(R Z1391 u92 92),(R (R Z5140 u20 20) u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2261,(R Z5752 u127 127),Z2261,Z2261⟩,⟨Z3473,Z7026,Z3473,Z3473⟩⟩,⟨⟨Z652,(R Z4783 u127 127),Z652,Z652⟩,⟨(R Z1604 u127 127),(R Z5277 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6337 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3712,Z7179,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R Z7425 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4936 u127 127),Z969,Z969⟩,⟨Z1925,(R Z5455 u107 107),Z1925,Z1925⟩,⟨Z2897,Z6862,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z335 7),Z4294,Z7636,(R u7 Z335 7)⟩,⟨(R Z1230 u84 84),(R (R Z5066 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2117 121),Z5600,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3232 u64 64),(R Z6938 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z522,(R (R Z4619 u107 107) u127 127),Z7831,Z522⟩,⟨Z1447,(R (R (R Z5162 u20 20) u84 84) u107 107),Z1447,Z1447⟩,⟨(R Z2318 u46 46),(R Z5782 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3546,Z7050,Z3546,Z3546⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4808,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),Z5329,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6718,Z2623,Z2623⟩,⟨Z3759,Z7231,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4128 u20 20) u84 84),(R Z7463 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z4957 u107 107),Z1079,Z1079⟩,⟨(R u110 Z1965 110),(R Z5479 u107 107),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2937 57),Z6881,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z386 u80 80),Z4350,Z7717,(R Z386 u80 80)⟩,⟨(R u121 Z1279 121),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z5630,Z2177,Z2177⟩,⟨Z3372,Z6974,Z3372,Z3372⟩⟩,⟨⟨(R u28 Z556 28),(R Z4730 u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1504 62),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z5816 u107 107) u127 127),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3594,(R Z7073 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z749 71),Z4856,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1757 114),(R Z5351 u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2660 u113 113),Z6753,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3830,Z7266,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,Z7273,(R u1 Z6 1)⟩,⟨Z771,Z4861,Z771,Z771⟩,⟨Z1791,Z5368,Z1791,Z1791⟩,⟨Z2666,Z6760,Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4139 u20 20) u84 84),(R Z7470 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z4964,Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z5487 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6888,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4367 u127 127),Z7728,(R u65 Z415 65)⟩,⟨(R u28 Z1300 28),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2198,Z5650,Z2198,Z2198⟩,⟨Z3382,Z6981,Z3382,Z3382⟩⟩,⟨⟨(R u28 Z563 28),Z4740,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1515 62),(R Z5199 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5829,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3610,(R Z7079 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7296 u80 80),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4888 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1829 36),(R (R Z5389 u107 107) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u62 Z2786 62),(R Z6792 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4181 u20 20) u84 84),Z7558,(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),(R Z4990 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5520 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z6908,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z461,Z4459,Z7793,Z461⟩,⟨Z1358,(R (R Z5116 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u36 Z2250 36),Z5729,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3449,Z7012,Z3449,Z3449⟩⟩,⟨⟨Z621,(R (R Z4761 u20 20) u84 84),Z621,Z621⟩,⟨Z1580,Z5230,Z1580,Z1580⟩,⟨(R (R Z2450 u107 107) u127 127),Z6031,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3661,Z7155,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,Z7366,(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z4919 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u53 53),Z5428,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2863 117),Z6848,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4259,Z7614,(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R Z5050 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2076,Z5567,Z2076,Z2076⟩,⟨(R (R Z3121 u92 92) u122 122),Z6925,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z488,Z4583,Z7818,Z488⟩,⟨(R u28 Z1400 28),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2287,(R Z5759 u107 107),Z2287,Z2287⟩,⟨Z3500,Z7031,Z3500,Z3500⟩⟩,⟨⟨Z664,Z4791,Z664,Z664⟩,⟨(R u28 Z1612 28),(R Z5311 u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u110 Z2491 110),Z6515,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3719,(R Z7197 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R Z7440 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1050,Z4942,Z1050,Z1050⟩,⟨Z1937,(R Z5463 u127 127),Z1937,Z1937⟩,⟨(R Z2904 u64 64),Z6867,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4311 u127 127),Z7672,(R u7 Z340 7)⟩,⟨Z1235,(R (R Z5073 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2136,(R Z5608 u107 107),Z2136,Z2136⟩,⟨Z3322,(R Z6943 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z543 u107 107),(R Z4646 u127 127),Z7843,(R Z543 u107 107)⟩,⟨Z1472,(R (R Z5169 u20 20) u84 84),Z1472,Z1472⟩,⟨(R u110 Z2325 110),(R Z5793 u107 107),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3566,Z7055,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),Z4824,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5335,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2638,Z6731,Z2638,Z2638⟩,⟨Z3784,Z7244,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,Z7277,(R u1 Z14 1)⟩,⟨Z779,(R Z4868 u107 107),Z779,Z779⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5373 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u36 Z2683 36),Z6765,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z269,(R (R Z4150 u20 20) u84 84),(R Z7477 u80 80),Z269⟩,⟨(R Z1123 u94 94),(R Z4970 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z5500,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),Z6893,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4387 u107 107),Z7772,(R u65 Z424 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5099 u20 20) u84 84),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2212,Z5712,Z2212,Z2212⟩,⟨Z3388,Z6987,Z3388,Z3388⟩⟩,⟨⟨Z576,Z4746,Z576,Z576⟩,⟨(R u62 Z1520 62),(R Z5207 u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2404,(R Z5836 u127 127),Z2404,Z2404⟩,⟨Z3615,Z7120,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7301 u80 80),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4904 u20 20) u84 84),Z864,Z864⟩,⟨(R u36 Z1833 36),(R Z5396 u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2830,Z6809,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4186 u20 20) u84 84) u127 127),Z7597,(R u7 Z307 7)⟩,⟨(R u71 Z1158 71),Z5016,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,(R Z5542 u107 107),Z2038,Z2038⟩,⟨(R u57 Z3032 57),Z6912,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z472,(R Z4519 u107 107),Z7799,Z472⟩,⟨Z1384,(R (R Z5120 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2254,Z5735,Z2254,Z2254⟩,⟨Z3455,Z7017,Z3455,Z3455⟩⟩,⟨⟨Z635,(R (R (R Z4767 u20 20) u84 84) u127 127),Z635,Z635⟩,⟨Z1585,Z5240,Z1585,Z1585⟩,⟨Z2454,Z6099,Z2454,Z2454⟩,⟨Z3672,Z7164,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,Z7388,(R u65 Z67 65)⟩,⟨Z943,Z4923,Z943,Z943⟩,⟨(R u117 Z1903 117),(R Z5434 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2879,Z6853,Z2879,Z2879⟩⟩,⟨⟨(R u71 Z328 71),Z4271,Z7624,(R u71 Z328 71)⟩,⟨Z1210,(R (R Z5058 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2080,Z5578,Z2080,Z2080⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6929,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z492,(R Z4594 u107 107),Z7824,Z492⟩,⟨(R u28 Z1407 28),(R (R Z5152 u20 20) u84 84),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5765,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3506,Z7036,Z3506,Z3506⟩⟩,⟨⟨(R Z675 u46 46),Z4797,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1630 u64 64),Z5317,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z6673,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3737,(R Z7201 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4095,(R Z7454 u80 80),(R Z188 u84 84)⟩,⟨(R u117 Z1058 117),Z4947,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u46 46),Z5470,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2923,Z6874,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z344 7),Z4327,Z7701,(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),(R (R Z5078 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2162 u46 46),(R Z5616 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3337,Z6956,Z3337,Z3337⟩⟩,⟨⟨Z547,Z4666,Z7847,Z547⟩,⟨Z1487,(R (R Z5175 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2336,(R Z5800 u107 107),Z2336,Z2336⟩,⟨Z3582,Z7061,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z722 7),Z4836,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1706 u113 113),Z5341,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2647,Z6740,Z2647,Z2647⟩,⟨Z3822,Z7258,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,Z7285,(R u65 Z19 65)⟩,⟨Z811,(R (R Z4875 u107 107) u127 127),Z811,Z811⟩,⟨(R u36 Z1821 36),Z5379,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u114 Z2703 114),(R Z6780 u80 80),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z289,(R (R Z4162 u20 20) u84 84),(R Z7482 u80 80),Z289⟩,⟨(R (R Z1128 u94 94) u118 118),Z4977,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),(R Z5508 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z6897,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4419 u127 127),Z7780,(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5104 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2242,(R Z5717 u107 107),Z2242,Z2242⟩,⟨Z3424,Z6991,Z3424,Z3424⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4751 u20 20) u84 84),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1560,Z5214,Z1560,Z1560⟩,⟨Z2409,(R Z5846 u127 127),Z2409,Z2409⟩,⟨Z3644,Z7126,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3975,Z7336,(R u1 Z36 1)⟩,⟨(R u114 Z897 114),(R (R Z4908 u20 20) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u36 Z1837 36),(R Z5402 u127 127),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2843,Z6814,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z315 7),Z4215,Z7602,(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5027 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2047 36),Z5549,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3048 121),Z6916,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z479,Z4546,Z7804,Z479⟩,⟨(R Z1388 u92 92),(R (R (R Z5126 u20 20) u84 84) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2258,(R Z5746 u127 127),Z2258,Z2258⟩,⟨Z3470,Z7021,Z3470,Z3470⟩⟩,⟨⟨Z649,Z4776,Z649,Z649⟩,⟨(R Z1601 u127 127),(R Z5259 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2472,Z6273,Z2472,Z2472⟩,⟨Z3707,Z7169,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4047 u127 127),(R Z7414 u80 80),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z4930,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),Z5440,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2888,Z6859,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),(R Z4279 u107 107),Z7628,(R u71 Z332 71)⟩,⟨Z1224,(R (R Z5063 u20 20) u84 84),Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R Z5586 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3192 62),(R Z6934 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z515,(R Z4611 u107 107),Z7828,Z515⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2306,Z5771,Z2306,Z2306⟩,⟨Z3524,Z7045,Z3524,Z3524⟩⟩,⟨⟨(R u110 Z685 110),(R Z4804 u107 107),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5324,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2613,Z6714,Z2613,Z2613⟩,⟨Z3754,Z7223,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4123 u20 20) u84 84),(R Z7459 u80 80),Z194⟩,⟨Z1076,Z4952,Z1076,Z1076⟩,⟨Z1957,(R Z5474 u107 107),Z1957,Z1957⟩,⟨(R Z2929 u128 128),Z6878,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4339,Z7708,(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R (R Z5083 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,(R Z5623 u107 107),Z2171,Z2171⟩,⟨Z3353,Z6968,Z3353,Z3353⟩⟩,⟨⟨(R u28 Z552 28),Z4702,Z7851,(R u28 Z552 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5185 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z5810 u107 107) u127 127),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3589,(R Z7068 u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z745 71),Z4851,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1744 114),Z5345,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2657,Z6748,Z2657,Z2657⟩,⟨Z3826,Z7263,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,Z7289,(R u65 Z23 65)⟩,⟨(R u1 Z828 1),(R Z4882 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1825 36),(R Z5383 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z6788 u80 80),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z295,(R (R Z4177 u20 20) u84 84),Z7535,Z295⟩,⟨(R u7 Z1137 7),Z4984,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z5513,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z6902 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z453,Z4439,Z7789,Z453⟩,⟨(R u28 Z1347 28),(R (R Z5110 u20 20) u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,(R Z5723 u107 107),Z2246,Z2246⟩,⟨Z3430,Z7005,Z3430,Z3430⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z4757 u20 20) u84 84),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1574,Z5222,Z1574,Z1574⟩,⟨Z2420,(R Z5867 u127 127),Z2420,Z2420⟩,⟨Z3651,Z7149,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3990,Z7348,(R u1 Z40 1)⟩,⟨(R u114 Z909 114),(R (R Z4913 u20 20) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z1843 36),(R Z5416 u127 127),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2851 u53 53),Z6831,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4251 u127 127),Z7607,(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5037,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,(R (R Z5558 u107 107) u127 127),Z2058,Z2058⟩,⟨(R Z3092 u64 64),Z6920,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z483,(R Z4555 u107 107),Z7811,Z483⟩,⟨(R Z1392 u92 92),(R (R Z5141 u20 20) u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2262 36),(R Z5753 u107 107),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3488,Z7027,Z3488,Z3488⟩⟩,⟨⟨Z653,Z4784,Z653,Z653⟩,⟨(R Z1605 u127 127),Z5290,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6341 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3713,(R Z7191 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4063,(R Z7435 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z4937,Z1023,Z1023⟩,⟨Z1928,Z5456,Z1928,Z1928⟩,⟨(R Z2899 u64 64),Z6863,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4303,Z7655,(R u7 Z336 7)⟩,⟨(R Z1231 u84 84),(R (R Z5068 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2119 121),Z5601,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),(R Z6939 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z525,Z4623,Z7832,Z525⟩,⟨Z1461,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1461,Z1461⟩,⟨(R Z2319 u46 46),Z5786,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3547,Z7051,Z3547,Z3547⟩⟩,⟨⟨Z705,Z4810,Z705,Z705⟩,⟨(R u1 Z1666 1),Z5330,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,Z6723,Z2625,Z2625⟩,⟨Z3760,Z7239,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4130 u20 20) u84 84),(R Z7464 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,Z4958,Z1080,Z1080⟩,⟨(R Z1973 u118 118),(R (R Z5480 u107 107) u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2938 57),Z6884,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,Z4359,Z7723,Z387⟩,⟨(R u121 Z1280 121),(R (R Z5088 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2180 110),(R Z5631 u127 127),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3373,Z6975,Z3373,Z3373⟩⟩,⟨⟨Z557,(R Z4731 u127 127),Z557,Z557⟩,⟨(R u62 Z1507 62),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5818,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3595,(R Z7074 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z751 71),Z4857,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1758 114),Z5363,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2661 u113 113),Z6755,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3831,Z7267,Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,Z7274,(R u1 Z7 1)⟩,⟨Z773,Z4863,Z773,Z773⟩,⟨(R (R Z1813 u100 100) u107 107),Z5370,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2671,Z6761,Z2671,Z2671⟩⟩,⟨⟨Z247,(R (R Z4140 u20 20) u84 84),(R Z7471 u80 80),Z247⟩,⟨Z1105,(R Z4965 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5489,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6889,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4371,Z7729,(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),(R (R Z5094 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2204,(R Z5651 u127 127),Z2204,Z2204⟩,⟨Z3384,Z6983,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z565 28),Z4741,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 Z1516 62),Z5201,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u110 Z2396 110),Z5830,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3611,(R Z7080 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R Z7298 u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4895,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1830 36),Z5390,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u62 Z2787 62),Z6799,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4182 u20 20) u84 84),Z7561,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5005,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z5535,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),Z6909,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z467,Z4462,Z7795,Z467⟩,⟨Z1378,(R (R Z5117 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u36 Z2251 36),Z5730,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3451,Z7013,Z3451,Z3451⟩⟩,⟨⟨Z625,(R (R Z4763 u20 20) u84 84),Z625,Z625⟩,⟨Z1581,Z5233,Z1581,Z1581⟩,⟨(R Z2451 u127 127),(R Z6041 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3663,Z7157,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4011,Z7378,(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4920 u20 20) u84 84) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1895 u53 53),Z5429,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2864 117),Z6849,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4262,Z7615,(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),Z5054,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2077 u100 100),Z5569,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6926,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z489,(R Z4587 u127 127),Z7821,Z489⟩,⟨(R u28 Z1401 28),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5760 u107 107) u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3501,Z7032,Z3501,Z3501⟩⟩,⟨⟨Z666,Z4792,Z666,Z666⟩,⟨Z1614,Z5313,Z1614,Z1614⟩,⟨(R (R Z2505 u80 80) u128 128),Z6581,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3722,(R Z7198 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4083,(R Z7441 u80 80),Z141⟩,⟨(R u117 Z1053 117),(R Z4943 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1945 u46 46),(R Z5464 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2910,Z6868,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z341 7),Z4315,Z7681,(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R Z5074 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z5610,Z2151,Z2151⟩,⟨Z3326,(R Z6944 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z544 u107 107),(R Z4647 u127 127),Z7844,(R Z544 u107 107)⟩,⟨Z1473,(R (R Z5170 u20 20) u84 84),Z1473,Z1473⟩,⟨(R u110 Z2326 110),(R Z5794 u107 107),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3569,Z7057,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),Z4828,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5337,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,Z6732,Z2644,Z2644⟩,⟨Z3787,Z7246,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,Z7278,(R u1 Z15 1)⟩,⟨Z780,(R Z4869 u107 107),Z780,Z780⟩,⟨(R Z1817 u107 107),Z5374,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u114 Z2693 114),Z6772,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z270,(R (R Z4151 u20 20) u84 84),(R Z7479 u80 80),Z270⟩,⟨(R (R Z1124 u94 94) u118 118),Z4971,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5502 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4391,Z7777,(R u65 Z427 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5100 u20 20) u84 84),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2213,Z5714,Z2213,Z2213⟩,⟨Z3390,Z6988,Z3390,Z3390⟩⟩,⟨⟨Z581,Z4748,Z581,Z581⟩,⟨Z1553,Z5209,Z1553,Z1553⟩,⟨Z2406,(R Z5837 u127 127),Z2406,Z2406⟩,⟨Z3619,Z7121,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R Z7302 u80 80),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R (R Z4905 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1834 36),Z5398,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2832,Z6810,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7598,(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z5019,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2041 36),Z5543,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3033 57),Z6913,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z476,Z4523,Z7800,Z476⟩,⟨Z1385,(R (R Z5122 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2255,Z5736,Z2255,Z2255⟩,⟨Z3456,Z7018,Z3456,Z3456⟩⟩,⟨⟨Z644,Z4769,Z644,Z644⟩,⟨Z1590,Z5242,Z1590,Z1590⟩,⟨Z2459,Z6197,Z2459,Z2459⟩,⟨Z3675,Z7166,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,Z7389,(R u65 Z68 65)⟩,⟨Z954,Z4924,Z954,Z954⟩,⟨(R u117 Z1905 117),Z5435,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2881,Z6854,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z329 71),Z4274,Z7625,(R u71 Z329 71)⟩,⟨Z1217,(R (R Z5059 u20 20) u84 84),Z1217,Z1217⟩,⟨(R Z2081 u100 100),(R Z5580 u127 127),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 Z3181 62),Z6931,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,(R Z4595 u107 107),Z7825,Z493⟩,⟨(R u28 Z1410 28),(R (R Z5154 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2293 u100 100) u107 107),Z5766,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3517,(R Z7038 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z676 u46 46),(R Z4798 u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5318 u107 107),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6675,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3738,Z7218,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4114,(R Z7456 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1064 117),Z4949,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨(R (R Z2925 u118 118) u128 128),Z6875,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4330,Z7702,(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5079 u20 20) u84 84) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,(R Z5617 u107 107),Z2164,Z2164⟩,⟨Z3341,Z6959,Z3341,Z3341⟩⟩,⟨⟨Z548,Z4667,Z7848,Z548⟩,⟨Z1490,(R (R Z5176 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2339,(R (R Z5801 u107 107) u127 127),Z2339,Z2339⟩,⟨Z3583,Z7063,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z723 7),(R Z4837 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5342,Z1712,Z1712⟩,⟨Z2648,Z6741,Z2648,Z2648⟩,⟨Z3823,Z7260,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,Z7286,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4876,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1822 36),Z5380,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6784 u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z290,(R (R Z4163 u20 20) u84 84),(R Z7483 u80 80),Z290⟩,⟨Z1129,(R Z4978 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2010 71),Z5510,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6898,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,Z4427,Z7781,Z436⟩,⟨(R u28 Z1343 28),(R (R Z5105 u20 20) u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2243,(R Z5718 u107 107),Z2243,Z2243⟩,⟨Z3425,Z7002,Z3425,Z3425⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4752 u20 20) u84 84),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1566,Z5215,Z1566,Z1566⟩,⟨Z2413,Z5850,Z2413,Z2413⟩,⟨Z3645,Z7127,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3978 u20 20) u84 84),Z7338,(R u1 Z37 1)⟩,⟨(R u114 Z899 114),(R (R Z4910 u20 20) u84 84),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u36 Z1838 36),Z5409,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2848 u53 53),Z6815,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4219 u107 107),Z7603,(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5031,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2048 36),(R Z5550 u127 127),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3059 121),(R Z6917 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z480,Z4547,Z7808,Z480⟩,⟨(R Z1389 u92 92),(R (R Z5138 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2259 36),Z5750,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3471,Z7022,Z3471,Z3471⟩⟩,⟨⟨Z650,Z4779,Z650,Z650⟩,⟨(R Z1602 u127 127),Z5263,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6329 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3708,Z7170,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4051 u20 20) u84 84),(R Z7415 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),Z4932,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,Z5441,Z1919,Z1919⟩,⟨Z2890,Z6860,Z2890,Z2890⟩⟩,⟨⟨(R u71 Z333 71),Z4282,Z7629,(R u71 Z333 71)⟩,⟨Z1228,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1228,Z1228⟩,⟨(R u57 Z2089 57),Z5598,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),(R Z6935 u80 80),(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z518,(R Z4614 u107 107),Z7829,Z518⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3531,Z7046,Z3531,Z3531⟩⟩,⟨⟨(R u110 Z687 110),Z4805,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5326 u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2619,Z6715,Z2619,Z2619⟩,⟨Z3756,Z7224,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4126 u20 20) u84 84),(R Z7460 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,Z4953,Z1077,Z1077⟩,⟨(R u110 Z1961 110),(R Z5476 u107 107),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6879,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4342,Z7713,(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R (R Z5085 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u110 Z2173 110),(R (R Z5624 u107 107) u127 127),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3355,Z6970,Z3355,Z3355⟩⟩,⟨⟨Z553,(R Z4706 u127 127),Z553,Z553⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5186 u20 20) u84 84) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5814 u107 107),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3591,(R Z7069 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z746 71),Z4852,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1746 114),Z5347,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2658,(R Z6749 u80 80),Z2658,Z2658⟩,⟨Z3827,Z7264,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R Z7293 u80 80),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4884,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1826 36),(R Z5385 u107 107),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6789 u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z296,(R (R Z4178 u20 20) u84 84),Z7547,Z296⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z5514,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6903,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z456,Z4441,Z7790,Z456⟩,⟨(R u28 Z1349 28),(R (R Z5112 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2247 36),(R (R Z5724 u107 107) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3443,Z7006,Z3443,Z3443⟩⟩,⟨⟨Z599,(R (R Z4758 u20 20) u84 84),Z599,Z599⟩,⟨Z1576,Z5225,Z1576,Z1576⟩,⟨Z2425,(R Z5868 u127 127),Z2425,Z2425⟩,⟨Z3653,Z7151,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3995,Z7350,(R u1 Z41 1)⟩,⟨(R u114 Z910 114),(R (R Z4914 u20 20) u84 84),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u36 Z1844 36),(R Z5417 u127 127),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u117 Z2852 117),Z6832,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4254,Z7608,(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5040,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,Z5561,Z2059,Z2059⟩,⟨Z3105,Z6921,Z3105,Z3105⟩⟩,⟨⟨Z485,Z4559,Z7812,Z485⟩,⟨(R u28 Z1395 28),(R (R Z5143 u20 20) u84 84),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2280,(R Z5754 u107 107),Z2280,Z2280⟩,⟨Z3489,Z7028,Z3489,Z3489⟩⟩,⟨⟨Z654,Z4788,Z654,Z654⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R u110 Z2481 110),Z6413,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3715,(R Z7193 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,(R Z7436 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z4938,Z1044,Z1044⟩,⟨Z1930,Z5459,Z1930,Z1930⟩,⟨(R Z2900 u64 64),Z6864,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4306,Z7656,(R u7 Z337 7)⟩,⟨Z1232,(R (R Z5070 u20 20) u84 84),Z1232,Z1232⟩,⟨(R u121 Z2126 121),Z5605,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3234 u64 64),(R Z6940 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z531,Z4637,Z7834,Z531⟩,⟨Z1469,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1469,Z1469⟩,⟨(R Z2320 u46 46),(R Z5787 u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3548,Z7052,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z707 7),Z4811,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z5331 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z6724,Z2632,Z2632⟩,⟨Z3761,Z7240,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4131 u20 20) u84 84),(R Z7465 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,Z4959,Z1095,Z1095⟩,⟨Z1977,Z5483,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4360,Z7724,(R u1 Z389 1)⟩,⟨Z1282,(R (R Z5089 u20 20) u84 84),Z1282,Z1282⟩,⟨(R Z2186 u122 122),Z5635,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4733 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1509 62),Z5193,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5820,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3596,(R Z7075 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R Z754 u80 80),(R Z4858 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1760 u100 100),(R Z5364 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2662 u113 113),Z6756,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3833,Z7268,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36889 ok36889)
