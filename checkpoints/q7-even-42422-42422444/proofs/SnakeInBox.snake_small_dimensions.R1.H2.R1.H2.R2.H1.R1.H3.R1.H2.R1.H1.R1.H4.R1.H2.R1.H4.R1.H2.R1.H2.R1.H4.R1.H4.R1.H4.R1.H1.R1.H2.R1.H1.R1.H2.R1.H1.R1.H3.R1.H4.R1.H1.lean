import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s35808 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211569) (lf 936823496263729160) (lf 286725)) (node (lf 11208532131) (lf 1008892084880850972) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1035926877187555380) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 3457393) (lf 7231862348601457147924) (lf 1663115)) (node (lf 2751766537) (lf 8633886966795087544360) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 1117010363385823286) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 1130500273425743892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 972859989864153110) (lf 1812111379)) (node (lf 1450159) (lf 6862999537914772619308) (lf 1450159) (lf 1450159)) (node (lf 14295916739) (lf 8855392024062220468288) (lf 14295916739) (lf 14295916739)) (node (lf 1657386792662138960) (lf 1130512369932877872) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 87421711769747) (lf 1026938371845161046) (lf 7453277332776530870314) (lf 87421711769747)) (node (lf 8120623145) (lf 9150620983040286703660) (lf 8120623145) (lf 8120623145)) (node (lf 1117015867454570708) (lf 1053958868151517268) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2056427) (lf 7305604282303086018568) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335435) (lf 3227975) (lf 7969660049559096819724) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 918820091930968092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 8634112153373526245428) (lf 127008023109831) (lf 127008023109831)) (node (lf 125909316706469) (lf 8855491123045232099428) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7674755343157132083220) (lf 7527046280383705464964)) (node (lf 96768365985928) (lf 8486340035802906968104) (lf 96768365985928) (lf 96768365985928)) (node (lf 1062963875027648652) (lf 1053967664244621366) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906726093) (lf 1130525562327777302) (lf 15906726093) (lf 15906726093))) (node (node (lf 83418980840616371454885892) (lf 1053941278180196404) (lf 972862188887408666) (lf 83418980840616371454885892)) (node (lf 106114751783085) (lf 1026915279751790636) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 8855446067257749012544) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 1130517869235929162) (lf 811059) (lf 811059))) (node (node (lf 88521223397517) (lf 1080987064931844192) (lf 882802290967740464) (lf 88521223397517)) (node (lf 172627285327898) (lf 1053941275965177908) (lf 172627285327898) (lf 172627285327898)) (node (lf 794709) (lf 9371981933915436531796) (lf 794709) (lf 794709)) (node (lf 3195139) (lf 7305649318299359805448) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 7674584201973245181964) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 1053928081825939484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973352517) (lf 105559156588598) (lf 5973352517) (lf 5973352517)) (node (lf 131407143526599) (lf 1130488177992351752) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 954848891969896476) (lf 7453205264187376533526) (lf 1433739)) (node (lf 8633913990596238000266) (lf 8855355982071061905448) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893198023) (lf 8633941019886220738618) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 1130494776672829472) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3691241495) (lf 126453166161974) (lf 7231871364596804927524) (lf 3691241495)) (node (lf 8855234388183685070992) (lf 9150503889449974857772) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631495) (lf 8855392030659290234956) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7231754255613330292744) (lf 1859763) (lf 1859763))) (node (node (lf 10805829783) (lf 1117021359777448042) (lf 7674755369545411149892) (lf 10805829783)) (node (lf 1144019870952046750) (lf 8633941016587685855284) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 105785658223678075989245982) (lf 8634085150467459645526) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211535) (lf 7231889363602151653384) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3539301) (lf 972854492306014220) (lf 1122313)) (node (lf 1035923583082487942) (lf 9150666010240467468316) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99739700883462732043010058) (lf 1117004865827602486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642343) (lf 1130484879725854732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957257) (lf 1008898684568207400) (lf 7305793441184017317910) (lf 5435957257)) (node (lf 130304007577741) (lf 1116985074618417192) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 8855473085556978401338) (lf 132505178595533) (lf 132505178595533)) (node (lf 131407411994831) (lf 1130514568285077542) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 729111) (lf 954875280517398604) (lf 7674755351953225105444) (lf 729111)) (node (lf 99517816152213) (lf 1035922479141044268) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 9150593979034708475980) (lf 8120901719) (lf 8120901719)) (node (lf 7986798647) (lf 666607518621007880) (lf 7986798647) (lf 7986798647))) (node (node (lf 106113677910173) (lf 774704903854850076) (lf 1071967769371410506) (lf 106113677910173)) (node (lf 14161600707) (lf 8412670159695316156468) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 1053967664244621402) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 8191237149027105013768) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 1071931485487693832) (lf 548899)) (node (lf 11476983971) (lf 1080949679992520732) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 1144013269855060020) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772475619) (lf 9150621011627589025888) (lf 15772475619) (lf 15772475619))) (node (node (lf 42334217805837) (lf 3391859) (lf 7305676346494193844244) (lf 42334217805837)) (node (lf 7046832169) (lf 918826688061030440) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 126450683035702) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630361895557480490) (lf 1130488178931875862) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013707411) (lf 1144008871808172039) (lf 7453205266386399789082) (lf 12013707411)) (node (lf 16040452267) (lf 8264952087519248678956) (lf 16040452267) (lf 16040452267)) (node (lf 963886882651390098) (lf 8265105220901695832128) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507192107217) (lf 1130525564072607792) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 711654513434574986) (lf 1117010364661170262) (lf 7453367404769078444074) (lf 711654513434574986)) (node (lf 8120705077) (lf 9371999926323713490988) (lf 8120705077) (lf 8120705077)) (node (lf 6376087635) (lf 8412724220483030745172) (lf 6376087635) (lf 6376087635)) (node (lf 16779215084) (lf 7231844327605877866504) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 1597603) (lf 3457353) (lf 5682272791614206427148) (lf 1597603)) (node (lf 125905692565667) (lf 8855355975473992138780) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575865442438) (lf 8855491096656953032756) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1099004218327990436) (lf 9372063007504822370404) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 253969) (lf 3408255) (lf 936830093333495828) (lf 253969)) (node (lf 58827831861283) (lf 8265006128515753967656) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 1053968763756265526) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 1130493676758532122) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626117) (lf 112159246352438) (lf 7453250305681208459296) (lf 99516339626117)) (node (lf 132504104607919) (lf 1144008871808253996) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151174) (lf 8634103152771341254720) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 1130534361910591562) (lf 2056437) (lf 2056437))) (node (node (lf 87971467575444) (lf 1035953267681312868) (lf 7674755358550294872112) (lf 87971467575444)) (node (lf 12550758555) (lf 7896044232040197341236) (lf 12550758555) (lf 12550758555)) (node (lf 696349) (lf 9150666041026793046100) (lf 696349) (lf 696349)) (node (lf 3285391) (lf 738665112659066888) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3178845) (lf 7453250294686092181516) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 8412724189696705167388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973254153) (lf 1053947873035026486) (lf 5973254153) (lf 5973254153)) (node (lf 135805726941351) (lf 1130496974085505032) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 1008892087766876188) (lf 720658410730946582) (lf 1695879)) (node (lf 26941055131661) (lf 8265096200508301541416) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 9150503897146556252218) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 1130517866417356832) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86871553228934) (lf 131950724382774) (lf 7674611236765148987428) (lf 86871553228934)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 8265105227498765598796) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007269) (lf 630578721601978376) (lf 2007269) (lf 2007269))) (node (node (lf 1302683) (lf 6641584557038233780252) (lf 972885278631592004) (lf 1302683)) (node (lf 4362477601) (lf 7822338320538517733428) (lf 4362477601) (lf 4362477601)) (node (lf 140202833862863) (lf 9371972927815693402198) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 7969759126551875895304) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79174032212100) (lf 3342697) (lf 6493929535256949604372) (lf 79174032212100)) (node (lf 2751782949) (lf 774711500924616744) (lf 2751782949) (lf 2751782949)) (node (lf 113813212455107) (lf 1008922871206674486) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642341) (lf 1130494775330652172) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940489) (lf 1035920282600914984) (lf 882787997316579350) (lf 9731940489)) (node (lf 1062946280693907596) (lf 9150593959243499175976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 9150666026733141884986) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452495) (lf 137999850209318) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 270345) (lf 1008918475777507404) (lf 765703203097755686) (lf 270345)) (node (lf 134152566636692) (lf 1144008871808548908) (lf 134152566636692) (lf 134152566636692)) (node (lf 8120901717) (lf 9150611993433217990732) (lf 8120901717) (lf 8120901717)) (node (lf 16712130775) (lf 6272568599774962565128) (lf 16712130775) (lf 16712130775))) (node (node (lf 123705863938193) (lf 810733698457960476) (lf 999913473465630800) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 9150539922645040398388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1053968763756265562) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309863) (lf 7674737322161552801800) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 6051198665889813790732) (lf 1204357)) (node (lf 15235113123) (lf 8633913981795782049820) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 8855446060660679245876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 9371999954911015813216) (lf 15772442787) (lf 15772442787))) (node (node (lf 95118293082253) (lf 3375481) (lf 7453277320681902964756) (lf 95118293082253)) (node (lf 92919941079177) (lf 1026913080728535080) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 139646433181750) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411765419) (lf 1130494776001740822) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 918833289358835764) (lf 8191102050933888303130) (lf 14161207443)) (node (lf 1450033) (lf 9371756731943835041836) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1026926274868363328) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507124990160) (lf 1130525565414785092) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1286173) (lf 128649974726663) (lf 7674737340853250474026) (lf 1286173)) (node (lf 532521) (lf 864790088797044788) (lf 532521) (lf 532521)) (node (lf 6107521051) (lf 9150593983432754987092) (lf 6107521051) (lf 6107521051)) (node (lf 210015244697694) (lf 7969714090555602108424) (lf 210015244697694) (lf 210015244697694)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 7674521151578461880332) (lf 1409392645)) (node (lf 125905692598437) (lf 8265096193911231774748) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047012421) (lf 9372026952319524274228) (lf 7047012421) (lf 7047012421)) (node (lf 61029942616135) (lf 9150666050922397696102) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647215) (lf 3539327) (lf 7453178242589612261398) (lf 647215)) (node (lf 102816082665643) (lf 8855301938875533361192) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 1080992560946430006) (lf 7449731147) (lf 7449731147)) (node (lf 8855504637150434525356) (lf 1130511268944838682) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733704834072708) (lf 117657073008694) (lf 8781532972581023940640) (lf 810733704834072708)) (node (lf 106114751766673) (lf 9371783753541599313964) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110882003) (lf 9150620994035402981440) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 1130525566756962392) (lf 2056439) (lf 2056439))) (node (node (lf 1302559) (lf 1080989264223535204) (lf 7969930285327948841008) (lf 1302559)) (node (lf 17114341563) (lf 9371783757939645825076) (lf 17114341563) (lf 17114341563)) (node (lf 53332690034775) (lf 1026938369496268886) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 7305658325498614562824) (lf 3482023) (lf 3482023)))) (node (node (node (lf 73735) (lf 3342687) (lf 7674638245168773726220) (lf 73735)) (node (lf 88859811084653856798556166) (lf 9371954881531346681884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094281) (lf 954875276826345526) (lf 7047094281) (lf 7047094281)) (node (lf 1108016365720846502) (lf 1103492968507588616) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 7305658333195195957270) (lf 7600842271574581133446)) (node (lf 1351104630041640972) (lf 9371900844932887904296) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7583965263) (lf 8855392020763685584954) (lf 7583965263) (lf 7583965263)) (node (lf 132507192090831) (lf 1130500274499485732) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214780949) (lf 102263910252602) (lf 7674638258362913259556) (lf 2214780949)) (node (lf 12148170899) (lf 9371900847131911159852) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 1053954470105006156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 6272559592575707807752) (lf 8523817079) (lf 8523817079))) (node (node (lf 1826975) (lf 7822176177757792567324) (lf 936857581124190278) (lf 1826975)) (node (lf 1597507) (lf 8486421107193269551156) (lf 1597507) (lf 1597507)) (node (lf 1144037465621446862) (lf 9372026971011221946454) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3490073) (lf 7453277314084833198088) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92368641532036) (lf 3457387) (lf 7674521155976508391444) (lf 92368641532036)) (node (lf 26940786663433) (lf 9371720700947792756776) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 1080980466318344246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500738601) (lf 1130514566540247052) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715081) (lf 1080956278874701864) (lf 891795196571336726) (lf 10805715081)) (node (lf 3288719403) (lf 8855473075661373751336) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118928) (lf 8412634137495366893632) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 9372026984762365821102) (lf 1130512369530224682) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269787) (lf 1117004867103031372) (lf 7674728331454972461094) (lf 1269787)) (node (lf 4362526773) (lf 8855446056262632734764) (lf 4362526773) (lf 4362526773)) (node (lf 794713) (lf 8265105231896812109908) (lf 794713) (lf 794713)) (node (lf 1144050661371723990) (lf 7453160220494521352200) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1008894837821505680) (lf 8264952078723155656732) (lf 1071975465952804952) (lf 1008894837821505680)) (node (lf 5704884293) (lf 8412679166894570913844) (lf 5704884293) (lf 5704884293)) (node (lf 123709958062240) (lf 1080992560946430042) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244331) (lf 8781541966586139164680) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 7231790286609372577804) (lf 1204359)) (node (lf 55528357437477) (lf 864776896402423836) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 8634103146174271488052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727339076) (lf 8634112179761805312100) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 112711552835717) (lf 3473785) (lf 7674728321559367811092) (lf 112711552835717)) (node (lf 96768366002340) (lf 1116985074618122280) (lf 96768366002340) (lf 96768366002340)) (node (lf 1062963875027697860) (lf 1080987063388209206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9224435015574619766954) (lf 1130512368188047382) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1220629) (lf 98965375369268) (lf 8191246166121964421146) (lf 1220629)) (node (lf 91882494649641645491191848) (lf 954857684640120876) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9002984002601856041108) (lf 1116998268757950528) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506990543024) (lf 1130522267014070342) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1946378253) (lf 136348770959450) (lf 972870984980430890) (lf 1946378253)) (node (lf 1531963) (lf 98962086740020) (lf 1531963) (lf 1531963)) (node (lf 794715) (lf 9150611997831264501844) (lf 794715) (lf 794715)) (node (lf 17114783967) (lf 6125057697579801018376) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 4630814725) (lf 3375445) (lf 6272586616372495335436) (lf 4630814725)) (node (lf 99517413499013) (lf 9150539909450900865052) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436399625) (lf 1144016568389681206) (lf 5436399625) (lf 5436399625)) (node (lf 65428391780391) (lf 1130480481410842632) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1302673) (lf 85770967105564) (lf 6125039690877872898070) (lf 1302673)) (node (lf 129205167022243) (lf 8265060171711282511912) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 1144046255204073526) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929871) (lf 1130517866014703642) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 954862087519248516) (lf 123154631229494) (lf 8781541979780278698016) (lf 954862087519248516)) (node (lf 132504104607913) (lf 8412580083304722071596) (lf 132504104607913) (lf 132504104607913)) (node (lf 122610110881943) (lf 954875277229064268) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 5534653800828964536328) (lf 2056419) (lf 2056419))) (node (node (lf 2080595991) (lf 1080990363466727526) (lf 8781650074967428808752) (lf 2080595991)) (node (lf 17114292383) (lf 864790090541957172) (lf 17114292383) (lf 17114292383)) (node (lf 69825364451415) (lf 1117010363385856086) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 8191102041038283653128) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122439) (lf 3391845) (lf 882782499758440460) (lf 1122439)) (node (lf 127005338443943) (lf 8855473069064303984668) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593280008) (lf 1026932871938015286) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 9076870067985174806694) (lf 1130525561388253192) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 92368305307688) (lf 7453250300183650320406) (lf 3288473613)) (node (lf 95119232770189) (lf 1008898681950912552) (lf 95119232770189) (lf 95119232770189)) (node (lf 7584096337) (lf 1035930175722438714) (lf 7584096337) (lf 7584096337)) (node (lf 132507192058031) (lf 1130496976098770982) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 270359) (lf 1026926277485690944) (lf 7674728330355460833316) (lf 270359)) (node (lf 1482805) (lf 8486466138791496826924) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 8412724216084984234060) (lf 5973401685) (lf 5973401685)) (node (lf 8523800679) (lf 7453151213295266594824) (lf 8523800679) (lf 8523800679))) (node (node (lf 4362346525) (lf 9150341751067296202780) (lf 999907975907491910) (lf 4362346525)) (node (lf 13624713411) (lf 9371864822732938641460) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918370892693662) (lf 1080987063388209242) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326235) (lf 7305793433487435923464) (lf 3326235) (lf 3326235)))) (node (node (node (lf 614411) (lf 3342703) (lf 7453178241490100633620) (lf 614411)) (node (lf 57727112241161) (lf 810740297943646248) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 1008923970718318646) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584161833) (lf 1130485979774369812) (lf 7584161833) (lf 7584161833))) (node (node (lf 14027071633) (lf 954857688331354156) (lf 8191264178321450680342) (lf 14027071633)) (node (lf 7449468971) (lf 9371999924124690235432) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 954868680159297600) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 1130525563669954602) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738740763) (lf 1117009264881107028) (lf 7969930279830390702118) (lf 50031738740763)) (node (lf 4362526761) (lf 9150611975841031946284) (lf 4362526761) (lf 4362526761)) (node (lf 136903762043093) (lf 9371909876321398472788) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712122612) (lf 675614717875765256) (lf 16712122612) (lf 16712122612))) (node (node (lf 1335331) (lf 864776894657511452) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 9150548929844295155764) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1144046255204073562) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 909801898499457032) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286727) (lf 3260721) (lf 8191327221019652587528) (lf 286727)) (node (lf 11476967587) (lf 1026906483658768412) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1053941275965472820) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 9371972933313251541088) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155085) (lf 3482023) (lf 7305649324896429572116) (lf 1155085)) (node (lf 7046766629) (lf 9150395800859894513704) (lf 7046766629) (lf 7046766629)) (node (lf 42336231399437) (lf 1144031961552699446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 1103492969312894996) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 8781650060673777647638) (lf 1812127763)) (node (lf 16040468655) (lf 7822230229749414133804) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138928) (lf 1130514568956166192) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 102815008792731) (lf 1035945571099918422) (lf 7969786166841337839658) (lf 102815008792731)) (node (lf 991287) (lf 9371981911925203976236) (lf 991287) (lf 991287)) (node (lf 136354006221012) (lf 1080980466318393428) (lf 136354006221012) (lf 136354006221012)) (node (lf 2056379) (lf 7453178234893030866952) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597579) (lf 3260743) (lf 8191020978444014092300) (lf 1597579)) (node (lf 99517145063587) (lf 8265060165114212745244) (lf 99517145063587) (lf 99517145063587)) (node (lf 963883583311200390) (lf 8855473082258443518004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307497435301) (lf 9150639028225121796196) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 7969903248337021779988) (lf 7527046286980976582794)) (node (lf 1400875) (lf 8855274917277769089064) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1080989262411497526) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 137998776467478) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516339626131) (lf 1116991672695062580) (lf 1071941381092343834) (lf 99516339626131)) (node (lf 132503030849709) (lf 1035922479140749356) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 9150593972437638709312) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 1130522267282505802) (lf 679987) (lf 679987))) (node (node (lf 86322065875085) (lf 1117015861950873696) (lf 7453376415266868084784) (lf 86322065875085)) (node (lf 1414162721943142426) (lf 1080962874132054068) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794701) (lf 8855491114249139077204) (lf 794701) (lf 794701)) (node (lf 3219847) (lf 7453223270889304653832) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 7969732107153134878732) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 1080949679992815644) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047094341) (lf 1008911876090232886) (lf 7047094341) (lf 7047094341)) (node (lf 131407143526567) (lf 1103469878763061256) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 954848892238331932) (lf 7674566193072293806102) (lf 1695883)) (node (lf 8633913991695749628042) (lf 9150503887250951602216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972619) (lf 9150449853951027707962) (lf 14966972619) (lf 14966972619)) (node (lf 61030076833871) (lf 1130496975696117792) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5838725143) (lf 128651921014838) (lf 7453232293481722200100) (lf 5838725143)) (node (lf 8855301943827497320592) (lf 7896161321232462676012) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631447) (lf 9150539935839179931724) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 1319071) (lf 1117024658043895920) (lf 909834883848290372) (lf 1319071)) (node (lf 139650863055006) (lf 8855301945472603127860) (lf 139650863055006) (lf 139650863055006)) (node (lf 123710025162959) (lf 8855446079352376918102) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244303) (lf 7305676339897124077576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2751602697) (lf 3359079) (lf 5682272796012252938260) (lf 2751602697)) (node (lf 1035923583015338118) (lf 774711498508697640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1144026463994478646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584161895) (lf 1130485979237498892) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288604689) (lf 1026913083077722152) (lf 7453367393773962166294) (lf 3288604689)) (node (lf 130303739076749) (lf 1144006672785293352) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 9371981919621785370682) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411994799) (lf 1130517866820010022) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 270357) (lf 963882479772155980) (lf 936838889426518052) (lf 270357)) (node (lf 134152566751396) (lf 1053936877918961708) (lf 134152566751396) (lf 134152566751396)) (node (lf 729175) (lf 9371954907919625748556) (lf 729175) (lf 729175)) (node (lf 7986667575) (lf 5682272789415183171592) (lf 7986667575) (lf 7986667575))) (node (node (lf 123705863954589) (lf 8486276978811053899804) (lf 8191327260602071187536) (lf 123705863954589)) (node (lf 15235342531) (lf 8486457135990288580660) (lf 15235342531) (lf 15235342531)) (node (lf 6510223393) (lf 1080989262411497562) (lf 6510223393) (lf 6510223393)) (node (lf 3162407) (lf 882780300735184904) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 5534689831825006821388) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1116978477548355612) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 8412724202890844700724) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 9371981940512506298464) (lf 15504007363) (lf 15504007363))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 7453250299084138692628) (lf 80999653353768227677749252)) (node (lf 57727649128457) (lf 954855485616865320) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 128649974726710) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900137643) (lf 1103469879702585366) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161191059) (lf 1144008872681259052) (lf 720660609754202138) (lf 14161191059)) (node (lf 1433767) (lf 8486313016404165951532) (lf 1433767) (lf 1433767)) (node (lf 12544182333624451366932) (lf 8634040102376557953088) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192107185) (lf 138000521297968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 837756402579759242) (lf 1144031962157006934) (lf 7674728333653995716650) (lf 837756402579759242)) (node (lf 434217) (lf 9150666019036560490540) (lf 434217) (lf 434217)) (node (lf 6376087627) (lf 8486511196778003169364) (lf 6376087627) (lf 6376087627)) (node (lf 2089087) (lf 7305631303900850290696) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3490121) (lf 7231799293808627335180) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 9150503880653881835548) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489704943750) (lf 9150639001836842729524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 8855491124144743727206) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 253963) (lf 3441023) (lf 5903651740395191353366) (lf 253963)) (node (lf 90067113590792198824411146) (lf 8412580081105698816040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1080990361923141686) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 1130494776270176282) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 116557292929078) (lf 7453277327278972731424) (lf 117108525670533)) (node (lf 106114751766697) (lf 837764094731173932) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038939215151126) (lf 9150611986836148224064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 1130525566220091472) (lf 2007267) (lf 2007267))) (node (node (lf 87971467575436) (lf 1035953267949748324) (lf 7969903263730184568880) (lf 87971467575436)) (node (lf 1126002723126591642) (lf 8486340042399976734772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 630813) (lf 9372026969911710318676) (lf 630813) (lf 630813)) (node (lf 3318163) (lf 6272640657369000624136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3211615) (lf 7969759128750899150860) (lf 13221666949)) (node (lf 1368103) (lf 8634085118581622439964) (lf 1368103) (lf 1368103)) (node (lf 7046995977) (lf 1080969471201902646) (lf 7046995977) (lf 7046995977)) (node (lf 131407143297191) (lf 1130500272620437512) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 1026906486276390940) (lf 8781370837496880168982) (lf 1433759)) (node (lf 24741897609229) (lf 8412670153098246389800) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 9371864826031473524794) (lf 16040845519) (lf 16040845519)) (node (lf 110621361574202983892762670) (lf 1130525562998865952) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 963857191810515078) (lf 136348502523958) (lf 7969759141945038684196) (lf 963857191810515078)) (node (lf 3959873587) (lf 8634031084182186917932) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 1008918473160212556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007253) (lf 5534689829625983565832) (lf 2007253) (lf 2007253))) (node (node (lf 14966579355) (lf 756690502929416220) (lf 1071964470836527172) (lf 14966579355)) (node (lf 175926222913568) (lf 7896125296833490157620) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862815) (lf 8634112172065223917654) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227925) (lf 765686710423339016) (lf 3227925) (lf 3227925)))) (node (node (node (lf 756683911430455428) (lf 3359083) (lf 7231799298206673846292) (lf 756683911430455428)) (node (lf 22542605918217) (lf 8486276985408123666472) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 1026937269984591926) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161893) (lf 1130496974353940492) (lf 7584161893) (lf 7584161893))) (node (node (lf 10805715085) (lf 1053934680841994280) (lf 7674737329858134196246) (lf 10805715085)) (node (lf 1062944631225090188) (lf 8486529186987256873000) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353681) (lf 7822338327135587500096) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452463) (lf 1130534359494672422) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 729121) (lf 1008918476045942860) (lf 7453277330577507614758) (lf 729121)) (node (lf 3691405351) (lf 8412724198492798189612) (lf 3691405351) (lf 3691405351)) (node (lf 729173) (lf 9150639015030982262860) (lf 729173) (lf 729173)) (node (lf 17114783975) (lf 6493929528659879837704) (lf 17114783975) (lf 17114783975))) (node (node (lf 123708011454621) (lf 7084360458003596869660) (lf 8781650092559614853200) (lf 123708011454621)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 1080990361923141722) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326247) (lf 7969885227341442498568) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 6124985642184786214924) (lf 1335429)) (node (lf 8338730055520019054755) (lf 8855274910680699322396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 9150593965840568942644) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8634112179769926238370) (lf 9150666047623862812768) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 112710479126669) (lf 3408249) (lf 7969786154746709934100) (lf 112710479126669)) (node (lf 97318121824393) (lf 1035920280117493800) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724033677) (lf 1026943867054456886) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234498250) (lf 1130496975025029142) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 12013756563) (lf 954862086109429812) (lf 7453250302382673575962) (lf 12013756563)) (node (lf 62126769446957) (lf 837764092583657516) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1035933474257322048) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990128) (lf 1130534361507938372) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143888236565) (lf 128652189450330) (lf 7674755355251759988778) (lf 18143888236565)) (node (lf 8120705065) (lf 918833285130797108) (lf 8120705065) (lf 8120705065)) (node (lf 52232909905947) (lf 9371954912317672259668) (lf 52232909905947) (lf 52232909905947)) (node (lf 210015244632158) (lf 8191075019440519381000) (lf 210015244632158) (lf 210015244632158)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 7969669056758351577100) (lf 2483134469)) (node (lf 99517145063557) (lf 8412670146501176623132) (lf 99517145063557) (lf 99517145063557)) (node (lf 4765294601) (lf 9372062981116543303732) (lf 4765294601) (lf 4765294601)) (node (lf 61029942616103) (lf 9372063008604333998182) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81605370723245044590002182) (lf 9060139019) (lf 7674539171474529533974) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 9150449844055423057960) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 1117021358502264886) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 1130512368456482842) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 9060433974) (lf 7674737335355692335136) (lf 954848892909928580)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748167) (lf 9150639008433912496192) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 138003608305758) (lf 2023651) (lf 2023651))) (node (node (lf 2214846491) (lf 1117018060974129252) (lf 936845486496284720) (lf 2214846491)) (node (lf 17114341551) (lf 7527136372163099492404) (lf 17114341551) (lf 17114341551)) (node (lf 69825498701915) (lf 1035945568885227606) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 7453232278088559411208) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3490145) (lf 7969786150348663422988) (lf 188423)) (node (lf 88859811120685952419553286) (lf 8634103132980131954716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159817) (lf 963882476215304246) (lf 7047159817) (lf 7047159817)) (node (lf 1071983720075411622) (lf 1130514566271811592) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187857) (lf 810740300963545128) (lf 7453232285785140805654) (lf 1187857)) (node (lf 1351106279510409228) (lf 963862685274521640) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6510223437) (lf 9150539925943575281722) (lf 6510223437) (lf 6510223437)) (node (lf 132507192090799) (lf 1130514568150859812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675913) (lf 1008908580441292858) (lf 7969786163542802956324) (lf 1543675913)) (node (lf 12550824099) (lf 963864884297777196) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 1080976068271882316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 6493920521460625080328) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 756690505345335324) (lf 8781587036667273412678) (lf 1318945)) (node (lf 5033730115) (lf 8633995059783214399540) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 1026943867054456922) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162395) (lf 7674638242969750470664) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106507) (lf 3244399) (lf 7969669061156398088212) (lf 106507)) (node (lf 57727649128487) (lf 810740295527727144) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 1117009263874179126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047258153) (lf 1130517865075179532) (lf 7047258153) (lf 7047258153))) (node (node (lf 11879456905) (lf 1116985075625295912) (lf 8781541974282720559126) (lf 11879456905)) (node (lf 3288719399) (lf 9150620980841263448104) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670224) (lf 8855355995265201438784) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9372026984762097385646) (lf 1130514568553513002) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437673631771) (lf 116557561413716) (lf 7969876236634862157862) (lf 32437673631771)) (node (lf 3691421737) (lf 9150593961442522431532) (lf 3691421737) (lf 3691421737)) (node (lf 8120967257) (lf 8634040113371674230868) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 7674521149379438624776) (lf 2039929) (lf 2039929))) (node (node (lf 1008911880453079196) (lf 8486313007608072929308) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6778626117) (lf 8486466143189543338036) (lf 6778626117) (lf 6778626117)) (node (lf 123709957996704) (lf 1117021358502264922) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260715) (lf 7674755336560062316552) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 7305577262904345001996) (lf 1335431)) (node (lf 55528894308389) (lf 8265006121918684200988) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151171) (lf 8855464075059188760628) (lf 118211393151171) (lf 118211393151171)) (node (lf 1603338648727339044) (lf 8855473108646722584676) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112711552966797) (lf 3506553) (lf 7674737328758622568468) (lf 112711552966797)) (node (lf 792726454291169416) (lf 1144006672784998440) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 936861435992506508) (lf 1117015860944044086) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444022773874507946) (lf 1103492969447112726) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3557007381) (lf 1008905281637974068) (lf 891797395594592282) (lf 3557007381)) (node (lf 91882494582086001678942224) (lf 963864884029079596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1098995421161226388) (lf 1144019866924826688) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 974947) (lf 1130525565549002822) (lf 974947) (lf 974947))) (node (node (lf 18143888187405) (lf 139647037456474) (lf 7305793455477668479024) (lf 18143888187405)) (node (lf 32439015923739) (lf 1008905279020384308) (lf 32439015923739) (lf 32439015923739)) (node (lf 745557) (lf 9371972926716181774420) (lf 745557) (lf 745557)) (node (lf 17114718431) (lf 6272631650169745866760) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 7453178237092054122508) (lf 9463472261)) (node (lf 125906229502117) (lf 1008892084881145884) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159879) (lf 918839882200645686) (lf 7047159879) (lf 7047159879)) (node (lf 61029808136231) (lf 1130484879457419272) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 85771235541020) (lf 6272613643467817746454) (lf 1433745)) (node (lf 6862972516324592599178) (lf 8412634124301227360296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 1144050653250650166) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929839) (lf 1130525562596212762) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1237015) (lf 125353386082358) (lf 936836690403262496) (lf 1237015)) (node (lf 132503030800529) (lf 7822338316140471222316) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804250415303) (lf 8265096220299510841420) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 6051162634893771505672) (lf 2056403) (lf 2056403))) (node (node (lf 6375596059) (lf 1080990363735162982) (lf 7674737355146901635140) (lf 6375596059)) (node (lf 105565599940766) (lf 8265006135112823734324) (lf 105565599940766) (lf 105565599940766)) (node (lf 69825364451359) (lf 1144031961552732246) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244301) (lf 747672311913824264) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3424613) (lf 7674755338759085572108) (lf 1237127)) (node (lf 783718705347707014) (lf 8855491083462813499420) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1663051) (lf 1035940071326974006) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 137997836943368) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957261) (lf 918826692020633640) (lf 765694407004733462) (lf 5435957261)) (node (lf 130303739125925) (lf 1035920280117788712) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965201) (lf 8855446063959214129210) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735759) (lf 1130500274633703462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5972959255) (lf 1080969473014235200) (lf 882795693897973796) (lf 5972959255)) (node (lf 3557187621) (lf 9150548925446248644652) (lf 3557187621) (lf 3557187621)) (node (lf 5973401685) (lf 8486511192379956658252) (lf 5973401685) (lf 5973401685)) (node (lf 8523800663) (lf 7674512142180183867400) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509830173) (lf 774704901438930972) (lf 8781650087062056714310) (lf 6509830173)) (node (lf 14161584323) (lf 7896161325630509187124) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915261587614) (lf 1117015860944044122) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3211553) (lf 7453367386077380771848) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155211) (lf 3375473) (lf 7969687075554907602964) (lf 1155211)) (node (lf 3288670245) (lf 8264952085320225423400) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 1026938369496236086) (lf 1679437) (lf 1679437)) (node (lf 8121032745) (lf 1130488178797658132) (lf 8121032745) (lf 8121032745))) (node (node (lf 14027202705) (lf 94564040146951) (lf 7969930271034297679894) (lf 14027202705)) (node (lf 7449468967) (lf 9150666016837537234984) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8265096213702441074752) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913457) (lf 138000118644778) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85231410240267290920763402) (lf 1117009265149542484) (lf 936839988938145830) (lf 85231410240267290920763402)) (node (lf 532535) (lf 9371972904725949218860) (lf 532535) (lf 532535)) (node (lf 136904298930391) (lf 1008922871206723668) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 8781325793804024987656) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2617548835) (lf 918820090991263772) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9371909858729212428340) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1144050653250650202) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 8781559980984648679432) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286731) (lf 3309873) (lf 972852293282758664) (lf 286731)) (node (lf 12013838499) (lf 1035913683047727132) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1080962874132348980) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 8634112177562782056544) (lf 15369789635) (lf 15369789635))) (node (node (lf 42333143965709) (lf 3539313) (lf 7453223277486374420500) (lf 42333143965709)) (node (lf 57727112224777) (lf 9371756729744811786280) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996941) (lf 123151745499190) (lf 5167996941) (lf 5167996941)) (node (lf 1630363545429098538) (lf 1130514567077117972) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10134659219) (lf 1116987274648551468) (lf 1071939182069088278) (lf 10134659219)) (node (lf 11745452199) (lf 7896017206044386557996) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 9371900858127027437632) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792661942320) (lf 1130517867491098672) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 102814874558611) (lf 1080981567373705302) (lf 792726999885283370) (lf 102814874558611)) (node (lf 4362510377) (lf 8855491092258906521644) (lf 4362510377) (lf 4362510377)) (node (lf 136354476007638) (lf 1117009263874228308) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056429) (lf 693629116385280008) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1335443) (lf 3293511) (lf 666609717644263436) (lf 1335443)) (node (lf 125905424130211) (lf 8412634117704157593628) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035941177349128326) (lf 9150620987438333214772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008066820260036) (lf 9371999957110039068772) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 7527046286980775231620) (lf 3359103) (lf 8191264177221939052564) (lf 7527046286980775231620)) (node (lf 58827831877675) (lf 9371783751342576058408) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 1117018059967332406) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 1130534358420930582) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 1116991672963498036) (lf 7453223284083444187168) (lf 117108525670547)) (node (lf 106114751783081) (lf 1053936877918666796) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641470535) (lf 9371954901322555981888) (lf 52232641470535) (lf 52232641470535)) (node (lf 1666396739890462770) (lf 1130525565817438282) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88521223348365) (lf 1117015862219309152) (lf 7674737344151785357360) (lf 88521223348365)) (node (lf 12550824107) (lf 1116991671687888948) (lf 12550824107) (lf 12550824107)) (node (lf 794653) (lf 9150639019429028773972) (lf 794653) (lf 794653)) (node (lf 3227907) (lf 7674584199774221926408) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 738667311682322444) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 1116978477548650524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436383241) (lf 1026926274868150326) (lf 5436383241) (lf 5436383241)) (node (lf 127008828350631) (lf 1130491476527284232) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 963856091493089308) (lf 7969714098252183502870) (lf 1302663)) (node (lf 1417261) (lf 7896161319033439420456) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8486421110491804434490) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324303) (lf 1130500274231050272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5838921751) (lf 128652189450294) (lf 747687705076613156) (lf 5838921751)) (node (lf 8855301943827497287824) (lf 954857685043019820) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 135804653068487) (lf 9371900864724097204300) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056518695862450) (lf 7674476113383164837896) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966595743) (lf 1117024658312331376) (lf 7969930296323065118788) (lf 14966595743)) (node (lf 139650460401822) (lf 9150449850652492824628) (lf 139650460401822) (lf 139650460401822)) (node (lf 140202833862871) (lf 9150593984532266614870) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 7453250292487068925960) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335881) (lf 3424615) (lf 5903633724897170210836) (lf 335881)) (node (lf 1384489) (lf 7527046293573482151976) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385855918090) (lf 963886874261880886) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121032807) (lf 1130488178260787212) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436088337) (lf 1026913083346157608) (lf 7674728322658879438870) (lf 5436088337)) (node (lf 792728653582860428) (lf 8634085125178692206632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353741) (lf 8855491099955487916090) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 1130522264866586662) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 172041) (lf 112159246467148) (lf 972867686445547556) (lf 172041)) (node (lf 134152566751380) (lf 1080958476085837868) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120901719) (lf 8486529206778466173004) (lf 8120901719) (lf 8120901719)) (node (lf 17114800375) (lf 5903633718300100444168) (lf 17114800375) (lf 17114800375))) (node (node (lf 123708011454623) (lf 8855211860285916020764) (lf 972891875701358672) (lf 123708011454623)) (node (lf 14161633475) (lf 8634031088580233429044) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 1117018059967332442) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211559) (lf 8781532959386884407304) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 5682263784414951669772) (lf 1106053)) (node (lf 15235080355) (lf 1144000075715231772) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 8486511179185817124916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007331) (lf 8855491120846208843872) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 7969759133148945661972) (lf 81000833945388945089052676)) (node (lf 7046766601) (lf 92365016973352) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082829) (lf 131948912263222) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962059) (lf 1130491477466808342) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10403111059) (lf 98965106638900) (lf 7453223280784909303834) (lf 10403111059)) (node (lf 16040452263) (lf 8855247897879028072492) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 9150548936441364922432) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507191877809) (lf 1130534360165761072) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 837755303000948874) (lf 123154362794074) (lf 7969876238833885413418) (lf 837755303000948874)) (node (lf 8120606761) (lf 9372026947921477763116) (lf 8120606761) (lf 8120606761)) (node (lf 6376087579) (lf 8634085149367948017748) (lf 6376087579) (lf 6376087579)) (node (lf 1720444884563640414) (lf 7453205256490795139080) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 872488965) (lf 3162443) (lf 7305586270103599759372) (lf 872488965)) (node (lf 99517413531813) (lf 9371864809538799108124) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436399685) (lf 9371999930721760002100) (lf 5436399685) (lf 5436399685)) (node (lf 1099008066820014244) (lf 9150639029324633423974) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 385055) (lf 3473791) (lf 6272586621870053474326) (lf 385055)) (node (lf 90068884478223274941366282) (lf 8486367057400671240232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1117019159478976566) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 1130496975293464602) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 116557561364534) (lf 7305793446681575456800) (lf 117110136348821)) (node (lf 97318390276241) (lf 8412553061706957799468) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511405016791359471638) (lf 9371972915721065496640) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007251) (lf 138002668781648) (lf 2007251) (lf 2007251))) (node (node (lf 86321998758028) (lf 1053967666190827620) (lf 8191264192615101841456) (lf 86321998758028)) (node (lf 12953542831) (lf 8633913994989921583156) (lf 12953542831) (lf 12953542831)) (node (lf 12839366270349736509468) (lf 9372062998708729348180) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 765688909446594572) (lf 13221798021)) (node (lf 56628540153895) (lf 8855446047466539712540) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159889) (lf 1116998268757737526) (lf 7047159889) (lf 7047159889)) (node (lf 135805189808295) (lf 1130511267736879112) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 1053928084040663068) (lf 7453223278585886048278) (lf 1695903)) (node (lf 26941055082509) (lf 8634031081983163662376) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 954865381624414266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090855) (lf 1130534359092019232) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117657878806662) (lf 136348770959414) (lf 765702103586127908) (lf 117657878806662)) (node (lf 12550840499) (lf 8855392013067104190508) (lf 12550840499) (lf 12550840499)) (node (lf 8191327264458147414166) (lf 1026932871938129996) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007221) (lf 5682263782215928414216) (lf 2007221) (lf 2007221))) (node (node (lf 1302679) (lf 7084306414808068325404) (lf 909835983359918150) (lf 1302679)) (node (lf 12953460897) (lf 918833286070501428) (lf 12953460897) (lf 12953460897)) (node (lf 140202699579599) (lf 9371981935014948159574) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227927) (lf 7231916385199915925512) (lf 3227927) (lf 3227927)))) (node (node (node (lf 92368171745412) (lf 3391851) (lf 7305586274501646270484) (lf 92368171745412)) (node (lf 57727112241189) (lf 8633850937998068514856) (lf 57727112241189) (lf 57727112241189)) (node (lf 129206375243971) (lf 1035944469373550646) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454227497) (lf 1130500272888872972) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456909) (lf 1053934681110429736) (lf 7969885235038023893014) (lf 11879456909)) (node (lf 1062946280693858444) (lf 8855464068462118993960) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670284) (lf 918839883140268096) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762366017710) (lf 1130500274902138922) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 729097) (lf 1053954472319729740) (lf 792724800862027814) (lf 729097)) (node (lf 3691307031) (lf 8486511174787770613804) (lf 3691307031) (lf 3691307031)) (node (lf 8120901717) (lf 9150666036628746534988) (lf 8120901717) (lf 8120901717)) (node (lf 17114783959) (lf 7231799291609604079624) (lf 17114783959) (lf 17114783959))) (node (node (lf 123708011454609) (lf 7822230220953321111580) (lf 1071971067906293840) (lf 123708011454609)) (node (lf 6778560579) (lf 963869282344288308) (lf 6778560579) (lf 6778560579)) (node (lf 123709622460577) (lf 1117019159478976602) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162411) (lf 8191246156226359771144) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 6272559594774731063308) (lf 1597573)) (node (lf 1351717) (lf 7527136358968959959068) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9372026976508780085344) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3424633) (lf 7305793440084505690132) (lf 112711552868493)) (node (lf 97318121808009) (lf 1053934678895411240) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323533) (lf 1035951066443415606) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234498218) (lf 1130500273559961622) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14161240211) (lf 963869285364187188) (lf 7453277323980437848090) (lf 14161240211)) (node (lf 62125695672337) (lf 864785690750533676) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070630109380) (lf 1053947873035239488) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1085498367919390896) (lf 1130514570432561222) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143888236557) (lf 131950724382810) (lf 7969903260431649685546) (lf 18143888236557)) (node (lf 991297) (lf 954862082686631988) (lf 991297) (lf 991297)) (node (lf 52232909840411) (lf 8634103163766457532500) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 720650714149552136) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 675616916899020812) (lf 4630618117)) (node (lf 125906229469349) (lf 8486457122796149047324) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973352519) (lf 864793387331960886) (lf 5973352519) (lf 5973352519)) (node (lf 57731273252903) (lf 9150666053121420951658) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187979) (lf 774704907143184412) (lf 8191048005539336503318) (lf 1187979)) (node (lf 102816082649251) (lf 7822338313941447966760) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731143) (lf 1144042956669141046) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 1103492969715548186) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 954862087519248530) (lf 9328869430) (lf 7969885240535582031904) (lf 954862087519248530)) (node (lf 132503030833297) (lf 864785692495446060) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 9371999937318829768768) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 1130534363252768862) (lf 2023635) (lf 2023635))) (node (node (lf 2214846487) (lf 1117018061242564708) (lf 972874283515314224) (lf 2214846487)) (node (lf 17114341535) (lf 7822284277342989189172) (lf 17114341535) (lf 17114341535)) (node (lf 69825498701911) (lf 1053959967663145046) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 7674593206973476683784) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3514795) (lf 792710507210866700) (lf 319495)) (node (lf 88859811120685952352403462) (lf 8855464061865049227292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532535098593296452) (lf 112156226453558) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1108012517094375590) (lf 1130517864806744072) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1140957193) (lf 810740301231980584) (lf 747680008495218710) (lf 1140957193)) (node (lf 97318390292645) (lf 8412679160297501147176) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965261) (lf 9371900854828492554298) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 1130525563267301412) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 188437) (lf 1116994971498381370) (lf 792723701350400036) (lf 188437)) (node (lf 12550824083) (lf 8265105209906579554348) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 1117004865827717196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7231790284410349322248) (lf 8121147479) (lf 8121147479))) (node (node (lf 53328528793629) (lf 8264898035527627112476) (lf 8191327255104513048646) (lf 53328528793629)) (node (lf 5033746499) (lf 8855355988668131672116) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621446814) (lf 1035951066443415642) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195163) (lf 8191147077034557440008) (lf 3195163) (lf 3195163)))) (node (node (node (lf 221195) (lf 3285391) (lf 675621314945531924) (lf 221195)) (node (lf 2751782921) (lf 7084360464600666636328) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576194228362) (lf 1144030862041055286) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8121098345) (lf 1130525561656688652) (lf 8121098345) (lf 8121098345))) (node (node (lf 14026940553) (lf 1116985075893731368) (lf 7674755344256643710998) (lf 14026940553)) (node (lf 7449485359) (lf 8855491090059883266088) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898653840) (lf 9150503900445091135552) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9372022478413690945710) (lf 1130517867088445482) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50029859676187) (lf 1008922873824018516) (lf 7674737338654227218470) (lf 50029859676187)) (node (lf 450613) (lf 8486529189186280128556) (lf 450613) (lf 450613)) (node (lf 991321) (lf 8855401042256591503444) (lf 991321) (lf 991321)) (node (lf 8121032793) (lf 7969669054559328321544) (lf 8121032793) (lf 8121032793))) (node (node (lf 1008911880453079184) (lf 8633886960198017777692) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6778691653) (lf 8634040095779488186420) (lf 6778691653) (lf 6778691653)) (node (lf 1013431976446263456) (lf 1144042956669141082) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309867) (lf 7969903241739952013320) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 7453151215494289850380) (lf 1597575)) (node (lf 55528894341157) (lf 9150449837458353291292) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 9150611980239078457396) (lf 127007486173379) (lf 127007486173379)) (node (lf 1603336999258325028) (lf 9150621013826612281444) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 6346382602072256233604) (lf 3539321) (lf 7969885233938512265236) (lf 6346382602072256233604)) (node (lf 92919873962120) (lf 7822257249148155150376) (lf 92919873962120) (lf 92919873962120)) (node (lf 1062963875027697804) (lf 1144037459110920246) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177963) (lf 1130514567211335702) (lf 16175177963) (lf 16175177963))) (node (node (lf 5704491029) (lf 1008905281906409524) (lf 909811794104107034) (lf 5704491029)) (node (lf 91882494649641645491159056) (lf 94564040228908) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098997070629994644) (lf 8412724209487914467392) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 974899) (lf 138001997692998) (lf 974899) (lf 974899))) (node (node (lf 2214830093) (lf 1026943869403299936) (lf 7453367408067613327408) (lf 2214830093)) (node (lf 172627285393450) (lf 1026919677798301748) (lf 172627285393450) (lf 172627285393450)) (node (lf 745549) (lf 8634112170965712289876) (lf 745549) (lf 745549)) (node (lf 1148555360443678942) (lf 6493992579054663139336) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 7453205258689818394636) (lf 10000343173)) (node (lf 125905692565637) (lf 1026906483659063324) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973270537) (lf 954868679756480566) (lf 5973270537) (lf 5973270537)) (node (lf 108203214782563847118798918) (lf 1103464381204840456) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695889) (lf 837755301926486044) (lf 7231844335302459260950) (lf 1695889)) (node (lf 8633859947400709554314) (lf 8486421100596199784488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 7822284280641524072506) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 137999044902938) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3691175955) (lf 125353654517814) (lf 972865487422292000) (lf 3691175955)) (node (lf 132504104607889) (lf 918828888023990316) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441649815) (lf 8486457149184428113996) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 6272523563778688778248) (lf 2056371) (lf 2056371))) (node (node (lf 6375596055) (lf 1117019160754192486) (lf 7969885260326791331908) (lf 6375596055)) (node (lf 139650863153326) (lf 8412580087702768582708) (lf 139650863153326) (lf 139650863153326)) (node (lf 69825364418639) (lf 8412724221582542372950) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293453) (lf 8781397851398063046664) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3457381) (lf 7969903243938975268876) (lf 1368199)) (node (lf 8486285992611741450374) (lf 9150638988642703196188) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979623499) (lf 1053954470104891446) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755045) (lf 1130534357481406472) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731785) (lf 918826692289069096) (lf 7453277321781414592534) (lf 2214731785)) (node (lf 97318390243469) (lf 1053934678895706152) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 9150611983537613340730) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203907735727) (lf 1130512369261789222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 188425) (lf 1116998269764829248) (lf 7674737337554715590692) (lf 188425)) (node (lf 3557072917) (lf 1008900880974168108) (lf 3557072917) (lf 3557072917)) (node (lf 6510288983) (lf 8634085144969901506636) (lf 6510288983) (lf 6510288983)) (node (lf 8523800631) (lf 7969660047360073564168) (lf 8523800631) (lf 8523800631))) (node (node (lf 6510092321) (lf 7527046286976412385308) (lf 1071965570348154950) (lf 6510092321)) (node (lf 15235326147) (lf 954862083089530932) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1144037459110920282) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7674728314962298044424) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1269899) (lf 3408241) (lf 7453205263087864905748) (lf 1269899)) (node (lf 26940786647049) (lf 8412526037910170271784) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 1035945568885194806) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487820840) (lf 1130491477332590612) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 7674638256168252833928) (lf 94567060422700) (lf 8191291199919214952470) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 9372026945722454507560) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 8412670166292385923136) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 1130534359763107882) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590831888008332066826) (lf 117656804606038) (lf 972868785957175334) (lf 85232590831888008332066826)) (node (lf 8120705079) (lf 8634112148975479734316) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930389) (lf 1026937269984641108) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712106200) (lf 6125012661583527231496) (lf 16712106200) (lf 16712106200))) (node (node (lf 2885984291) (lf 954848888547098652) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1008905279020679220) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 8486529217773582450784) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 7969930263337716285448) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286739) (lf 3391797) (lf 999873891047030792) (lf 286739)) (node (lf 15235063971) (lf 1053928081825644572) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1116991671688183860) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 8855473106447699329120) (lf 15369789603) (lf 15369789603))) (node (node (lf 42333143932933) (lf 3359091) (lf 7453232284685629177876) (lf 42333143932933)) (node (lf 3288670217) (lf 864783491727278120) (lf 3288670217) (lf 3288670217)) (node (lf 44535388872717) (lf 125351037190198) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545428901930) (lf 1130534358286712852) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403094675) (lf 1116987274916986924) (lf 6125039693076896153626) (lf 10403094675)) (node (lf 1433771) (lf 810742496966901804) (lf 1433771) (lf 1433771)) (node (lf 14430134419) (lf 963875879414054976) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792259289136) (lf 1130522265537675312) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 6862900449933387776138) (lf 1117010364392734806) (lf 7305793452179133595690) (lf 6862900449933387776138)) (node (lf 532533) (lf 9150638997438796218412) (lf 532533) (lf 532533)) (node (lf 136354476007636) (lf 1144030862041104468) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007277) (lf 6125039683181291503624) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597587) (lf 3424585) (lf 8781316788803793485836) (lf 1597587)) (node (lf 99517413499043) (lf 8486421093999130017820) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 9371981916323250487348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008066820260004) (lf 9150666049822886068324) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 139275) (lf 3383707) (lf 7969930269934786052116) (lf 139275)) (node (lf 58827831894059) (lf 7822284270745919422504) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1144039658134208566) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 1130491477735243802) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 105562176487478) (lf 7453232291282698944544) (lf 117110136283283)) (node (lf 132503030849705) (lf 1116987273641377836) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 8486529200181396406336) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 138002266128458) (lf 2023669) (lf 2023669))) (node (node (lf 720662262378037388) (lf 1144037459715145824) (lf 891809490222497840) (lf 720662262378037388)) (node (lf 12550824091) (lf 1144013269854765108) (lf 12550824091) (lf 12550824091)) (node (lf 696397) (lf 9371999948313946046548) (lf 696397) (lf 696397)) (node (lf 3252619) (lf 8191093033839028895752) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 7453232280287582666764) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1144000075715526684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159877) (lf 1035933474257109046) (lf 7047159877) (lf 7047159877)) (node (lf 135805726941383) (lf 1130494775062216712) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 85771235835932) (lf 8191075027137100775446) (lf 1433735)) (node (lf 26941055131685) (lf 954855486019764264) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 8633995063081749282874) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567834670) (lf 1130514567882424352) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84023517546408279781031942) (lf 131950455947318) (lf 7453250307880231714852) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 963882476483821644) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040053) (lf 7969624018563054534664) (lf 2040053) (lf 2040053))) (node (node (lf 10671579287) (lf 1144050654123114616) (lf 936856481612562500) (lf 10671579287)) (node (lf 1581121) (lf 9371810779537410097204) (lf 1581121) (lf 1581121)) (node (lf 123710025162911) (lf 9150611998930776129622) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 7674611221371986198536) (lf 3293455) (lf 3293455)))) (node (node (node (lf 756683911430455428) (lf 3457383) (lf 6272568606372032331796) (lf 756683911430455428)) (node (lf 26940786663461) (lf 7822194198753371848744) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 116554273030198) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274537) (lf 1130491476795719692) (lf 7047274537) (lf 7047274537))) (node (node (lf 5436219409) (lf 1035920280117379083) (lf 7969876227838769135638) (lf 5436219409)) (node (lf 1062946280693907620) (lf 8855446054063609479208) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085556881) (lf 9371999934020294885434) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485231) (lf 1130525563401519142) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 729109) (lf 112159514902604) (lf 7453250308979743342630) (lf 729109)) (node (lf 1098977826827436180) (lf 1116987273641672748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288981) (lf 8855464088253328293964) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 6124994647185017716744) (lf 16712130791) (lf 16712130791))) (node (node (lf 106113677893777) (lf 9150359765465805717532) (lf 8781623070961850581072) (lf 106113677893777)) (node (lf 15235375299) (lf 8855392017465150701620) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 1144039658134208602) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227943) (lf 7453376393276635529224) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 5903624713299868942348) (lf 1138821)) (node (lf 12013887651) (lf 837755298638151708) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 8634085131775761973300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442819) (lf 9150639026026098540640) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 7305703368091958116372) (lf 81000834017446539126980612)) (node (lf 97318121824421) (lf 1008898681950617640) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886871693) (lf 136347495645238) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962027) (lf 1130493676490096662) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 98965375074356) (lf 7453232287984164061210) (lf 12013723795)) (node (lf 1958063) (lf 9150395803058917769260) (lf 1958063) (lf 1958063)) (node (lf 119311307530389) (lf 1008911876090445888) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057660081) (lf 1130512371275055172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 837756402512576650) (lf 123154631229530) (lf 882798992432857130) (lf 837756402512576650)) (node (lf 991285) (lf 9372062976718496792620) (lf 991285) (lf 991285)) (node (lf 6107586635) (lf 8855446078252865290324) (lf 6107586635) (lf 6107586635)) (node (lf 210015244697710) (lf 7674566185375712411656) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 7453160222693544607756) (lf 2483101701)) (node (lf 95119098552453) (lf 954848888949997596) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973270597) (lf 9150666023434607001652) (lf 5973270597) (lf 5973270597)) (node (lf 1892455) (lf 9371999958209550696550) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 3506559) (lf 7231817313704694988822) (lf 647199)) (node (lf 90068884532267569981440010) (lf 8633941009990616088616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1144040757645852726) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 1130500273828397082) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 117656804573238) (lf 882793494874718240) (lf 117110136283269)) (node (lf 132503030833321) (lf 8486340038001930223660) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215052822) (lf 8634112159970596012096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 1130534362313244752) (lf 2007219) (lf 2007219))) (node (node (lf 87971467526284) (lf 1080989263955099748) (lf 909823888732012592) (lf 87971467526284)) (node (lf 12953542815) (lf 8855274923874838855732) (lf 12953542815) (lf 12953542815)) (node (lf 1826911) (lf 1008923970718351446) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 7231871349203642138632) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3318163) (lf 7453277316283856453644) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 9150593952646429409308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352457) (lf 1144019866924613686) (lf 5973352457) (lf 5973352457)) (node (lf 1108016365720846534) (lf 1130512367248523272) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695919) (lf 1080949681804935196) (lf 738672809240461334) (lf 1695919)) (node (lf 1351106279510458404) (lf 8855392010868080934952) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 8265096210403906191418) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 1130494776941264932) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117658348609670) (lf 139647305891894) (lf 7453277329477995986980) (lf 117658348609670)) (node (lf 12148170915) (lf 9150539918246993887276) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061571222) (lf 1035940071327088716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 5903624711100845686792) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 7527028272577902870556) (lf 7969930297422576746566) (lf 14966579351)) (node (lf 12953452704) (lf 8265060178308352278580) (lf 12953452704) (lf 12953452704)) (node (lf 140202699579551) (lf 9150666042126304673878) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277079) (lf 7305703361494888349704) (lf 3277079) (lf 3277079)))) (node (node (node (lf 92368641532038) (lf 3441003) (lf 7453160227091591118868) (lf 92368641532038)) (node (lf 3288670247) (lf 9150359772062875484200) (lf 3288670247) (lf 3288670247)) (node (lf 129206509461699) (lf 1053958868151468086) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121032805) (lf 1130512367516958732) (lf 8121032805) (lf 8121032805))) (node (node (lf 14026940557) (lf 1080956278606266408) (lf 8191246163922941165590) (lf 14026940557)) (node (lf 1433647) (lf 9150611973642008690728) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 8265060184905422045248) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8855513644349823500462) (lf 1130511270018580522) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330573015638220111880) (lf 1117004866834595916) (lf 7305793449980110340134) (lf 10330573015638220111880)) (node (lf 7986405399) (lf 8634085127377715462188) (lf 7986405399) (lf 7986405399)) (node (lf 8120967257) (lf 963886874530332756) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 7305586267904576503816) (lf 16577781975) (lf 16577781975))) (node (node (lf 864779649745649808) (lf 810733700873879580) (lf 999917871512141912) (lf 864779649745649808)) (node (lf 55531042021443) (lf 8265105214304626065460) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958062288) (lf 1144040757645852762) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195179) (lf 891787499989942280) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 6493920523659648335884) (lf 1138823)) (node (lf 55528357404707) (lf 7822284264148849655836) (lf 55528357404707) (lf 55528357404707)) (node (lf 6912925767) (lf 8486529193584326639668) (lf 6912925767) (lf 6912925767)) (node (lf 57731139018789) (lf 9372063005305799114848) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112710479093893) (lf 3449251) (lf 7453367392674450538516) (lf 112710479093893)) (node (lf 792726454291169416) (lf 1080956277062287400) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886822541) (lf 1053965465221333046) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 1130511268676403222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 98965106933812) (lf 7453367395972985421850) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 918828887084285996) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109332) (lf 1080969471202115648) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507124760752) (lf 1130517868967493702) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 15944730714125) (lf 136348502523994) (lf 936842187961401386) (lf 15944730714125)) (node (lf 991273) (lf 963869282075590708) (lf 991273) (lf 991273)) (node (lf 50033349713947) (lf 8855464092651374805076) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783983) (lf 8781370829800298774536) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 6125012663782550487052) (lf 2483200005)) (node (lf 125905424130181) (lf 8855392004271011168284) (lf 125905424130181) (lf 125905424130181)) (node (lf 7047094343) (lf 1035930175722176566) (lf 7047094343) (lf 7047094343)) (node (lf 61029808365607) (lf 9372063014101892137072) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187975) (lf 810733703893778460) (lf 693636812966674454) (lf 1187975)) (node (lf 129205167055019) (lf 918826689000734760) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449862223) (lf 1117024657037197366) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 1130514567479771162) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087049461892) (lf 123154362794038) (lf 891800694129475616) (lf 954862087049461892)) (node (lf 106114751733905) (lf 8265006130714777223212) (lf 106114751733905) (lf 106114751733905)) (node (lf 135804653084887) (lf 7896161338824648720460) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603))) (node (node (lf 6375612447) (lf 1053968765970890854) (lf 8781623053369664536624) (lf 6375612447)) (node (lf 17114292399) (lf 7896071253637961613364) (lf 17114292399) (lf 17114292399)) (node (lf 69825498701855) (lf 1080981565830021206) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178765) (lf 7969741112153366380552) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3375461) (lf 7674728317161321299980) (lf 581639)) (node (lf 127004935774371) (lf 8634112140179386712092) (lf 127004935774371) (lf 127004935774371)) (node (lf 12101532535098593296392) (lf 1008918473160097846) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1108016365720617126) (lf 1130522262853320712) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2214731789) (lf 92368036872232) (lf 7305676347593705472022) (lf 2214731789)) (node (lf 97318390292621) (lf 9150548923247225389096) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 1008908577555562554) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 1130534359360454692) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214780937) (lf 1008911878707740736) (lf 7305793448880598712356) (lf 2214780937)) (node (lf 837768498751226002) (lf 8412679162496524402732) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 1144026463994593356) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 7305577260705321746440) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214830097) (lf 8486258964412544385052) (lf 972886378143219782) (lf 2214830097)) (node (lf 13356277955) (lf 9150503893848021368884) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621381278) (lf 1053965465221333082) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3277083) (lf 792708308187611144) (lf 3277083) (lf 3277083)))) (node (node (node (lf 352267) (lf 3309935) (lf 6125012668180596998164) (lf 352267)) (node (lf 7046766631) (lf 7822230227550390878248) (lf 7046766631) (lf 7046766631)) (node (lf 1053954476615417994) (lf 117653784674358) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642281) (lf 1130534357749841932) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879587985) (lf 94567060127788) (lf 7969903249436533407766) (lf 11879587985)) (node (lf 3154468903) (lf 9150638995239772962856) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 7896161332227578953792) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1130522265135022122) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 1080980467862077524) (lf 909818391173873702) (lf 50031738724379)) (node (lf 8120623157) (lf 8634103141776224976940) (lf 8120623157) (lf 8120623157)) (node (lf 123709622509781) (lf 9150548947436481200212) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988264484952) (lf 8191029983444245594120) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1008911880453062800) (lf 9150395794262824747036) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6778560517) (lf 8855401024664405458996) (lf 6778560517) (lf 6778560517)) (node (lf 123709555343520) (lf 1117024657037197402) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375405) (lf 8191264170624869285896) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 7674512144379207122956) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 7822338307344378200092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 9371972909123995729972) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603338648727093284) (lf 9371981942711529554020) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7526974222789667537028) (lf 3187075) (lf 891794097059708948) (lf 7526974222789667537028)) (node (lf 96768366002312) (lf 837761895707918376) (lf 96768366002312) (lf 96768366002312)) (node (lf 1062962225558880396) (lf 1035953265466703926) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726117) (lf 1130517865746268182) (lf 15906726117) (lf 15906726117))) (node (node (lf 5704687637) (lf 1053941277911760948) (lf 8191327230915257237530) (lf 5704687637)) (node (lf 97318524526761) (lf 1008900880973873196) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 8634085138372831739968) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1130534361642156102) (lf 811091) (lf 811091))) (node (node (lf 88521223397525) (lf 1035951068658057312) (lf 7674728336952530599984) (lf 88521223397525)) (node (lf 172627285393434) (lf 1035926877187260468) (lf 172627285393434) (lf 172627285393434)) (node (lf 745501) (lf 8855473099850629562452) (lf 745501) (lf 745501)) (node (lf 3187075) (lf 7231862342004387381256) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3490133) (lf 7453223273088327909388) (lf 11074084997)) (node (lf 125906229436549) (lf 1035913683048022044) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047012361) (lf 963875879145439286) (lf 7047012361) (lf 7047012361)) (node (lf 108203214782563847118798886) (lf 1130485978969063432) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302667) (lf 918820095219302428) (lf 7305631311597431685142) (lf 1302667)) (node (lf 8633913991695816810634) (lf 8633995053186144632872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 8412580091001303466042) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574799) (lf 1130534358689366042) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5838659603) (lf 126452897726518) (lf 6494001601647080685604) (lf 5838659603)) (node (lf 7084346957107568115856) (lf 8633995055385167888428) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 135804250415255) (lf 8634031101774372962380) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 6493884492663606050824) (lf 1859795) (lf 1859795))) (node (node (lf 10805829787) (lf 1080992560946429959) (lf 891820485338775620) (lf 10805829787)) (node (lf 139650863153310) (lf 8486367063997741006900) (lf 139650863153310) (lf 139650863153310)) (node (lf 105784551419033653416149022) (lf 8486511197877514797142) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162383) (lf 6494019600652427411464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3506533) (lf 936825695286984716) (lf 1630343)) (node (lf 1035920284480454790) (lf 9371999917527620468764) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 58829979639883) (lf 1080976068271767606) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274597) (lf 1103463281961631756) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288473609) (lf 963862688294420520) (lf 792716004769005590) (lf 3288473609)) (node (lf 130304007577765) (lf 1080956277062582312) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 8634112156672061128762) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485287) (lf 1103492970520854566) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5972877321) (lf 1116998270033264704) (lf 8191246171619522560036) (lf 5972877321)) (node (lf 1387137825643986964) (lf 1026915279752085548) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288983) (lf 8855446073854818779212) (lf 6510288983) (lf 6510288983)) (node (lf 7986798679) (lf 8191020976244990836744) (lf 7986798679) (lf 7986798679))) (node (node (lf 87046201075363972919820304) (lf 7895981168451274506268) (lf 936859780147445834) (lf 87046201075363972919820304)) (node (lf 13624729795) (lf 8265096207105371308084) (lf 13624729795) (lf 13624729795)) (node (lf 6510338129) (lf 1035953265466703962) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 7969876220142187741192) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1400971) (lf 3441009) (lf 720657311219318804) (lf 1400971)) (node (lf 57727649128485) (lf 8486313014205142695976) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436448843) (lf 1053959967663112246) (lf 5436448843) (lf 5436448843)) (node (lf 1925227) (lf 1130496974890811412) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 94567328858156) (lf 936831192845123606) (lf 1204243)) (node (lf 11879702695) (lf 9372062974519473537064) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 8634031095177303195712) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 1130511270421233712) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590957989897410068490) (lf 1008923973335646294) (lf 1071947978162110502) (lf 85232590957989897410068490)) (node (lf 450601) (lf 8855473077860397006892) (lf 450601) (lf 450601)) (node (lf 123159866687700) (lf 1035944469373599828) (lf 123159866687700) (lf 123159866687700)) (node (lf 2089211) (lf 6493947543058389352456) (lf 2089211) (lf 2089211))) (node (node (lf 2886000675) (lf 963856087936057372) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 1026919677798596660) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 8634103170363527299168) (lf 7181492323) (lf 7181492323)) (node (lf 3178801) (lf 8191291192222633558024) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p35808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cba966c9df25971e0c964c77f0789490e0409242a5873a9402989df0f061dfc95792c300f2165475f92c7078e0f1403e8783031602ac05d80cf05de0c0478687a9256e3b3406c81a11ced4b1e3c1877f07794b163d587e8a58716cc2dc85af13be1e0c3c0877f0e761cc4794808124be15545aa858d1d7e062c0c7802708f2033c25c83c1256707ac2f949df8f021cec39880b9017e03340e881cd0392070c79a8ebf1d9a16e42d9859525663ca492f84750aaa277c5aa81ab091a17ca960c8a910db228c43652bfa5760f3a95ec7830efe4aee18083c4a5731fa405987ab0f8d2c061e48f0c84931e0c95c4173860e0afa055c7830efe06c40558173078902ae0558ebf03723a9402d81b114c61ebc58081488487090c0098248960309940dc8ea50f061cf43948011004a04141228ed706ce086c5838179160102ae95a8ecd036202ac054878300fa062c0c7819f03220684008810d1d0e39dc752803101161ee43d18801257609940a9806d1cb94aee95a8ecd036202b405487830efe05cc1e083c7079a0c5c78652b583621e0c0d981b51d7e3a9403e92b8a53307fc127417383621e0c3bf80c1019e0c2c180830725763bac7868efd1e6a07fc2eb83bd036202b405580a9078e4af418b8ebf0ffe06cc3cf8ecd0fda07ac155817902e62782531c7830efe0ef41e392a92556298c13292b50182032c06782ef06160c041838eeb1e1a3bf402a81ff00ee4a6405483170ffe1e7c3f682ab25763cd42eb92bd1d7e05e40d981731d9a07ac4f052bd8f06062c0c781eb021a3b340da8ea4a5771e0c0de81bb1d4a3afc95cc10d031d4a6613283c70efe1ea476687dd1e5e485c79a92af256e037c72e929900d14ade18b880381661ffc44f87be8fbb1e0407383170ffe1e7c3df80b3094a129c95647a98f061dfc07183170ffe200c3cf87a90f7e1f7405992af1e6a175c2ee81df03224acc0c58ebea56b4aa43c1877f0f0a1e0439c8729078a02fc06681b103a207340e481c3057e3cd47528ebf1dfa014c0818f131e5211e41ec86249e273afc76692b3255e01d43c187810b2a2d8c59582a713c205f40d581a90faa1f5c02180a10f461ea423d87c11066118405983d301ca3c4c2498f2ea56706440c981951d0e39dc958c04301394abe3c084b3095e4ab678f925f1e514aae3c1877f018a031c1e24a63a53e4aac18583011dd63c341378a62a5574aa43c1877f078a07340e18ea51d9a4aac0ab8e5ca5574a6403552a98f061dfc953c0b914df02ec1e24a6394de0e0c53152a580ba4a8e18592a18402096a27ac4f50f1d01b602c806ca53f1cc4394877891030174185820104b91ec63d88880a53b02ec079929b879e0f0294cc7850e721ca401f80410c554a5e0748068a5271d443c791ff0eed2dee00a802904812dde020921896eb03a40354b6b846a49725abc783169301f40c74b2d898e17ba3d7cb6b0efe2dec590875d25262de459688890f5e22a43c74b2d8f061dfc1de8b5f16f62cb41e281d103ca3cd42f885b90af62d5a596c7830efe2cb4590834b16f61d745af878116ee1cc4394830b077e2dd42ff872509f62d242be877a877f1ce43988650877b0efc06583bca52b1d2c2bc877a841b082c1068744a5270e0c59052918e961e22947c09309414a363a986650eed4a2e3a88790900f228c40352898ebe105c2945287a49200aa941c74709fe15e494152858eba1e42941c12d0a2d2ce61be8b38a3a71af420b91d296d72dac2cc8b5ea5031d1c3bd488b91161c923e8c4e90e291ece3d987d0a4ff1d1c3b38778a4fb07ac2fb527b912e222a420c8a71081202644b8808a4f30cf419480d08c2700940138612a4ef079c04981aaa4eb051429552738e721cac3c45271860e0aea937c305057949b63558401093149ae3c684f58e022294453887a89db13b405e84f4a4d31d2428a52678022009c2054205840a080c1d552658756498e03f8203060e0af2930c5470a82045a2a9c3df0aa5497e04084c107be11e292ec74d06c5496e92d8ffd086e3faa92dd24f200210ec7f452598636495e3f19255913e1ffa1d5c7830755494e3bf8788a4a302f406681f0a49f113421a8fee9047017c212876f08451f3e41188750f9d49361a68362a497030c064802aa49308141038744a48f017c2608422a48b02043c08e592487130c23c52418eca1da42e8523f80b203e4034523d8e221c64181923b8996034291cc10b0a1148de0e285d2a46b03c40e081f0a46703c4918c05900d148be3bf9217244107de082813283e707dc05c81f28efb1d1c3be522d8e8e1d943bd45eb8bd648ae25e84f2a4531dfc3c0878319cd489e02c80f3052a01aa912c3030de5154e04084c108e115362a987350a99488e25e84f30172175a910ce530b2a396290fc74d046a18b290ec54f0a9a1dbc2ea521381020f6490945d58976017c1eb84248ba3175406685d0a43712ec279521980b203d40355217838a17ac25e85d6a42b016407a8068a427122425c8470a42312ec211520f8a0a141c3a1872d06c6483611f822b0055482e18482bea413082415d5207912621664518858a40b1cec39692038d5e1e22900c5fd0e4947fe44891fd914e229208ac115031147ee39f87350caa193c186825aa3f31404281802aa3ef0d2c1ce51f584120c1413151f38aba134c22ac41708a9) (ReplayFast.packedGroup 6 0x6ec31d8f0904a2485c5bf8f04849306cc0da8eaf04923a52978c77f170a3abc0dd8f0925df151c2ed52ed83fe0bec02a82650f861e9c3f382510c663c2a59fd201259e3bb473689091db602ac06b80db01aa3b147828e4b077e2cfc01f923e967f39b439e872906c63b441658b3f1e0218ec591837516152cfe73687850f02497c2ea8f031dfe127c3408483167d4bae0208068a5d301cc0d881c30166035c76252e78f0212c425a92e59e06497c7804b8d896e12e425d8f031e021a041ea859508cd2e1603e824896ff015403984ab05f61f9c3d387c301b602cc0d887e50f4620bc48584c3098e3c0c780868109020f54231490b8efe175c2ed85e90a8e3c1c21a8f0092071e043bf8b7f171a2e12480c7810efe242c48186c112012e363608b8ca5c700f4919400380ee0b2406c8002a5c33acc92f8eb6a5b71e0c3bf92daa5bf022c18b87b925bb228440052db83860f12033c03d00cd01c601e80f100e1201604084b901a11f363e6888f0f851eae3d58804a56f4adc75d81bd1d114ade0dc81bb1d41000e17a8781062e4adc3ff800300a6015c3cf8e931d321fb492f82ad0d023a7296cc07500ee3ab296bceaf03723a5296acead03723a4a958c07b034a4ac295ac82f08c54a6e0e18eeb8f061dfc1e783bc9daf21d43eb4b018f061dfc05c80eb253529c63c1877f054a2a943608aa094db1e043bf8a6d14e21b045354909861623f63c1877f077a1f4e1e281c3079d02ae3c287830f0202ac3e9807b16023a9418588fd05ce082416148fd9d4a0c2c02e8b010fa601ec05587830f021dfc39e87310e520d8c47e83bd078a0cac06681d10392096c79a8ebf005211e47948595151a29e41bb877915c123f65808ea500ba3b5c3e9890904ca0a0447e8e5c9d4b2c0476b8eeb04d22c0405587850f061dfc75281b1256a3b344ef82e7258f0c1c1e25257a4ae0c5a752ceeb0f061dfc9638f0d06024b541e280ab0fa60b5c77e82f700ee01540e881cd1e6a3a9495780b30f861e9c3f3836d25314b5605587d3258e3c344ef8ecd12121e0c3bf80dd1cba016401d83bd065601aa963cb011dd61f4c03d80ab058a1e143c1878106220b9c18382c3002600942c98ebf00ea4b1c74380e301ce037c7668f2f247e3972966c54b02954b1e3c183070f021f4c03d82c30036242425192af01a2074479a4e8785e601543c1877f25852c063e980ab058a1e0c3bf82d905ba3bf4786807705e23a1c0d881d1039a070c79a8ea51d9a4abc02980e316023bac13792c3a56e4afe1e383bc96033a1c0d887d301560b6477e807705ba3c3417881d11e6a4abc0e68ea500a6070c76680e301661efc3cf87ff01960314162820116020c5c132825a96033a1c0e18ecd0fa602ac16e8b00a53b0c2c1e2527b834223ea743c7d301560b74786927b1cba037c02882d91dfa0bc416287830efe0ef495583c5078e0c2c775828703fe0c5c3ff879f0fc6093c1b68ea5029204140b28e86a4f71f4c0228059121201a273bc05900cd1f4e05587850fa601fc73b47d381561e143e98e7785d602ac90089df1d9a058c0b48e871cba012491349c991421f523e9ce77015648044ef8ecd01ae4ad41808073058a1e0c3c0877f05aa0b0c76b8013004a00a410480331dd6164c75f819501161edc3cf87d313920f0406681d1039a11e479a8ea51e52040c2ca817c9393164c76b80ab2402277c39e872906560d8c1348e771d9a3afc0d5819513920d740988e86a4031e143c1878105d20bb403f83071661242605587850f061e043bf80b5017202ec1e0833112120ba4789c2ed1663080c161490981561e0c05c877f01760f0419880eb079d02ae9678efd015624244ef8f0d059239dc07592cf1dfa24244ef8f0d01560b2473b807b058e3b5c02292ab013a0694743804502ca01a472e4b2b81661f54531c8a10f81277e0e187830efe0c041e683c092133b343d481cd02b23a9247fc7830efe4a7247ec03b00d523ee3c187dd80fa062a3d4c7830efe4afc1de459383922d5a1b7c105029102ae05587830efe164c1e240ab8156277c1b745938b260c2c1808eeb04de3c322c9c7830efe164c05587a9077902ae47f88fb01564b3c77e87810e761cc405c81d1039a07240e18f351d4a3afc0818f131e52497c48447a9878e4b3c77e87830b262cac3c08b63054e23f447f88fb015601dc3bf92cb0176033c1808f0d0fba1ea47978ecd242e3cd495792d5256d242678f85550a4e2d4a2c9c0ab259e3bf403b87830f021dfc961890912162cc45c482a706de4b1c1e385930176033c18583011dd63c3459487dd0f523cbc76692171e6a4b341b68ea48f5f229c4434593a59e3bf43c1877f25860f141b7ca630f5e1dfc3c08b890bfa1e0c59892cf1dfa07440e681c91e6a3a9475f8b290b2a164c1cd836f0d06480493d886ea59f1e0c3c0817380fe05ca961d2c7078e277c055877f00ee4b0c79a92cb0176030406782ef06160c047758f0d00aa4b3a961c077258e0f1c96189df01561e0c3bf92cd07894b5606c80df1cee3974969c03b00d14b3695787810182033c177830b060209247758f0d1d7e015495b85950fba03649668f28a5a3123423a52cd88ea3cbc2468e76a5874b1c9618f351d4a014c4ef80ab0efe0f1c96680bb0182033c1778301060e3c3477e8077259f1ea43ee8ecd242e)) (q (ReplayFast.packedGroup 6 0x1f0c43980b30d9606ec2db81b70b763aa475c8dd71d4e345402280ef03d60272485c0771cea3b547738f2b00f6011402a80ef0142092423d84930fca3c443d183d32569175635f8b8505ea09942ea84b10d021b2443987a70fce242c77389bf80aa0922485c2650f0a1c4c3c089bf1be20924480c5951d55175616482c7058a01dc35f878124be2e1417a8e711d6e3b847698f2500aa092402284b703761f943f387a30f4e1f543e1887301661b2407382a50baa3c8235fc4c71215175603d878124be2e1475b82f501de12ec04e890b03223c9425b81bb016605ec07181011d8e4ac474241d5839a2e1405580a712121e1439c87310cb23bbc0ea89010baa1c4c4f145d5858e0b1403b85d505ea09943c0877f0dfa338c1898315054a34bc7178de914b21afc07792d1165e02cc0bc85bb1d762cfe90b83ce965f01ec03b85d50f821f0c3d187a7105e1f9c1248edd1dc23b3c1ea8463008a4bda52cc0770baa3b8c78b8eb9049212d497c87e693c71e0c3c092ef1c5524060ea8eef00ee24242ea87310e7219640e68b850156029c17a82650f0a240475581ff04921f8c3f2879f0f461ffc3f782ad0d023adc96887151d72039c37e8b3e92031e14777890103aa242439887390cb202ac0538265165e1c544f18b5914b21bf437d8f2c94b301ec3c08a59013611d40678b8c96b301dc3c18f211e2a3b8407386fd1d0e37ac0bc8ce0965f3bbc0ea89090baa1cc439c8659039a2e1405580a705ea099407792d1165e278c5ac8a5925f6240a5acc6fb1e4d278e3c089e2965f1e1438949e38d0216446f449039dc2394c12480df24b124060ea8eef00ee242439887390cb207345c280a704ca02ac3c287830f021dfc5b08b2f16fa2e0c48186810d8a1c5407792d11dc23adc0bc81771d0e278c07180df25f648bc76341d59dde01dc48485d50e621ce432c81cd170a02ac05382f504ca1e143c1920116b206ac5c08f31059203645b08b2f171a240c4f180cf0e2a05dc4808eab1d4e2db40ea8e869e6301dc7348e651cce092407181b3257124063c1878112022d845978b7d1206278c34084e502ee11d475b4b818f021dfc25184ab096e12d478a8e6f1e2e3c6c04084750592175c272890296b3073405380ab0efe2e045ac84ab096e12d478b92171e352e065c2805b0efe1cec39880d301ce037c06c8e731c72485c97d8069246a00442f692cc96b32d6405d8b8c96b3480477789090e621ce432c81cd170a029c13280ab0f0a2d6438a8903059239bc7328e730dfa10e452c92fb1c71240e3c0877f16fa2e0c35b890296b317540e68b8505ea1dfc39d87310e52485c97582c916c22e0c981877b0a962e045ac85b90ac23cc2975c0771cd2399473a92f504913bbe48485d50e621ce432c81cd170a02ac05382f525d63c1c7788e49096a037c97e8e6b005a10e421e84331dea3bdc77792131de64c0407c9302a60339ac75692d90f0206ac76181952602295c22e8a3ea60707345c2805b0bda07c41b781aca60306cc0ca80b3011a1efc44f87b6a5fb4bf497589091e0e3924778807b087210cc77a8eef01de124c02380a0a5fb4bac4848f071c923bc40e68b850f0a4804173823100f6011421c843d08663bd477b8eef01de124c5c68413013e033c28984ef0bda06a2783c7830f0201fc18382bf1e0e4802975c05b0f061e04975807f060e0afc161920100264a5a975c9090e621ce432c81cd170a02ac05387851d5a4bac07a92fb25fa1c4c52c52ff80f600ec04e52fd8df63bea671c7830f021dfc67186b719bd29663c18deb19c205dc52c52fb80b601a401d803d03594bae778805b1dea2e3421680bb25d63bba968c4b925a13c5625884b51e294be63d3817925951eb605987ad0f914bd63f381bb0f4e4b2e3e180b29e0f01ec3c18781060e0afc16c82969dff223c4104b8d839a4b2a3f4c7e9109e209259fc7830f0238ac67082a50635175602a80571db909260ff8250814f24240558b3f0492034c97a805b25a63b6c0e692fb1dda07fc5c28eaf00b6034c05382fb00aa09943c1877f1c9603740708ec51e0a485c14b8f09008a2e343d187e504a218bc31d83c51e02033c2ea84291dfe14f42248f06971b01ec97387ef105e2e349688f030d0216541568465058a4bde23d80a0a5a301ec3c092d0a5eb3a5497a815d1c954bd659f824901a64bc602c92d2a5df0a9467052e987aa149c20c4249967e01ec05592e712123b6c17d805504ca09240d881cd03923a54757807525e9092659f807b12123b6c05592f925f63bb496580c7019e092497492f6849307fc97382fb00aa09943c08b851d5e0924128862f0c763c0492f92f11e0602cc34087c10f4620bc4858f090b2a119c1e8842492171dfc9774249970a3abc97382fb00aa1dfc3f387a70f8602cc12481bb1d8a3c2490b890b1e094bee03d87830f020c1c15f82d90586004c00d8b0100d20a5a97cc7830f0201d403b8eaf1dda2d5c183802505854bde74a92e705f6015413292f581661f0c3d387e706da01543c18781049e4a640fc8eed25db0c1c16152e980f6092496b8b7fa4f63b1259fc0ab25ce242476d82fb00aa09943c1877f240239b496780731dda0ef459f92ed25d202cc1e280c1019e09247628b7f1d2a4b5c0de88fb1e124bce0f585d696ff07fc17d80550efe2e149788eaf1e02) (q (ReplayFast.packedGroup 6 0xf3a13dc3110fc6278c055890904f60c525c1cead0d023ada13dc31112121f8c13d48ff80d602e407888fe84f709bc13d82871d9e391c5c0c03f00d92df61378eaa96db48847204b5984de3b9a597c77f061e29b63c183c493c71e0c187877f078a0c4494d48fd897e03423f1c31100060c3c47e47cd807a01b23d3c0e925fd1e8e08385928f3f1e7c3d18e61032639923d1c19b032a39ea3cfce7d1d4e065c73341b59d8e06d474e463983623b0c0d981b51d5a2e1474945bb913e1fb2246c7811de6497c778424980aa0bd405987c30f4e1f9c3df879f0ffe1e0c3c0877f04923a1c3178a71077a2be41e386bd06390e6e03f83070f061e0415f82c51d0d0c6644787e6862b1ce4398865114d906de3c08e5324be393a053c781096212d4770925f1db901a602980b30f9a051a001c9090156099405381b7073601a4770878124be3b7425a8e9100a6278c17a87830efe3bac1de81c325b60f1c06783070c723b6400180771cd202cc96887bf1dc61e7c37e87ff063901a62dd81b70156029c48487830f021dfc39c873125563bac1de92a925b603040678307062a497c23c8659002a0f6418c8e991d2e10cc0348e3e86330f1c132836d063205740348e488633015417a87830efe4a643f1879f0ffe2cbc07380d9091a18ec6578c370d6e0a9418c4315836e1e0c3bf83bd078e4aa495580550b760e6c05580a705ea099474e87a306da07fc12787e30f3e1ffc18a8b2f85ea1e0c3bf8317063a0a9435b8c38901b229c40648fb81f217b40fa45d587b212822ddc1b70b7623ec2ea8e9291f716ec1cd81b7121202ac3c087390e621e8c92f865911f6175476c4991819a0f1247dc78124be264418388fb1de126463c0925f01021e0c3bf873b0e620f1406681d108f2155401482c31de23be431d87e58a4e372a3d1c5d51de516ee1cd81b70156029c17a8265121201dc77592a90b763a74770805303fe0db494c87e50f461fbc15682c5059239c495881551d0916ee48481b70e620e6c05580a70f021ce492f86590b7523ee31d836d195116ee3c2871314b223ec1b685ba891b1e04040925f08ea39bc2468f1691f71e047708ee924be1bec76e86311c550c6e3f792dd063516ee3c287810e721cc438986511d461bec3198e2a8737264405584b1036e029c13287830f021dfc77583bd2552070c96d83c70182033c1838b2f1d261a042dd80031cc649ec744839b058a0b1c7478045013a07ac2eb8ea10b2a23ec645439b8d0201e417a82650736242a47dc7810e7a1ca40d28365114b0dd460145bb815606dc77592db060e2cbc7498681019e070c3c1877f077a029c3c088a511f649ec0f592011cc6175c1648ea1171216ec5b148a5815202ac0db8eeb25b60c1c5978e930d0226442588079014e0bd413287850efe3a2495b92170e2a3a7c37e88a4965f242477592db060e264405580a706da1e1439c87310e26194452c86811df61bec3198caa94b31e043bf8cb519621af46544991815612c40db80a704ca24243c287830f021dfc74885d51db21a0477583bd03864b6c1e380cf0c72000c734927b0e263ba475586fb0b2237c231cc77f037206f47558ee725e623ea2eac30711f906de48487830f0217540db89090c72264452c8ee08f7322843dc480390060c6a52cc90901561e0492f8edd0c623ba24f1c0e701b23b8c9688e68932302ac0db86390f0218cc4c8925f1e4d2646055863b0c663c72452c1ff00aa1e0c3c0877f1be222943cf87ff257e0c72480c7811d563adc31d925f1d6518e60e68b85036e242405586391d5618cc75e46398156240434081b70b2218e2452c7bf0fda02cc0bc82ae8f6b215c3da88a50f2118e63c287810efe264231bd1fd10ad165e78b86bf1e550e6e31986370c7207fc34082f504ca1e143c187810efe0ab43f6879f0ffe0ef41e383190d7a2e246fa922905ce08c42cb839b042a389430d87af8e4a1ebc42b49919bea1af43898df0920307345c292d9036e02ac05382f504ca24243c187810efe3b6475680550c763bc492f86bf13223bcc77c84b10376165405987bf0f3e1ffc1de83c7063a1af435a8df483ab011404e41b7839a2e1405580a705ea0994484878103aa497c35f81b712023b6477c8ead1de612dc3eac079132201540e686bf1df21e0c3bf81bb0faa4b0a4c8c05b01a6037c06c8e4925a639aa3eac1cd0d7e3be42ca81bb00f201545c282c5000e02cc06980df01b2392473592fb25fd001e162807900aa1e0c3bf87c10f861e8c3d387d5105e1f9c128800700124aa41e2817d08c203040c8847b0112028c73549018f061e042eac07f060e0afc783920100b600ec94b41b7839a075435f8b850156029c17a8265121206dc2ea868112163aac4808ee6921701dc02a81ff04920ab43f288a10fdd2406055890904ca029c0ea81cd036e175434087810e721cc42ca86511bd121ce1bb8c8a8bab01dc0e686bf0f02497c5c2805b1d6e3b8479281bb096e3a1c069831581be036472992d31ce106de03b86bf0f02497c5c282f504ca0b1416382c90baa1bdc37e8313062a06dc75b8ee11e4a06ec02a8249096e4ae20dbc2650f0212c4340890b036e01544808990836f09942588681121601dc3c092eb00f606dc3d387e704923b8c7558ecf01de12ec2ca804509e6345404e85b783d60f3a0dbc07b0f02) (ReplayFast.packedGroup 6 0x11d640f8335914220ba124c07f05fa03420bcc08108e905d619a80d080d33a345ac806901a6037406f80d501c23b14733830113be01ec76484bd19cd01a60348909142201a6034817516b21dfc2d781791e22092490b8eea84931acc00180751d1a1e047718f051e2e165c138925f03723c84258824907363bd20bccb2f0155057e055877f061e3a343c18b3f078101a603489090efe3a34034878305fe0f12034c4cf02ea2d643bf8e8d198e175c2ed851f0f0a1e0c59780ab09564af438a8ccb0006208435f85350bee4b6c18380690dfa057c0dc81791d2209c4551415f895601d40af844f04e2092477b406980ea05c476d92d71d2a040c1b680689043133c3c287150e721cc43bf87811dba3c0432c82710dfa2bd20bac175121210e40ba8415198e2d6403a80510e721cc43bf878319be02ac32c84b519c6332c410888f0f8602cc0d981791d8a000c67092171d8218ec1388aa099c31cc420a87390cb21e1477187150c76338266fc4150efe331c39c87310f020c3c765417582ea284617f8a6c82eb10546638b5900ea3a340288ee5015612d421c8ea119c6208444787c3016606cc0ba89df1d8e20761808efc82eb10546638ee5015612d403a8e8d08723a840288b5919c6208444787c3016605d40bc81b3103a227c3db81710efe1e043c1845b19be3c6c041802d011a117478a8a11242e06aa671c77f1d1a175c67183d107aa3ba478ec7811d9b020423c4ea185de0be417d8ed91dc601fc07d8ce7a5560342671c4b50efe3a342ed851f0bae014420c843d0c763a8257ec6f70efe1e043c18ce70d7a338257acaf115ea1b0457e4ce18f06338c6704ccb85ea0bec76d4cc7819e29b2662c77f0f021e0c6638ccb0d823312739c05d05fe0342733c77f1ce6485c7334cdf882a1ce4398877f0f021e0c77286591e3a485c7638ecd1d821a0466f4f1d9e423cbc3408f149d8b1dfc76292171e093c6e3bf8f1b242e3b0c16b8e669e3739cc16b8ef49dcb1ce4398877f0f023b9278ac4150e721cc43c087831e2a3b8a74fc30d0e321bc22cbc5971d3d3ba621e84391e46179c7904ee586063b2e32a86f482bf3a343bf8edd0d7e131c74885db0a6a057c7724ea19dca179c7714b598e721cc43c08783165e163479a8ee924be3c6c78f8ea11e3a06cc0bc8ecb13be3c24484800316b23b9c32c863b15413c7679a8e8d0efe1e0c78e929d1dcd3c7617c84b500ea01440ff8f110c763c747474ea181aa03847504f1f8b1a3c1c77c4f1d84e23c2278ac65919bf18ec66f42d785fa0b5a788ce8d25793c1e746877f0f064b1a77ecefd13be3b2277ec0810f0212e407d8ed19da211e2778c7810d6e1af4671817714ad023e016808e9da7037406f8ed31d8d3bbe13882489dd316342c88f249cdb037c06a8e6c9da7277c7814ecf8f021e0c03f82c300361e143c0878300fe0afc16180d104063b3a768c01d01a129b63bf8e8d14d92cbe7468b2e9d9f03bc1764ea19cea4b4479547c98f9202ca74ecea10b2a3a7275fc48d09623bf2754c78125592e0e0c58b831d7d3a360b481c3039a05747464ea39e2a3c7c2568f288f7f1efc0594e99a5b23ab40ff8e8e9d2f1e0425784b325c13a3e95c82509113228c44487249d0f4b6c7654e85896e4aba740c77f0f06298e1808dca8f43002c0598a630f4139f642787f496631e043c18ed11dda01fc5984e7b86061bd2734c2031cd139e602d81cf0a72052a16bc07b0f021e0c16b82be85b3011416c8203048139be18187109cd31e043c1807f05aa0b02712c7390e621dfc3c08e2486c701741b142ab80ee0aaa5becb57020e06ba5bac0250b252be617e82c2901f228c40747f390ea1fca54ac7f5109e1ef20eac07b01da0b740ea483793be3aba3d6c7ad106d1ca6394873d06c923ae17f825a80cf02e406280668ef71c34378436385fe4a820c5c7810ef6250c0c582650e521cf44758ba106c60d9402487a325462df47558eaf04ea489c72048eb8716062a3bdc37f03150c562cc8c0e83171ca439e87810f060c544768b7503162abc3bd81bf031e041c54a837106ca2a020c5c18b0ef71dec3c0831511d605740aa8e6e83172dd43c0831515ba23b43c181bf031607ac2cc8ae4912b225c44a477b8f020c543bd8a810e7a1ca41b2811916ea23ac0e1836f1cd11f1e3e380b28ef72dd43c08783062a23b43bd8e89037e063c008810715f12e264ef920095f339e40b292331c7d1dee5c28781062a2b743948731071e2bdc3bd8af90b362b3257cc781062a2b743bf8af90afa15e457285d117112dd63c08783062a23b473d8ea7170a1e8c0e4859303163a3473e8011035e1e044758b7502a6391273dc1590f020c54475816302d239a45c28e6f9cf6390401e88fe9cd33a243d18e789cc7211c42a88ae9077228c41d47ed8fda495418b4e2f98de168464b4e258ca2195426486f0862b0c547124e2b8eb616d43c84e25971a1dfc3c18e25039a0f12712cb8d0efe1e0c1e28e89038605647534dcb83920f12697c7e3079d30de01d80e924612e262d98eba970b071c5c24315971a1dfc3c1807d03921e8c5c2818b17120f0418a8083035e277c74081551d292e36187830100050c560e4877f0f060c5419283c4862b072418a8e6c971307243bf87830622000c4f1c30f07890e7e1a5839e8fc703ac9584315a4f6)))) (q (q (ReplayFast.packedGroup 6 0x18c0c583010efe1e0c1e281d1077a277c3c081ab00d601440598067148102ce3bf8783078a07440e687811d3a16547738aa50c7101ae0038b6d14b1018e180877f0f060f140e881cd0362033405f83bd25564aa44ef878101661e7c01d825500c62e0c378833900d50956180877f0f060f1406683bd0e721cc43c089d313be0c043bf8783078a02fc0d881cd01661e7c053c03b255623fa031c2550362033403c877f0f02117c2ca8e871dce3be43e282f703fe018c37a8f2b1e6618bc053479f86021dfc3c183c5039a09540e881b1019a277c3c0879f1d563a9c75d8ead1706399417b8e971d7a1bd406b8277105d1e7e4ef81ab06021dfc3c183c5019a0ef439c87310f022a843cf89d386721bc4536479f93be06ac55083010efe1e0c1e280bf0362073405980cd077a1e044e986811d4a1bc41998067141e0a944f0406780ce1e7a4e9c9d31d852a9674381951ce92a8e2da8b5295430c043bf8783078a07440e6878508ba3a742ca8e871dce1f1473a836d00c6065424e89fa8167001c71f8e4706da02ca538c59508ba3b9c76a8269139d057e3bf87811542057c3bf878102ee297c7788a5a82bf1e043c1815e80a30c0439c87310efe1e041328339052a014432880ab14e21654550cdf515ea2a7e35e8de894e33b9c77c8e751daa3ccc17b82cb0c66242a41ac813106929b632880ab103b2bd435b881c93a73b64735819513a609dc77d4a59800e39140c58781035638e40ca8a408167001c7238e4905ee1a040598e5c93c74a64152925692131e1490c849c8f8b1f1477c4903804e004420747e78f021e0c57c40518efe1e0402847c3807e489a12ac05300aa3a42059c07900aa001c3c087830606018c72a8069094a02cc3e1888f0fce240c12a81f903fe0b0c72449038606001c3bf87810c5e1bd42648e5b0c6a393a480c1c101a1239e1008244906f01fc905482f8c5e3a62410c0412429207635a8dee8fab3224646865b190d1f163408f348ef701fc3c287810f063c4c15f46c58cc649aa361c03f24291ae63e280b28c730db450344798efe11e452c86c10d6a32e2246c0fb0976034223cc781191232a422e8c5a873703ec0dac4bd01a1063e2938d4682bf2bf46724153807648ca053c27701ca3a3a034c0071c8a039472a40519c4a1bb2003c77f0f063a3494e8e8d0efe1e043c180510102001c0c78027166211e2003c0071d1a1dfc3c18069258e3ab2034cf11000e3abc75582710f02014492f8eb308b6062c39c8731165e02ac0018659120229c4535920125a210e475c40519d1a1e043c1806900fa063c01292ed00d23a345c28f11000e062c59780ab0faa014493d920104f6054c34082c91ce101460288007031618e434081b480d33a343bf8783258e3a343bf878300d10146053815f00a23a343bf87832539057e74680dd01c2057c40e877a80a3029c0408e8d0f021e0c028818f004e331c23c4051814e3c443c0925f000e014439c87311d563acc757827105e6208405580030cb212d431d8e9911ce0e6a053ce8d0efe1e0c94e80a702be3a043bd415f81be037400388371d4d029e746877f0f06029c17783c4814f3a343c0878302be01f40c7802525da20bc788800703160144030877f0f062cbc05580030faa12d425880a70d861ae4362848d04e22a941528902905f29b4183882f00ee01e4779482f800e062c788815f14da0c1c18787d501562e340a986811dde3b820afcf11000e3abc75b8eab105e12bc25884a51d76057c75c482f84e2001c75b80791d1a1dfc3c1839b00d3278c03448218f02497c0038e8d098a3c7401383d916ae3ac42198eb28fab3c0c77686811e191f062f485508ef73a3406e80df16fe39b20a9c78300fa3a340c78107170a39fc0a98e9280d3001c5c14063897e1dea003ce8d0f0201a400380d301be03847888e6d1e0a01ec9688ed30b2e02ac00188211e0212ec4178eed0d02018c56e4597861e12fc673400780d23a347888007094602c459780ab1212000c3e08597096a029c4178ebf04e21f5235fc19103dd165e0038e850d7e1e047978f2b096a12c42cb925f1e411f069738f0c800f3c4403487c1165e02ac48480031542001c14387d580a2018439c87310efe1e043c18a9f15c62b7436082a50d021adc56d890324be1962003cf11165e2424550800301561f0435f806900ea05c474680510e721cc43bf87811546331c4178ed904e22b8c56e86c10d6e2b6c32c8415091a1f5496a80b3000e200a598c0cf07892a8e7838ef48f831afc78880691d1a1e047828b2f1e1a24240018edb10423c043e084bb105e3bb4340827515b920be1838ece9043242476d80031e1a1ce439887850f021e0c20a863b0cb237a466c8adb04d620841518681054a3c0c5b092d105d12086776830716611afe35f84a7095612945978ea88f831e0497246bf899e3c440348785165e1c544848ea500062a8c21c8f11165e2424752800310422a8426787850e2a01d40b88e8d00a21f0405981bb25ae1afc78447c19d1a1dfc3c187c1114220bc5ac92c71dd92d663c0925f1e0601a403a868108ca13546f84b3f8efe1e143c08e9e95eb1dfc3c08df91be21b046f54aa38dfa0a1c56f4aa199963a92508c2f725311dee3bf878106061dea2cbc4a30efe3a342eb8ea31e2e484c2f38f0f08923c62124c0fb0491) (ReplayFast.packedGroup 6 0x93e0e6814882f71e6c2ed406b82f601ac157406180e2037c00081ff00ee070c075888702ca03ac0e180df000e3a0c0b6888d02ba428c842906f00c207d42f690a10f122c04222909680c3070c02280df00c207fc03b83c70f8a0b140a48025021e0d9414f824080e300040ff82f100ee01c412a903d05920364127425584aa034c06c8f43111e40fc45092e3203909560ff82f100ee09543108f4284ab03c44478254952b07fc178807720b61886164824e84ab07fc1788a9504aa1882038c071186e3e32446c1ff05e20b1c4858621855a0dec0a9c88d0fe101c6075807101ce054c52c8e511fe610ac7ac88a11f46011466f878888bf0c3c3ce407181d600040a98a591ca210ac7ac88a11f46011467082c5014205540b38f711fea117c7288a59038601c229fc1bb1fed01c60a4814f0222043c038853f0d561d14310849899c307fc1788077049f0ab43e287f106320dec1274cdf85c6336624a80a099971db43ce4cc781a648c2662d0c1170707341b74b7f861e13240684a9580ee242c3e282c9207d221e3f181a5058a1f141e381ee86370bc418d82ac8e4b1e6c18783c280e300940878365048d00060388000832b211c3924071851245da000c071224e00040b48fb2800301c489380e3186e411c0ca83c905920bc403b888700021f12019c03303fa022c54a82ac921701dc16381fd0f8901c6178890b208e0b2406c8b8316fe09940788071210e065c018808b0f6e16ec15681fd22862e1601f8e769707411c5c19143170a421c0d881651f652e169718fb302ba1afc8694b8381b20b241788077006607f415687c50fe21f841c3821e96ff0a1c7d943db87ba0f6c3a24b01808a0b8c24b80a0921730dc7d98ee11dbe059448549e385c61e22485c42b210d229e1dd83bd061e228e3b685c50f39228617882c7006e227e0fe835d055a087c3f087f0912f03e4277488f807e48c2446c319142110ae021842a911701544f147c585e21f12443c07325bd220e02a8e8e90f300f491845978386165a43bc4af25d1123602f848c811f01cc047487585ee242a438c0bb16012196227924e82f701d40bd424f80aa093a156c077055905f603a817c82ff01d40bf408b80e6022a231c07908c5106602b841884a30154128425380aa094a0a3c053028d118603c846088cb01e4232408d80e60232157c077055d119e03c846690b7225c4454855912e2192421c8971085209e44b8826905b225c42d47f991461fe2005c88f00151f8644787e08f97223c3e547bf913e1efa40dc89f1059206640d88188ffb206c3fe485390aa214a423c855108d20fe42a883e90572154415486b910621c2433c88310cd20a6441882890bb220c42e47a5914e1e92434c8a710d5218e45388629027204c43c4851902621a2427c81310a121364278876909321d442647df91421f7a392c88d0e491e9644387248b5b21242d6400b8f4a002a5b6c3070d9e0ec41614a1180aa28425b0c0e9007639da475c05d11d52d663b4929496af01fc9374b3180fe49c2597c05f24212bf607a921a8bd703e42f54471810211c2052c07b0149028603d80a08c4f1d2431343678e9a0d9a12dc05d04b511ce040847288ef020423b46958f021a52131c05d04c5097e02e825e84bb017412e426180ba0982161c07f05850aee03f82ba857b01fc15e42bf80fe0afa57cc07f24110b0603f82c08f3b1dfc3ce45178e96145a34cc7810d31109602f84248293016c0a4414f80b6053a037c05900dd027e03d809e813b01ec04e40a380f6028a0a6c05b0299052e02d814a8c4b1d24312462d8e9218b2314c7490c5118ae3a4862a8a3b1d2c28e45198e96146228ac74b0a29146e3a5851a8d2f1e0434b469b8f021a6a349c7810d250d963a6836486d31d341b447798e8e1de208ac07d0229062603e8188830f01f40c3418d80fa0632213c05f084d10a602f84288847017c211405188b601420dbc007036d2bd63b3928095c71d349264adb87be491a552c04124652a8602e91f4953f001c72c4a71800e395a536c0071ca929660038e52941f001c72749d3800e3932484c0071c9523fe0038e48905f001c723481d800e39123fac0071c7d1fce0038e3a8fdf001c71c47ed800e39023f3c0071cb510ae0d2842a8faf0c3c47e47c58fda0ab23cfc6ab0f111afe0e0836f80b60dba31cc60f005511e6350878888bf12543c4442b81d601ec04f920301390efe02d81c10291064e1df8195032640721dfd03d032e41f216bc2ad0fde1fd4450884f10021ef418b808b078e1afa12ac2c9058e40fa0d8c03f2465057e00c8027084902ce0e285e903e102ae02f842a814f07142ed406b8fe61f5a033c0f909e1018e13782751fa1014674089df06021dfc3c08783078a0ef4066805105ae4b3c0d583330de202ac1df806302be062a031c3010efe1e0c1e280cd0f020ef402892cf06661bc41df80ab103a0c043bf8783078a03343c083bd00a24b3c19986f1015602fc3f380130656277c16b81ab1cd207440e6800716da117448483bf198a11e40318eab06da3a22031c17714e10146180877f0f060f1406683bd0e721cc43c0806300a2019c6fa806b06721bc46f88651153e02aa035c3010efe1e0c1e281cd0f02322c05380071c7e0db4723406780c6062c180877f0f060f140e681d11d3a16540ac8e8680a3)) (q (ReplayFast.packedGroup 6 0x1c9c3c440a9800e416c7448e5080d701ac0198e8d000202a40c986211f19064e663803281530bdc0c987c301a601bc9188265007639f429f80d71cfd01ae035803301a600041e681c303ea02a497185ed1fea058474240a98066034c000806b03860f340f781a525c63d0c06d8ff280d700cc0698e8d05ee00040358f8320f21f0c886803706ba09a4552889f19ca445c162903b00760da491f8e95014101ae01980d3000201ac05483bf055d02a62f683cd038607d2035c001077e00cc03580e502b243d2035c03301a61b1c03588791f1901ae36380330152034c74682f703fe000418083cd038607bc0c881a500d618e2363c6c72182055483e46c7806602a40698e8d05ee07fc0008e9101b60c041e68e4503861b1a722c9df1ee241bc74d902f0f862d8486682651c891b1e0f7819100d518e687a80db205d0abe15790a302aa43da157c16702c241ba019c2af0d8e00ca308c6110c711b1e0b482548c8f19043238744855f00cc157816520f2057435f90b0863313f40ca852c855f000407b80331d1a1b1c15783cd038607d42f6815d0d7e05b487b42af80023a3401986c701ee0c041e681c303ea057435f81c302da43dc2f4831921f206ec1574e898fc6069402182e105ba4a4472646c781ee0c041e681c303de07d41e186c7035939460b290a08d8f12a4180807b1c82128c2e486c70376059485246c786020aba254c15d02ca41ba18cd0f5095243e2019c31900663e340c9862182b22e0c7b841939f1a058c7ac4033800203cc7468879006644240b1907880671f0c07982f725e2064c29f8033210a058c892453fa03a058c81e43199d1a0bdc00080f7063214fc9718a591ca20f340e181ef032206947a1878900661c3c7d182df06020d0a29fc0f70c423d641e681c303ea17b40b38ff48633000407b8e8d05ee0c649718a591f0639447f981c3079a07bc0c881a51e8600cc7d183010f120b7c19f834304ca1bdc3858ff91ff612ac15786c70a7d395e2e285ee8633000407b8e8d1d123e0c7ac81c302aa3dc402d8e57063206b274ac499223a1a84355861718313a4607b82f71fe642843e19161006e09a444f8ce5058a416c552803b0142126418083cd0d4e0d0a746ce8d1f663a440b491269d270f8c1f087449d233a347d9815d21a6059435f90869d1b000407988791d193a3e07988789d1b421c7448163224d3a26000862181e600d41e681c30c413a1e25d84249d0b1afc7b84cc7807a331a741c4ff0a2933661708cd89cff40f467291249cfb41f406b901c9cf31b6c3ce4e758e661de2738c8792115390602d81cd01a138e60e7814890eb1a8434c46c785ee0f0c3c5879b1ff618cc3638e41137d0c661e68e5114b20c0417b807b1c7203447d184a304d20abc0dd8ff70632131c7fd8fe70c7621d44df82c50fd60d0c40986f70d9139b60078e769cd7180c3124e69803e093a733c69d0d9e1a5a446c00f24610efe1e6830103860eec1df810f07550abe17b81ff00ee01543e38e7d055d01ae081888d00d5240602d89009caf03dc72b4e65819e13ba72ec70f0f11396e16f87889cb307441dd4e39879a0c04076804505ba38e272bc3cd1cab070c0f74e53875e03421cdc30103a20e6a727c1d106313936099813902124972725c6f30de2182434c4e4981e648c2672c03119c9391e36880d09c8b00ec1e6830101e600dc44f82c51c7302841a18a118d4e1e2201ac0f325e100060009115006a3f440b4815d02ca44ac86e86bf212100d68b58e3922d6284406980352256058c43c9090806b034c8c082f7186e00d2508d16b230207fc03a82f7186e413c508912b0366058c0b58159212246ac86e81051cf207340a591ad0a7a46bc8d186350966220a508d16b05ee28449194e4190261faa71fc105029538ee026840a8faf073402d87d69c7309941348b81229d3896317842499cf052c0138422806b413c06d91a91042467401a92e32462424401f914f19cb0b2c44f4a11807a00fc848914f032e00ca000c00114223f140b4815d02ca44a4671d0d90d7e422a66fc3db081d2846508912902c605648458b8321b1284650890d901e20efc662c011246128460aa87f1a5c6422a3e2c4cb198910ae1eb842287df0bcc31986fb0d910c66187923a855b180c34c422187de0882030c6090ca900b634e869880030004179807703fe00b416480d9055a1fc418c826f0f8a0dec508402d8002018481d826f085600b40b48c371f0510ae75a8eb701d610ac83c816525e23e0a030c06119be05640b1902f1706407266fc061186e05a466f4ce1898e108a66fc15902c63dc45c18f58998b1e6c0474033859600ca54ac40f0d561272000d10f0002459a450c54708451ef625d84ee8f6f0f5c20545bb80521032016c02d22110c6e3a3878885af0bcc31986fb24b20942047c30f0de5022e0918223005501c622f83ba80c30004137802d80e20954030807100020b5c07c80df03fe0bc40168a9511420b24156831b1cfa1ef426a808e805b07fc1788887059200b42dd82ac805b1edc06f82c9005a023c045831b032e135485042af855e22361cc83ba85af01840388001111a070c0ff82d71143057435f902e911b00040ff807103860b5c030888685af037c1788077059200b416b488782ca4072310c1ad03dd0186038806104ab059483e815d1989) (q (ReplayFast.packedGroup 6 0xbaa45dc07b00fe0cac45ac22d05c9095612a88b512a641e445e859f12a122d62cc8950907320e4420852a84ab09544a7907921b222ec45a88c5250122d645a857d0b5223e2462c0c1118702fc49848bb9d6241e473480c1017e22ec46288c3119a0a944b180b5003e003c03f857d026648c40a2906702ca3da2461ceb1118a02d40408023003e003c03f800b21ba232c940857d118604cc918840f028a0fd483581651ed922ee49c8eb120f239a406080bf208e05dc45d896392624a0245dc07d00f640a4044801f001e01fc2be813320ee17b42f488bb20622a544b68963054a05148564a95810201ec011800f152a126a818c0b5001e48c4040802300fe01f433f800b206e00042078963028a40c286ec0c30182020403f87330ece1d948695047818202fc1e28765250215f482350d9929e43644cc90b3a0f2167c468494fa1b2253c845c9a50b32266283bc07d00f640a483b836d2116418a857c79d078940c603d807d2056259c2ca8f6321661114857502ba1ba40c423e902aa1bb120424190e4929f253c85ac7650ef1253e06080bf078924e6060802124fe098a498c765078924b60a290c702d23dda45dd0b506da4442291c341079d095612a89350b3224e212ad0d9129a39a406180bf004601f483c88bb126a05dc7588931125a15f494087670eca02ac4a785db0b72095488f8523223124b64969079117605dc05a801f001e01f40999231023a3d340ae90629d6315ec75850d9a1b243741c188bb0b3e24d2855c4ff0b8a1db42a75037810201fc005807b0046003c35090aaa05340a41b69036a1bb41e41c18938a1b316941c188bb21b2168449650d980f601f40d6812d071e243a869c6990d361a7437950cd8d661e3a858c74124b9421e3539086a157103c24f50a58b56167c4b3480b90ba202a850c23105c9425e03d807f066641ba83cc07b00fa41e2848c5771d31422e0cd90aaa10f020403d84e5093942162fe861aa0fb030405f92c8a0f307ac0d5507780f601f48839077033640da837c6a905d1416e4358810a0a319c433488f0a09f08b417548d591aa243c1c688d891ab0ddc1c088d4a0931f0c1e750478b5225ca81fc5c50be140f6279849ca07725344af8ffb86e224927fbc07b1feb01f40d54fd190b622aa7e2c0c3016a13ca7d1c6a50f113e3617f8201051e09727c1c04701413cd656583f31569083e10782110e893cc63a28211075511d625683d5083211d42334f2f89620f5431d84188f7f01e425787be9e5b1d643c74f2b81ee3ca60e180d09e4b07140684f23899210a2790c69d0d253c7e17e82d504060aea78dc1c306020f341dd4287850e3f5c13a916c970b03c45c24287851209bc1438fba9e13016c7844f198aee18e627f86389e2f17f430e4f15809a337a789cef501a201f41d54f118e063c3e3d888989e1b1a6c35084709e13017c2a64f0789921e72782c0f901d6407a781d0f121e618cc86846418a6a0f8c3ce864108493c062ca84609dfb113c22290e69df3012409b4ef78c96098a77ac07f060e0342779d25f0aa63bc635086949ddf044c5a44eed9ef61a047b842ab859207fc1554eeb809a00aa774c1c7021a052a773c5351dc7131c2144ec189823b02770c3a916613b7e1708edd81da028276dd1ff0f213b6604d81ae9da73b4c1e74ed589964892531c3cf14c606a2769c39b0bed3b3e2fd861a9d97218c42b4139820e061a09ac139002204d2764c6b70f1d3b1e39f86249d8b0c1c1e14ec38d3a1e22760c3df08493afe28a8ebb8e6a4a0275cc619105a21ba75bc21524b9104e35287188813102400a84129d6b03bc0504eb38e8218aa758c76925013a5e3a88e969d5f0d341d54ead84760d9a755c7810f113aa61a683669d4f0d341b24ea58802146a751c3390e253a8627f85189d3f08d41b44e9d8c4e1d2474dc7390f113a6627f85169d2f19bc3bb4e95880218aa748c74d0f111a1e35b86869d1b180c3494e858c0e00aa310c74d0c4139fe19c83ce9cfb04ac28d43238c0e18140154175864605d2738cdcb0be5394636e86db01a2372c27585f29c8b1b740684dcb83d2078c0684ce5825a0d9a671c30f0ddd331e3bf8478913f15943bb488786660f3a412c7490f111fc619987148fc3080c15e47cf825a0da23e5c89510dd1eee25e84eb01a11b1e2fe86888c7304b428b46218d461e222eac3070752372a29fc055104a3bfc96292cb000a0942254c07b01d603421dfd27701a201ec0d542af808e027a156c1790baa3b3212ac7dd2169035607080d501be41420dac1c501f206d20a3c0530a4e21dc3e7814684431824349412186061c3425f86ee81531abc24f406b817a02ec04786090de100d608381bf033e061a019c243048a0d3c1b2400b8d3e0ab2000c0010066459c0058fc5006a05a489440378682033c278403580163f140ae816519c5002e079800b2252058c738400b806e464c00580db006a412201bd2e32116059c0aa919521b217b401a81ad2469002e3e1914703f60154889919304d21fc43e1914700ea040401b835d154a462401a9049032e121c04687bb0f961f840058221024100ce000803301a601ac06e80e101aa09540548007055e3a240b6815d20ba40bc2f681c1079a07d2157c0070952221c03d81c100b60c041e687d71c820e6c0fa84e307860d0c3ce82e10327) (ReplayFast.packedGroup 6 0x36fe2dc8dbea5fb0e141c48af6a5f7139415652f98b7224b297ac2b101020ccc9798ecd003a0f6497a92f7894213a472952f586664bcc04080951ca54bce27092f1898a1c524b6c30712da3bd2977c37112954bb620b863ca5d7155c94052e98d6e4a4a973c371192d4b961be8b9ca5c319946fe52df86ee324a96ece0f25b70ddc64b52d98f962522557c38d155d4b5e4498776a5ab19ac4a052d386ee3112966c209060a0b0a964c37718dd4aa61be8ba0a3ff1d5c5d346418a761902045c233011506f63ac91fe828f06f40a342d784e60b5a94ec0f510f146b626792a8a2230bfc8885189887e46228d5d1ab235942b60dd90ac9e570c04795459781f2165a43bc05710ed495e0e59256a48b07040a55191839a4a728c5c65b1d9d3bde1868ef68e4b07443924cd981de3362438c0ed10e1001e00392449d1b1a7c74651438af2450a57cc30515f141f63c1907c9f8f46448c584331f8d4b1e0228246a5870f6428d52bf881a145295ec311079d4ae617f8260a56f1d0432a52b58c061a7c3134f0d9e1a1a521b1c28f06c54ac626581d10f36175a510c59b0b52169c5104e338ebe1d543ad8e3282cf059c7a552af8cd64a8a956c66b0cc619d470e52a9887246fa92dd19324b546a61d582d524c921968c9900110ca40128c9d1a923254a8e33c867515dd4a8630f929b91f21c0a94cc20304894a5e3a283db24f71834015527187ae2cba937c3ab07892d5e1048b56a4b303c403752578986175a92ac6a10c1e11b4349524f8402098a926c0470139491e7ae815d20e548fe03a810303721e8291dc55b0abe48d62b28d90a45f010491851078c76441a908c05b242210cc21c90e484cf1cb4393855483f707ec13352298a121d128dfd1bf088a112c8e851bfa37611448df52278c4a489639f851aa443161c2c2921b89fe146a90ccf891f1e10b47c547ad85e61eb2908c05b00b23db4905c42d1ee5462621b9188a4133c3c38047ad85ee3efa26ec7ad09b947de15291f6a3ff1af431e51f58d7a3cb28f0c743235f1cdc2aa51ada35a46f422991bea35b112422591d6a35710cc21f843d239146a621e8439087e47928d1c1ff110526fe17b89bea23b032405b8491223a13c23efc7df1001443e354878884cf099c887519d803200343a6874b026d3fce0288a589e8b3fcc2418f44a32b0074006840f0d56102a8c9d193089e11448eb5193a39e114c8e8518988623f727ebc6010c4d195e7eb8fba8ca7195c39986528e3b1c8c38e85289d4b13fc75251818ea21e328b5c6af0136128288ec01d001a1a9c352840c93731dac88e49af843a187a4bbc01d001a103c02f805d00b625dc4d789b9130a0fd420b90e106da45ba0a0c141126d20e63b184f91072142a8b3c6a50c4945863a39252a253017c8948439088a4252894c05f00b23d5c2168f54a1df016c02c9128828313644a3413d828204f43d04a9f887243822ecca9f00b21de42ec90ef229f10e421b9006a1df017c02d80591fda057487751478ed21de28a1c76900be016c27f85508bb3032406287690eca17627ffc1611ec92a7e85a8fff153d44a6832912902c644ae0ac8f4aa253016c83280591e9f3d940aa8f4ea0cb05a40b2815d20c93ffe06480c50bad2a7e02c8a9f0e8e3ffc3c49127819202dc27991258d4e13ba7ffc05b00b243f40ae8ffea24720644584fd784ce3f5a88fc00d00361aac3578246a23b017c02e86d50cad446646f814511ad3ace356823b1d66497288bc6ab1d21234e88b837506fe234a88bc8d707162432861c05b00b2430c7b981591f1d430e0b4815d2185445602f805d2227180432a41958ebe06549445111852639dc009825aa21f0bcc441510d8e7e1d0c109510983f6441e17d8250a1f3010403650f7a4961092080c101032e05f286cc20d04b542b62ca817ea157014c0de87c6a0ef03ac0d0809ca0d71414833c3e70e89411e0848013069e04c281bc5a918e140c63a69202a0530eec06888c183da230275cc1ab035e041c5a44a958aee424481f86bf215525b62738e709183139c2f948b792da22dc08f88c092db047408d891292c71e0c3c449538daa253e3b5879c92931d4c3bb494187ea24f62fe86189273070c77a49318d064b043c646ed861e1bb2478c7510eed23b60d581a900860282474c6b70bfa3ae434148d986a2049c1b348d5824a06ba466c6b50bfe1a0a465c6af01360ba2461c11906d100064618000918b1ab43c448c38ef20304461800184aa425c46a88c50182008412d8255212e39a4040807b00fe233400088d91196002c351869911ca0ba417586970bf20c4410a86b30e0623e430d48cb91d2030c06088ed0dde1ad4882836d22fd000600083811281000646280c10042096c12a909701860e0400088cb12621bba465c381119601f447891229263232c040807b00fe002c351893d05d20bac18882150e063b3c47cc82d10fd232e040807f0d661ad4465894491e3164449a400181860304040807f00fa000433f86b50dde4782466c94d06fe23d2465c6a30d2d23164628255212e232c47886671375232e46286790cc623a2462c255212e232c3b388d5119a2312465c255212e1de446588d5938a25241c088f09197095446588cd8cd219dc47288bd11a9232e3bc8255118b253447a866d136a22f41b98924917b01ec03f86ad0476))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac52444e989d2358c2d58a5089d3168c2d28a2c849b13a423b824d0fe31a94511424d92922f8469f87f116962f9423b83d907ce00540148179098a033c92f8d95048e08746a28da5260e31bc6ce826306e233fc83b8acd07e609326a2cbe112924b245f247f192922f840bc84c509722f9435487f1271d2f865f084e98d4e4dfc2744be189d2252492f845b02f211dc25c84c524b600a400a83e7260e4d249a18a31048e35145f0507786720a626a2d25f02f211dc1ec84c507ce4c1c067802904c612e4518934924b6116c38b83391a8a3cb46bf859d1a7935166cd8d4516a231d46d08ad107e60874126c24d22813cb6360938125823cb25f0cbe117c6197c83b53498d4a1c429a1c179019e13a492d9348a65b361c984c59d1a8941de5f58be117922f8c9c083f32685244e3528a2308ed13a69968949271a1a9c48984e920ee4f5435384e920ee25241bb92f598ce166463444e98d4e13a497a936089d30ccc35384e892274e34353932d12922f7448990772611244e4a48bdd0d4e0f1c040833325e2244c984538da65a25240bc93db09724e341bb93dd98a2167463353d789fa2d0a9c6cbdd271a27b4959930894631aa43f84a2f945e16642cf8a30945f35ec2d28a2ea6cf33e42cc8cfaa65b25249969367266e340a9b3c949265a4f5c9b353db9b0a4f662ce8d42a7af0e2499653d59b0a16646c8532d92922fa45da894926594b669c0865d25b14f4e5ee859d17914f469c092c127954f361b88c8aa777166c6f952f38d4a258a840c6a7063535363548962904b1a944124a3b8b5228ea4a4c94927761a9c23b8015004e1aa401486a5048e0f6497981371a9a08741fa90809a9b166c2d38d4ca5e7252435486a70b4e4bca840c11f21014eee35393c092db0ddc62a4949a6fe16a44b693bb26d2166c4a44a41a5522f024a4cc031be629049598948a78f166452053bb92da4bee2cd85a11bad28ee2cd85a114754bce2cd8b3c92db4dfc4b65077a6d24acc979496d904a4eec9b492fb12da41da9b4c4b926d125b69e385f3279a25b29e3c59b0b4e28842f98d5503d64f1a9e7c59b0b4e355a83bd3bb0b524f0427285f30b364f3c603496da652020476682ad002a03ac4b19077013a1cbc1d581e312d94f3e4f781eb26562ee29e0c59b27814bee9dd85a908b64bec9e784e50e221acc26282ad0136166c51e8a450bfa1a0c437882d27254f3e0bc84b9098a1fc42cd85a7278e4ef297dd3bb0b52166c2d389ef179a026c27292fb279b13143885371a6e224f29e5c6c10eb21e329e3c38919d94eee9dd93bf0b364f1a9e4c377163d4f1e2d093c586ee32129e1c37716394f062d38bcc89d3232c15884e8a77f16842cd8ddaa77b169c6aa53bb8b3616845fe53b98b36169c2d08d4aa76f166c2d08ddca76b166c6fd536989ca05e2979c4e526d217cc1e692f2a6d33b3400a92fb11820272737ce6f26d144460799110a76716a44fa53b18b4e28aa9d7c5a114014eb61c48a0aa757307432f8c24a7531d4c5cf539f8bfe1b049764e858c5a189c2028e84922713942f98913273e2ed2737ce6f0e3139ee73d8718a74f032c0f753a58b42293a9d1c33b01a14e7e460939ea7430ce438a539f83ca0eb4068539d89ca17ca9cdd279079d4e6627285eea72f1394388539586760c9c06853938cde25029c8c7650f394e3e637837119fd4e362d58bc8a717169c50a538986fa2ef29c3c37718e94e1602280a4a7071cdc3bc506787ca419a9c0c5ff0d821a0a866d0cd0e214dfe3a3896294470f9c1ec8624943f288c9bf8a1f0b4628c29bfc5a50b5634ea511c5a70b4216a4511537d808a027a9bdca390b56350a9bccceb0b56285a9bbd33917d24dd69b38d02a6734ce4997480b90160d7a9b9c61926e3481c478536f870229d2557c389155d4bc625c92f0a6db1dbc327447387be1304239536b8d823cb29b4c4c50de94d9e1b88c72a6cb0dc4647536395060de45d253618f060ccc17382e925e6278c766872f004e0eac0e48188a6bf122425c85150a023b329aec77f0eda1d129adc67b0cca2baa9acc76f0cb14d5e3a59252a6ab1d2c4b15353810247e428a851707b2049401551db8d82476a9a8cdb7191a16d4496534f8eee23c43aa875719054d361ca8d14a6970e0c5d352c3810200ac09892c2a69303341e152fda5fa34ca9a3c5b51b6139f62018e7ca68b0ddc651534390de20b449e5341819a052299fc1eb1d714cf60138015026d4cee0128b48a6730e2499bc37718794b4e1c492d2a66b0ddc620533386ea323a994c01d26514bde282802a89d313a419992f725e6007476653318eba1e3a997cbb5265b0df45ca52e5a5ca2ef298cd31917754cae1be8b9889d3026c04084c51d9a00741ec916b09d203440c181c303554ca60648ecca64f0f9c76648258f06209297bc09b01020ccc3f892f309124bda992c7690a954c8e3b5865892930e2468a46618cc22522990c6750eed4c7e300864ea63b1af43309292a63703e4279531986fa2e6a98bc6690e054c5626286f0a6271664603506ba0d63b32988c601260d4c3e43e8700a61b136438051db8b72476a985c7590d7a1e32984c59917bd4c1e3b3864ea3b7105c8ed4e078d6e1b0470353058b6616d46b744dd8bc21372981c02b06aa4c062838744a4b71d9473c4865a4b6219297fc1931cf1) (ReplayFast.packedGroup 6 0x6b407581f49a93168c2cc8c54870b2a641c28c4c99770dd41c38c4292d3358c1ba8dda8ba7033c2e947218e923e8a2bcc375129515761ba8c9a849b09342ae89691aae09342ae8969197615e41c787208af3101c1ff85d109fe16bc92085d90af2145c0928d470056492c05f85d69a8f1d243c183530c0e1d1265dc24d0aba25a42e8851f1976351c412859923a64b226a3ccbb0aba09344b4896b104a0e3c6ad4cbb8aba17446ac824d12d2354496e4969880249b470792228abb15746a4496586ea32ea2aed181080225a41c79209104a13b42cc85a3080e0ffc20087490f0635546a9896512ce37f435b84d91a8e16d42ae91eb23c61bb428686010ece38248af5209a30210046a88968a3a7168c6a985730d6e136433a920911e146068e9838f12d220946b191811aa21adc96485b50eb61e3445687b10e424b6c26c8704a5b7168c59e831106264f943bc87350e6e1ccc1e7851b0c52067c93252c98e4235642d18d46a3a716644b451818b46354a74cc3131a0d385e2da8d069c1f1a9424f86250c5a1cfc3a093f324c925a64b48d489abb1a9418d4d499ac6355a4b4c96912d70dd464249699c2e35741c788251c1e1adc200859d0e4225a44b58d491bfb101c1ff87490f0613fc6fe85791d3204948c0876900560d4c3a251818c0e180487b4e0f8802383a70bcd5d071e20946b18d5b9c1e1adc2ce87211ab235266a485b90eb613f43c688ab18ae0d2442d85ff24fe356a709c4bf09e5383e2ce8d5e8d0f1adc449889110da47f4343858b230135766ae8dd69c130d543a24d5d9ac635726acc4ff0af214526a7c6550ca2352e2648422849b093426181d10bad09361ac824c92db0dc463347f1858e1c0a126c24d24be383c22d896d1bfa1fc40bc84c52622355c2cc85a31a8e4fec6a7496d92da0932518c377192125b62d18599146225b4390424d9c1e093492f878308b6384c6ac831b1bfa1aac0bc8d570972131493f8ddb06921d747048daf1a96375426a91d29c1316747048d5a9bb732142ce8c569ab3356470b8377193928c63558401146218926accd59278a376a6acce0f08b63562704c8cd0bfe4f44437858910b535662ce8d5925921c826acc6ab080235647968e0906ee3252709c7831bb216746af86ab0636384c1bb8c9894631cfc51848158d6e1d6c3c7471b8d6e1a0c38d878e8ff70c4c3fd881505a6020c0d781d307954b0e94b925a9ac71d246b152978b4216646c0525ba5f636328edc76b252d457e3c1802b06a64a5a710c4170379387e26c87590d7a198c2da926a9c1f244c2cc8e0586ea322a6ffc4c50f3937f627f93249abb16746ae4ddf8cea19bc7104dc1a79a34526b1c6ab12c528c6200851b0d564ca43a0860707ce4fc47668107019a12e49fa81888fe31aac9aa424d849a1d2c99487f126d24e346a685f302f211dc06780cd0052009c00a83e507b24b0c6b1851b033e4faa3f8c1950fe20c5618a8c028fe34f6c0bc84c5097206543f88a311bbe354406680cf1c1e496c1e14b6f829215523f8d3db08ee0f9c1f28015005205e4262925f032a09343f882471bbe37f41d88d511bae383c5b78dff1c224c94983821d1b8238142dc841722bd37f66a892e71a3d377e9ed819525b635462d185991aa136f62d293c692270dd464b4195849a244c0ca857d26d217ba0cac24d12264e340bc847707ca0f6428a84b9098a4d242ab83e724be4c1c992925b08b606546ab940127fe16746ea93431b5d06569fe81951b7a4d1c9e88ddf0b3a35926decdbd1bfa476c6e941959bce372470f8ca71c0616c427e85ff06920652a00c5a30b32351c9a18d4ea68f16cc9a353ff9a924d0c6ad53fd983e302c60b93fb17e14c962bc9324a7f716d49e84913849a1d2c3c1932912264da42f9938d02f211dc06780cd0052009c00a83e507b2358c961851b033e1e2435493eba7e20f0c39b8e789227244c9ed87218e4216742cc8d608e43376c2d18d5486bf1c841af4e09a7d6166470b8f2d1c114fae6f68f2d1bf54d966f285991c014d4e02192ff81da0272527d3651a3129265248ddb0b3e293a524c5990b4a2912489c24d0f064f6c0bc8477097200a41f283d9122639e439b83b126a617cc524851b033e4fc435492fea6a70e549f352d9979e16745fe4913a7b611dc1f383e5002a009c0148179098a12e41c7932924be093422d93eb1226358c4f893530aae4ff49a592d927f64fe29fec38317394fee327876f0b094fe6606859918014fde604859918294fd60408e7d00560f6425093f38346146a9f8c3ab060e0af29f7cbff0b32302a4f8d3ef13e2167c5fe53ef8b3216944f74d63a5664b0a6abcd630b32168c6ab53ed9926166464353eba7b605e49f4c0cd019e0f0a6b1cd630b3a37729f3d3e519de167468753e58b32168c67653e38cde15bc30d93e1a40e1dda9efca190b32286a524c0cd14914f6e126938d8e964e063538962a6ff16e46de4a2d8b562f5a404c809105a0d7c516861ca6c30dd463053438eb617f43609381082e197c43788550c794b261bb8c569a47348c2d28a1ca283181c1128626a0ef1a946acc6010c4935163b7874497c30e0c5c84a49817a12e40f785f2945b0fac08c851a944b289451585a3149d28962d585a51ac125264a485a30b4a2892511ca2319de16ac50d4a238b46169450a49499ab2)) (q (ReplayFast.packedGroup 6 0x2a8c58f45df8bfa22a445688590ff221b43d88f1705a61a0c2ef870495471d6c27e85b9154520566d78dd9102a37724c6c34d24da34e41a6926d0abe26345a3cb5d0b362d1a4c6c55f216a3444a1381830f0642042e883c3061e0c044c6859b1ae2364c6c785b923713446687859b19f52f369f392d906e2376a3d2c7a510ae42124c6c37b190924b62cd898c9073020476847d59c0e503c70a45e5828a20e22afd147049a157c49693ef06ea4fb22afc55f0b323814126855f179a166468887830bca42041ba8d488bcb16d42cc8375163a323410e85e51152216493f87d52109202627b88089a230dd463b4bcd8abe42d42cc837519212d7e1a4876310b5178e2d08da68abf42d43c18d110abe488c2f190811799178e2cc8c03180a179435b88ad0f622d7a2afc55f216a0d34a138b3524ba0d940d1819f042a04b42e883cf06221f0c2cc8db10bc634e26d8c5a11b01344685a93f7216a51aa551c349154520ae415885e9a0f41ac24d492d8abe42d4126834d284e2cd492e8365033e17441e787c30b32379c6438db1268e24b259acee9029a00941aa93f095473f44a0548b1804a50f22f1c78321024d442fe86b711621e4ca0488a90e0a216443684cf0bc522c62d093048bc73c5c34183eb08b6126a2afc8b10abe178a458c34d0abe22169368d388bc74f941c38bcc8abf09342f1855f1a2209342cc8aa28abf178c126855f250651522f1c7832102157c44285991a2e178c9419234910b166459a88850abe16843b49295070e2f72442cb351162157c941859928c616846c081dd0d6e2d7c70b8884966b22c42af85991a2a1adc59a8d5907d619ac5af88f912792d7e335930c966b168467c48b19162157c85a8599166a0e1c6044b35a5065052458d0b528c1157e3c19081049a157c45885991bc522c62af824d216a519c6888599268e2d7c6f08db103ba1adc3ad878d1c2e22c2551c38717fd214e33592a08bcb38ac6da86b70f25177e04183eb08b651422afc783210251742ef8b3528ae2a8c2cc8b5316c607742af875b0d6e1e34457885309b2179259ac5991669177ea2e87832102341c2cc85df246a4b242f1c3871809177e2cc83130bbe178c6da86b703ba1e4c89183ca8bc7177c18985990eb6517c9e686b70f1a22b445887b110321c142f183caa8bf0d34a2f926d252d517e18986b728121e3438288b10bc6385e40c94688bbf0c4c2cc85b50bbe36d435b8705110a206470b4db78b6616d46db4e1783ba51a2683c7832102385ca2f85a10b3233e468a8d07115221649648bb9043a51b633590849a0f341c68a875b0d6e1e32a2ed0b528ba51ae1a685a10b3249b46c3546986260f2aa33c5991bcd51962cc94638b422d12551c5b3154551862cc8d1aa8bf166468b4e178b66385a8dcc6b7062646e2a2ed3f70b320e1c68d4dfd870e37f2a2dc5fd0d093cc63c18f3127e148d62d09234a8ab1684a2a54599cfa0fec70754578b322d92688c5991a2151362d0944ca8ab16646be54538b3235faa28c4cf0935513e07881aea89b16645ee544b9bc22d8c6f8861f105a1feaa24cbb506f62e529e6d3cd1805511e1ed840ca88b25b45ee544386e23192a20c78327e20eac01280290a12083aa1fc6b10f1150f60d481ab008604daa1dc30d21b1205e3d88816a87303342775437870631c2a1ac111029950ce11a8ae2a86314149ae542f9e1e1c1aa16c4c302f150ae11a8628a85312e40bc5427869a49945715425825208fc1b3542382320d925efcbdf0b362ff2a10c7790efa1da42bf4ad398ee0dcc569541f98ce0dcc5634d9f9b564f2c6cf541d9b060c4c5a2541b9af6506602381ac92db25b467c54178b3250562d08d86a82731d41b88d04a82304dc6bd4ec59d8a0eaa43dc3130e05218e431887a9abf169c6af540f8d6a382a126c24d1ac634e2a06c2010ca9502643d91fd0f251c6e43e887b10da47f438d4d61a8123582a05c6b70eba1e32a04c5a10b46350a6b0cd910b4e3582a03c6010c5150163528fd6a7731a943164d39a77234e2a01ce7f151935ee0d481ad01d6028269dc0130052102a69ccd3b0b46166469c4d3b9a7616746bd54018b3233e29b7c2370c592e465c8837d26dd2e46539839317214ffe92f854a8acf159c64d51ff8eee23c48ff53fd86ee2a3a9fdc6bf24394fd69fa8c130ace2fa29fac56f0ad22f7a9f5c56918d14f6e2d093d18b36343a1c2c38506e20dcc559523b87120e341bb8a86a07b01ec04080b5018640f291ac5991b0515662ac85670ae648ec6bb4559a46a15a42ac5235a46a35c29e3c4230ca54f1603e802127e115662ac8dc4a6c71d443ab8753195d4d5602c805d053d4d0e1c18b98a6830e0c5cd53298bfe1ad434253258eae1d545cb4bc5974a0dec5e253078cea198c61252e78caa193c12c86f0a5b7168c5ea424d849a4b261a6926d825a0d92911d26d181216c45fd424d9ac60934911526d8b6a16cc5f65241a6c62f12487c383121d488e5e692d8a413070c0d451eb8cea30a28f1c5850a292f362d185991799474e27f935c9fef02d405f81f51fed4606707802b1f4706149f84e0f86a60d540154e0980fa01ec0d64dfd86ea0e2c5434d5b8eae1d5461f4cf59a32167467a4969870e25a26abd25f02f24d042aa4969871e0dd4626424d849a25a41d88d6327ca0dc46a44d518352) (q (ReplayFast.packedGroup 6 0x464285883d10ba187c4d7821524ba300a2d6cb632896085410e8367180506463fd824d032216b43c190811a2e0dec64645ad8d6e4b54335885710b247f443e87030f1e1d6c74c8b5283231e0c840847b0bba06442d68d6f19f2360c40d941d0d6e19ac381887d28121c6c42c85bd127a0fb423047fb8f0642046dd8df516d2361c68d8df909f20fd496a885f105a20fc28581190ff608741b28c08a303176c26f85f69bdb09340f5942728791e962fe821d06921e92684c215043a49745f54c0f817a176a1f3c3e7216a215642a859b27b121569de8d848ac34b9467c43e7a16a0ec41f3859b0abf340c1bd8c7287cf11ec68c8df31b0a2d9c6dc85fd09f20f9c393874f0ed634446478ded0626196c35a870310fa21fc444885506d618fa1f3c9970772093468493c50f06293c603874d181e51042b0874525060edc1f385af0b92460499392490abe0d9c1f581191b0a36e42f28c8ea5070edc2ae92830be54b961bd8c669ca339443ce52dfa5de257227dc4fb27ad4b763ce85f30dd2372a700c4fb09fa35da1f3c3db07ce157a607c12906c915860c187830e6a142400e83db07ca0edc2afc55d0936068404985f30b9203422aec4e709be0342126c55d049a15842af8e0125ba303a936c74328b1303e2ae824d0ac2157c7008c0f24da15742b0824d102a362296ec34d181f4b7c6054561981e0d342b0855d049a4b4a607c55d049a166464385610aba0934607837727dd303e9368c0ea5a70e0c1c78b9c981f1574126945496ab168467e4573a5a64b922b0c55d0abe09349b2455d8abe15841a685730aba4b74607455d96aa15d42ae4b55a6664c642ae8b550ae64f2410e8377193a376c3a8938d166a19a464c53338aba15cc2b0834d26814c6698c838f0ab94c662b0834d0ae615741d893188abb157c2b98561069a15746094b5596aa15cc999837716be31a2999c5730ac20d345ef45738ae60e3c999480b843a202c78b534394ee39fc5f34d57a85a355a999c561069a15cc2cc93428ae74ccc2af8572a66715841a6855f262515ce2cc93328ac315cc1c785608ae715cc2af855d0ac14c163b7874524f7182c93d5123915222ac42c8e17908642149828f1692d71adc18985df0f19197630682570ca915862b9865d24da448c2b985610706325a32ed341224515862b0857317bd1586891896b0ae634249e2878327ca158492e8215072e4fb432e908510ae47f49b58e168cbb158432e8e178ada1d344ba8d8b1c2e4b022b0c5690ac235c29f6c56d15914f9e1c18a8ea7cb448c4b5875124ba08543378b34a7c719a43ab910292d7448c2b9896b24da4d029e8c3fb0a3525ae2b9896b166d448e2b9855f2246304a9e6c4ff0a364ede026840d26a300a412253358eb64a160a292851cc7398c2955123a4da2d522b9c5990ae52f865338e7f16992d761c18b18843308645ae4913872a2f822b9d3350ae6244c99a887312264d4489183b1266a4f345b48c910eae4eda489c91326864cd29e6c75127864ede10e8377166a19a4646938d1a91448e99a89132246513443993c30ea217f410e93e2a6a34cd44898de2978b25a45e253358b32157c489930da666301a404c8a9115620244445305886214a2489d26d0b42244a97cc38319154b663aa875718ed4b0611182330055244e5aa891325430e0c637491392262d5489192a10ae61d4488152a18cd219c4950925d24ca0d940cf8e7f286d4a861c18a8aa52b4994941c19f06c9496e1c18c3ca3732a9c1be8a8a95372a141bb8a9aa24725aca0b51039d6e2cd2835cd3506fa32d2702c3c3061e0c2c329485b86921d7442d4b5596aa38127e8c5df0f1d3e8e35384a09da3166c5b34e178a0a182c6a24e078d6e502c96086849c0b157c9ea4de39bc20e249954de1a66a2ee26d8c6d512a61c4c1cd87109b5f293c6034d93991a4e0462a4d338b9a1e72692c2c728b534861bd8d329a2337dc9c08d5497fb2c641bb8b02979f0df467f4bcd87061f525afc59b19092d763388b3492d70ec44b54b358eee481c842496b92d62cd45ae93d10b360df46424b5d966a2d562af93be966b25ac67d855f072a36424c6c37d18cd25ae2d089138abe50041bd8c730fab0e5461e455f849a157c3ea8c931226362496483751815244e3ea855f049a20562cd8dd28fab157c3ea88151226303a442c6bd254120561a6926d0faa157c92d47f99bb2166c6c747d5a28e157c3ea87f912d616745e7837518ad1fe63ea834d11091f564c683b10bfa157c3c19081102a2d544b587d50ff22c223eac55f102a1f5463c837517dd1f562af898d0f06420440a85fd07622d544b5875b09fa16e459a821d0faa1e3445488ab10b22d7c8428c990cb649fc64a47d5a4fe1f5259ac55f131a0ec440a8b550f0642044b585b90ba22e6c60886b7166a051493f86ed220525ae4b58bfc96ab32741ba8c14902b1e0c840898d076217442af834d284e2cd492e8365042a04b40cf83cf06221f0c59b88150b3635c497c8c68902b2d7440a8b551bb12cde9db8d92931b157c4c68bcd0abe263485a878321022cdc6888d21070e2c245f78c110b720c4c35b94090cd61c0a690c387182934260128fa2966f2cdc6928d0f1a122eec690821d0eb616e435b878d11522164a364d1197fa2d746ec8ddd102a08741898b558d6e177a3fccb5516e2) (ReplayFast.packedGroup 6 0x17ca2b0c34d05470a8c9ba859b149d0a8e603859b17d106461268eb1032209343c1831b0d620d3440b856103d639fc15145618322206c40b85ad069a166c2b045ad92da16b46b9871d1b4d16b64b6834d0f1a16b4a094817832209343c1831b0d620d341aa8817074e50f240bc73725020d541a6878f0e6e205c00683a72821206e0c8881a905b169c5f2481b869a4f049e9481783c617a4728478f801e04dc7044191849a3ac40c842d38d6e4b5431b933083230d541698191069a0f2c3c7834d07cd1e3e2cd8dc087cf166c60143cba71e2f920c8c35503220b4e1d38dec832306443979381069a0d1c2cd85fd07962d4c58e82d316c90f2e1e583f5023e202a1e5c5fd17da30145cc82d389f21d8c3d792d483231cbc9c0834d03222ccc58183711631065635a92ec83235114a24838719ee340461e84fd0cd61e3a041c1910106179442a408383221794168881701060f2c0ca859b261906561268dad1b0a065426784e51b521adc1f3419592f209349e292b30b86074416986a724f2065438a80931c9d205e16880830e9a4e041e5824d0ffb0b4c3f8c59b1bf637dc64786b70fe2133c96a866b0ff7216498747f1a56616bca0588a910b24b52169cb4f1b5a36146398da90d6e0b4c26783e78cd60f9a169c6b70bfa4acc2d78e0728165024454866b10b21fc4842408387961e949dd83cb0f4a09343c187fb09ca1a9c74881950b36020c5b38c07043a0fd478b88610ffa0b4c18887188ff70f2c3d28ed107961e943fd87b50b361e946fd8c071bee087418986b707ea214a3fdced10bbf1ed42cd8dfb191e177c6fb47b58b3634623d2cdad0f4a340a2efc75d0bbd1e966d28d85169e1e0c38d8da90d4e3a441c38be88e3719ac18986b70e361c0a2f2ceb104990f9e38d870087974f1412685c511460ee43b683b70d660ec475883cb277609349e285c507721db41db88a30d660ec475883cb07ce166c6d744fba5be248a1f3c24d1d620ec445186b308f61d342cd8d111a322d9c18992d50cd64a6a1e5cb4f12f2340c728855d1b5217cc189866b03a61c0c40b83ca83230f9c0c88855049a1e0c18d86b109f607ac73f85e505470a8c2cd87a5159a2f941b98c6e8f4b1e945628bdb06e631923d2c4fd0f4a1d6c2ce8b3b17922ad43da8c508f4b2d445f58c7515a219cc3c7c7630f490a8e3c782a315ba322c1b98c0285470a8c5698bec85470a8c3ad84f90b4e4f0459e8ab718aa1ed633987a48f1f507c5ee45e589f609343c1831b0d621fec77481eb0e8e0f3c1b2925d1cba1c2c1b18119042a4acc93f87790b5e3b8c3a785e50b361e3c3da859d1a6d1ed627e932d0f6a22ac3c847b5905a385a2f2c81b07ea1ed46da85e519151ed615187b51e2d206e6b78c671afe051420b8f028ff709340f593c527e223b41d7801b017a4e6a3c7c59d1a7d1e3667b944317b516b62dc875b09fa16743c88b3b179208748914561a88a169c9e08c5506e233b227dc4fb0ac216b42cd8cf706f631922d6c59b09fa16e42ce933518a115862b085a718aa0dec67644fb8546166c98442a3a79e361a0c8c3e7278a09340c882a303d613ec27286a70be607442ed80c90986127412684e50d4e07ac2f981d1012648f227dc2d1054613ec3c68e010f1e16e42cd8da918e61adc0a285ac8f1b37dc35b8d851b7213e412681eb191e05142d685af0b0617c22d6c75b1cc61e32151c2a305a34eec6d242a3a78a09343c184fb0b5a1a9c74881950f061a9c74884e501260b44151878f8b3635da151c2d10eb6166c0418b4f12f20a8c5f442d181062d9c4cb8db9180e1d6c151c2a30306068491e85f2854708741d582a305a21fdc8fe90cc8b5b13ec2d6859b1a322d9c6dc8df706261d6c35b878f180e08747e8478f9b721d6c5b38d190bbf1adc189878f1d6e177a3c9c75b0eba32022d6cd77169e340c6d4875b1b0a16e44b58215043a49745f444fba76a36b20cac6a709ca12740ca84c30559064612687832102064427d85290b5a166c6b9871d98de1d6c2dc84fd250916b66458d811be20fd433588a51be209340f58779079e49743b38311042a22146f445299bea166c6d344fb8f06420427d85290b3616b46ba8c710eb616e427e81450a56211c457927f1b3d16b60f586b70e3619ac95e87028a5307ac3c190810a5216b438e894110ae47f43bc936b0ece37aa38ec65f24fe37aa2d6c6b725aa19ac42b885923fa21f438084cf0f2616bc95945299ade2d146c18c670eb614a41ba8bdc8a531adc1e7925d062208547e844fb89f6166c5a88d791b5631d468484fd0ec619ac0a2908510ae21043bc852d0ece105c6d044fb992236ec5b48d871bf21d8c1fa92d50cd613e442f87a5107e3024a11850a83231e0c84081910b3613ec67f8da71696368c6b985b909fa14a410a821d24ba2f92294c66b1ae61d6c5a583130f2222a445588ad10b2210c3d8861f0a5210b438344fb8b361e0c84085ad09f62d346ba875b0b7213f438e9123042a087492e8be68e3b35d43ad879089f717f42cd86b70cd61c6c38187010ff613ec5a1875b0b721e3445488ab10b22224421893d085a1c723fdc5bd062633da38dc6b72812162c38d45bd8cd61adc3ad85b909fa1e34a0488a922461c0c4368d248b5b34141bd8c7483231e0c84081911b6a2d8c68a8d811be213e41fa866b0b5a)))) (q (q (ReplayFast.packedGroup 6 0xd4e1268eb10bfa15ac5818b51169a2d0c58c8aa316890b4e126878306360a8c041855705a63ac41a9824d0f060c6c75883ca86a71d0c1a983551cfa14541fd8491249617bc2dec1d10bb50f2e3a3898c85a7093475882a30322020c2b583cb288a158c38d42a38322020c2ab824d05462024482890705a621bc93687430a290b4e48389050aae16f4451903f1cae0edc25f8dca8547064404188090aae0b4c15144fba7e22a341d542d390de1d0c1a385170a2a13ec08c83eb24da270440589248323020c964885b032217943d285df170e2e3c5c582d3164d177e42d8083032217943c9885b069a020c96481910bca177c3d246718ede19420c8c5570d06093433884df069a1d340c885f10306176a42fc5631ae51c6e67b8d750e3635e242dc34d278a020c2ab824d0772216c2e283b71e12218242dd2c9010620241a4c3490b36158c6bb48098106155c91647939a4232ca341c24d069a293c1b24671849a17dc12681e30786033c2ed85ee8b7b2d3c2ad8b5a869336142ad8db881071e0c041874b0ce2217c3c483490b7a1ac41c783b1049a07ac3a58783160e15dc992934b079e397495985af0f2222ac44a8e968b7b0934041885f0e9608642bb83490ce20e3c9c0824d03d619bc99283b10eee22448fe88410b7a0f3c188934b0d0e21f494545bda64a2e8442d8c2d0ac22fd21a4c85f0f060934041874b0f1216f41a486b103d62b4412681eb0afa1a0a391d0e5153e3db2341ce7f06ea0e2c54c4349849a08642be83b106920dd465943498afa15e42bb874b270241e40f583cf06220c041d7855d256616bc4b287930f2222b43d88349171619ac34143498bfa087440487230692448c64045bd8f06020c3a5885f0f1219c42de86b112822c1e12681eb0f062b462fb8e5d079d250642f824d010619c42de857d128116f62de82198f0609343a5878903d617dc2f88491092a074428a81ab09fe0ec410c45bd8e964e0412685770afa2fe46178b0f1856301c1d885bd186526be2a88e390a9525b662481451a1525ae3a88757197121f660285b917ed217e43e838f10bd22161c7891290fb217c338891290bf19c442f88850e6e21f2442c6710f06020c3a589af049a4e0444290910256217c27f8515178a1da4a23488581061d2c4d793810ce225ac442885f135e020c568896c95a72f4c2ce8c0295a30934527824d0be217dc0e884e30bb52b1639a85148433460410c4a8d80363bd2527c1e3033e3b124d7c671178a217c439824d0f060c6c358885f110a020c3a58191135e42446ac819f146312442fb49af849a020c3c1831b10be1ac43a58885131b064410c81830bb6137c2fb819f12db3aec28b496b92820e1c67a4941980e16745eb4931817602e41e148a5a5fa30aa0c8c24d0f063b140e881e303212216338885f245a2f1243ed2811789086610c819f0be121ce39b928090df0ee41db8783049a1d2c3c493c510c2006c9f8886f033e145c39a928109f521be2fb84911d7e13ea430c55d0bde17dc2e48dca90bf093404186710afa2f12429c3d7084d20fe27184eb1e251e3626288388e3b0a7c44782988ce34b2404145ad8cbe38c210cc51d092217ba041c21901064a842cd92f88ac316e42b04219849a1c7404182190e5e0d342d686712702166c9e08377107919c61a681eb07621bdc4298b03071a2f822d6c71d04320d3404183b10b59086638e80830ce21e3410c8bfd0b3620fa10cc3b1049a214c2cd81eb10be1d4410c83832805217e5188c0890a707ac42987510432217c73f8a8a90bf1bdc0f583772685214e9c38bea8f1b19c404188530b5b16b42cd885f06ee30143c68c088b5b2ff443785ad18e22e544308c748b5b1d5c1bb8be717d619a42d691fe90df2f746c18d8710c3087433487511669214e1d8871c8ce317f4126871d03d6020c3a68853270239fc43783b110c2166c5b48b3d14d20fe4338937290c3166c0f58e7f07062a344308c9090df09340f58e7f10de2c641c08a6690df09340f58e7f07620e0c63a8a8b10c31d4410c48538e3a020c42983830762166c42fcc8d0f1a3242429cb5d10a60e0c6388669076231d43a888f10b5b1a1c2d68b3490a7360c9f18c66907b169c62a471d907a1c741a68853010520f6041871d069a4ce240dc7511152433238ec71d0106206c41e485b90e6300a40dc81b10a7166c6f1483fa7862c1a41ec0830e3a4ce440dc83d1036166c3a686f70b4e0df46c9481b8e9a4e044c6859d06f631423ddc95310360edc3dd481b92a61b5440d483da4b61d342cd93810b4e33b240dc5c90e2e0edc9d147f18b36301238ec71d01061fc440d83890b364caa40dc389265d1fc6041871d0fe2166c6f047f1a66e2ed238ec0830f061d34a1f8bcd0e3a166c1ca87f0902f4b0492e47f19a36345468b878d8d6e19a4949471d979a1c742cd934c8e3b09345e693c50b361c743c6837d19191e362cd83b906fa24cc3c6874f0ea64b6464485c5076e157496e478d8cd2440a38ec59b1a2e4f8c62046878d6e3c4447846838d6e1c0a2d6c2c70d0d158627e9274832316b40d54083810606442b0872f270221522c4c5c512a515860418191069a15841d88589277609341d887f08b1336945f48c731b5236146d685fd0eba1adc341858f0b1224c2341c6b710b621bc45586830b16502a2d6c789092a) (q (ReplayFast.packedGroup 6 0x32ca719ce31196613ac22b8945128636ac6e04ded9bda38c63b293910bce4a026f6ccb1099e32cc4518c7f0eaa15943bb88990f621c1c1888daf079e3702296c22d24b9115e26785c9097e138c451879d2722253c6588c7f0e9e32cc65485630cea105c6f68899112220a44208457191613f40ae852c9c2f03ec1e74e07928a250c3378665194232a4700c6a51b6137f650385a918dd37ee025840a9beb0d441b24ded8eee4a3433a8ca912a632c247ec0f911f936be6d790b5196537ae6378de98b36322a6f1c1ed1b55378635286269b5f36bc6e0c39518911b6e36d8e449b7708b45714db5872a32ca6d7c1eb1b5b281c2cf8c8a9b570ed41d980d09b3f39ec3884bcd899a4d642e84bc5817602f437845978196033437840078d4a001c2cb8235153d2d8e03d8081093d2d4e8d58fdf16a64012568d231054117965b1854e8b2f001c2f285971225216e8f791d5087e400a394c4210dae4db2341c3270db21c5a2cbc6a50e920ce475192730f121c64312849308021ca415185968bcb1a9400387490bca08c442d45e5800e17944b489128bcb1d243528007178a2f3434191411b4236a412685e51fee00ac0928ad11b3d03a607480a0979b0ce45e64da98c0a0ffc3124bc58d4a001c3a48d3912c60ef44b4c1eb1cfd259e2cd85a712cd244e5e2896912253686352840726dd367e0508d7b035e06fc0fa46498c921d126c9c1eb035d2f364b287190172079c0778b7c8acf079c1e7406d979a159a003c6a5000e01b411d8a9e90c3101c4304d838a062d226c0c1c9035508a630382290c4d35fe36686d9058535e60df8b489aef06bc0d581071df135ce02581369adf070c0d34c058a763a4a5c8c50507d113ee71984fa87974594802826b22f901b65c883ca800f2e44003806d07952ace11f8ab280db1a943a489630f121cf4a12806d180a1fba692c383150d33d60e18ec4981f06bc0d581231a4930166028cf4859f0a9416749099212303c3f74d5987fe140428d4d3f8d9a1a5269bc76f2601349603e802a9a4301f403f83aa9a2f4cec15d44dd81021372688cd092306414c16591529a13342416382cd2095342682182c922953416329867115b50bf617e82be9a0319c49e34b7d8f122df40d54cf985fa0aea67bc0b9287130165688301067d2e4600386a50e921e245c887490d4a1e2460281e700de1fbc4ef8cf59212303e967827b059223fa602c7490e521e225c8c33324012dd610182c096c30dfc59dc38b174920be923816502aa3dd20e3c1c7021a05223f6c1c916911ca60d587a3035d13761ec802a85b3033c15d40078d4a1d2403d8b91000e137416c81eb0f1201a4955804504762e1c95985f70b06171c2e1939a89bb1a943a4812d0f121cec39e851b284a0d9c200823b01423ad459d42d9800e2d84352874905b20694394878885b31a943a48789103a161c0b58a7080d31a9454f40078e921a943c487390c4e2e443a486a50f122d8403481eb10e2001a034cb910e921a9460287890e762d844388007079a069428d840112c9001e16c88ff00ee01143c086f7103a221c1e78241014200a41008b7508f620bc7f987ed00aa0bdc9688ecd000e06cc536806909461372604c4c90aa930163528e9d008a2e445b086a50e921e243c08c0503d6221c1e78241170e00a410092b324863fca602c7490d4a1e245b085870eeb29c443787750fcd21f6199887c87cb0f942384bfd80b6073408892f702952fb60968be18a362f6e3a18364979b15bc9f54b91904a0ef25c7c0b9181d2e1e2728eb496d325e42d089a296cb0c3c37a4b63898e10920c0c1810352070408b45598aae15342ac4b5d94e23a425adcfd3233e10cc8d24b5388623faa5a5c6a50e922d1639e878896871cdc88a8e0e92cb1c644b287129567483453a8ab2967703b438c4b3787ae29d2546c6a505822a347464b07a82e2cda568c0bb01720f02559c12306c92a8e8ec914f23d12a7e8588626951b1a6436982ba950b048c0154a75869e0d44015486187fe2182518c7511db623c22f2c0c70bc9266e05d80bd0de926362e385f292cb12fc2774941897a13ba482cf790a4e3fba12ec30d04b921860968860912b29c43c4487d90be0b9a437c56b0ae23642430c8d906ce0d3c015485f860e0b0a341c6a50d05216e74d86269073269c4cd85b11315202e04d849c8acf159c6394809a6c61dda22ac4d508a91ff63b887448f4b1e941bd839115311e96626837f15650a261ca8c4e850f0a1c146828904ee3eb23c9cdfd14e60dec53a41098212042c3a2478f974e0e04542471b820e06aa341c7491d55179606283c08bbf2ee42dc8bb689f71d4c6e643cb86aa0e161c2924086ab48ec5c84353875a394a169c6a31d550b4694a925c8323020c2ba819084331adc93541918106155c0c8821905a60d4c2f282d086a709340418557032207ac2f882d30b8a17dc2728219228e1ff2169c24d0aae07ac2f881d10bee137c1d885da83d347f476441e38ad6217a0c8c0830aae09340c886a709ca4e042fb85ef0e5e078c0f48ec503420ab624e82ad08d2490a0f4c24d27021cbc0f181e909ca1a9c1db85c9107213ec0d0849c832306442ba80828547007c3c7419183222f1415180830aae09343c1831b05a64bac39a87370a2e14545278a3085a70a8c169819101060d4c5a5859b16c5) (ReplayFast.packedGroup 6 0x3abe03f807d1d5d3cf685a89b50762095484b914a97573cf47cd82cd1f7d23463b586091755056e891927f00fa3e040ad914f22a623444cc515380fa01fc1d5834d12ab25341ba892491a3030405f8955078205dc83c88d082b701f47c080810ed6454c4cc879b02b5454e03f8fc301023f9c7f8864f0d0218244e0514b8cd62712891d1232296197c4da514f818602fc2eb807d1f0202040ad8998a29742d43bc80c30182008486e86f504c644ae7f886331f61448e4de911b818202fc03f807d0ef242d488ac73724dd442e0ac8f8aa207375c03f8fc301023f9c7f8868113824c444db4e858d563a1286ac6ab0c49434620092251115433633787552161285e67d85a5142d42c69f0893c9bbb19bc7814a47a74a28e2474ca470b4a377222dc4a1093a0fac22d88e89a1f4f7c2d2859f1a1d375e03f8081001536f6076809e949736f4525859f1bad418e11682e691f319ac47c50538b4229ea825cc37035d36462d28d90a08711ac349503fa12e0952604cc090f3929de5ca838114ed40e61c68a8aa00707ac2f84fed89260aba046c19701193f4e2e68e789fa328e408f89f69ebb1b6447e42b98db21c4a159c2b305720912797cf0f0cb1082e18592a504b6082c92e4f0f86164362784c77f1d212eae36f864e8b77004c2dd4b0b869e49723efc6ad04763f5a32bc2310d5a0bb218bc2310d5a189a13ec4010a2909ae3b586df0ca106563318194843f087c32b8fa8843f087c138826b22a9087e8a2827d22d903a65858bab054a3082017c0df05e207f401782c704fa0c5c3ef821e807700ec0744f03a72615a49f04ef9a12215dc774c04b0a293b6e26581de91ab182446a4ed189ca1262366c6cd04413afe03f830911f93aee3b7865d134600aa74dcb31057a3a9c74682469cf70c2c12d4e5386120b0a728c4bb085138ce2f780f90be1018637880610de5066e0cd819722151f6e3398e26890b26d4483821d1249073e068802104b5035e71980d70a26073c0b541df861e1bc20b5c15902d205ac7ba41d3804610320e7c1d301ae38cc28985f7039e144c2fb85f1097a1d2c74d41cf8f061dfc90991911fe60f3a0b8c20f0575035e0b180d682b73fb42ca8fe681af05a4719909103a6035c2f98e631e9638cc09d8e5081af38cc84880d702e239ea06bd09124e238cc06b81691ead035e1e380d7033a177471990911ca606cc0ef87db066a05a424285e7039e056a242cf5f242612cc7ac83d50b2a1214230415b9eba056c7a541cfa122179c0e785170a06052a729cd3f1ca53ade16482f1062d3aae1078b309d370f3c3c484911cba3a6607d84f09d2f02e406684f09d2b10e48364e39802238e273ec02700221a8434f840c9cf705a47288ee91e99398e0e7814e9caf058c7284e53a0c6055c7a64e5183a641948954e4580ee01d481c4e39804e10321abc029004e0d5a719c1d3245e38c607983ce86af0d5c1ed4917a4a6176a182c6a306350826104830504b500fe48b803f017639da1a2c0f305fe0d126a8cd51038206a2703c03d026d33160a7814d017233126f6c6a51d4537a635482e69b5f04140a64d3f839a053a659c04d048d31be11a89a7a70649724d1c60b083e19522a7c7430e6e153a4d0c7810d420c6a3fdc6b70ff6421247cc4d507e6233638088f90c3122b60e180f103e11c161f9861888ff22a4456886d0f62233423f8704933f1cdc92e499d8cd20fd42b4861f240e4c824bfd1f90a2925f697886d10d2525d643388ac90bb217445691f490bb1af432d85fb10ba219c3d88619037a10b43804637a3ea18dc8c5495795420a624a2d24327fd0ade02684dc85630adc158824c926f083412f49178522080412d490d80ba016419c829e8bb3245449b890d122a24dc1b583831246245c2ec4937871e0dd41b5894b0bb216c44994915922a0dd4497483990721762496c4d92185245e2d88916923710cc8e3483986d620e42da85b312f92386955831a8f5f1ebc2bcc57912451ebe1c78383121914962d78a3086d70dac4d18383126d0dae1b5852512fe450c496897486d70dac02f805d00b601647b390d1087e4352292c36b0bb2017c02e80590a4e05747d8436b926e0db42ec894511c20324063805f00ba016c02c893718de246c14f829d216a085411a89a7133a1d741bd836b12ae1de493f83390ed2267c4d086f312fe17ec8c58f030a4a1eba637c375126d28ee35483330e2528be3a587450a1e0d9a4a2c37f126d0976325825c91ab1a7469f489f947628ba445c6ab1d2908a635682288fd30414922413d80a604f222bc2a71115094e31d8f2f0fd2094a1dfc331064203420a8c89f196605441ca83b1189105466d78151191625144a18de918de17cc2e585c90b3a167c62e8a0708ae0ecc1df80d11692024c46a4457913e115a6dac04b24ce04ca44fc1511b5e17dc2be8dea88bf1d9422f4151a16a054462e84e709be25144a18dab08af36d4624415182a22a54719415188ae11ec4a2894318fe227c2758ded0db61b542e58ca90852105c85a8c7f1b5e32cc70391d9226e38c40e390f102ae05444828879213d38c68ec911b191605e42ca91cc913f37b43598cb118fe115c23d84cf09e2227c05d8cb30dde38c42be8e338b4e31ba718ccb10d66227c659876b2501227e33a87011e1e1d5444f4ded9c6632c46f68e310cea))) (q (ReplayFast.packedGroup 6 0x7644ea41138226061a0a3c21f04da051c32b821f04da051c7ce426d843e09fc142826d1f59195e1398f988c2f419472b8f4e8baf10e42168fe28b1f110c8e745438d3a1e0418d45278f023a42290c5a90b5634f2259c4ff1a89118619c82a0862f04b47044087862e1184043867513290c5e230831700f601f42cf84b30356233a259c675010d11fe355847e88c30c5c2308016890b01ec03f86a9209d11d603d807f209d005e00b807b0046003c010848508ea303c463859d0b3212ca23ac91908ea1664843891c896722fc84388c8890b16942cf90a5210e263a230c08706b2118223fc40116c50c5e18b8461010d11d648c859d122111861c7890e862f0c5c05f80b503ea07bc704812d08ea421c2304475862e021c23a8395010e2564334895a88eb02fc05a831703de3824096874d1d5e118406080bf0d56494c1e0446192ce25cc2ce8960870b1a9c69c43179d5e021c12a8411212e22f418b88e50cee26c218bd051010f021c4cc8087062e16644d24087810e008c00f800f004249fc87b4317810e030c01183171d62108a18bc94d018202fc4cc90b312be11841dd4087810e0e1418b44119d5e22ec12a43f98e6e1d0432743859d5e030405f82a711760eea19fc07b00fe41ba18bd11b12a9073e21f91be810f021c05f80c1039e0a2e85a83c2839f073c93f8000839f02fc060807f00fa0ec49c1926e828f09e41458285227d021e043828d11e904f6355903c820725441528992820318d47f84087810e0fe408086010186030405f8017016a040c18b81cf0965040e09e81030c02375c06180c1017e01fc010807d076212cc93788eb0e6e0ce4973413d8c02375c06180c1017e005c05a813d04aa425c18b81cf2226194c3b586f0827b180406180c1017e005c05a8103117a0c5c0e791130ece40ea081c0c1016a0d0c19f9405046a49fc81d410182020a9c06081031d5e02fc1e184750207021c1fc8101027a051c03f807d04aa0aa4081413d818202d4007807f004201f41a0833f0d4a000475783ab04821d043134101810e0fe40a3807f00fa104408080010762040e09e83aa8203104404388bd07f2051c6eb80c301820e143bc876502061bd408091028823021c356807b00fe11fa0a3c07b00fe1044356814708ff08c41754411816a003c73b829508223abc1534411818202d420883430d4a189c3998779207510461888dd700fe01f4154833904aa0eac3a093830c4e27044e389bd138a1aac36091f508fe25c21fcc0871bae030c06080bf00fe01f41fc85210822051c24283b124de2d941a387371bda1de44e2894d1382271c4de91f50ec217fc79688a91112163c4cc44858a423abc06080bf078611d685a903a8823021c1fc852108223abc293848508e9104603d807f0821121600780210482121485a89068a4f0fe4060802104c60a7a290c0c1017e01ec1dd82a70cae000223ac3f9018202fc03f807d24de04f6080873702790fe60438dd70e92030c06080bf00fe008403e860108ea12cc12d83f9054e1484937873725e64b9a290c2a7076242d44af44b3818202fc03f807d2226077c3b5926e88eb030405f83c707860eec75790b508e9121603d807f09072eac2418f3b058e3cfa241c2c905963e7223acffb129911867578ffa820303040438dd701861bd40108263225618d408044118d5a0ba21fcc07b00fe4282043c17d010d0aa61d8832b04a90a9e06080bf04aa0eea0efc737256d05f605a888c82b7404430b9018828f02d47364087810e056c0818147020218d409ec7791379040606080c3017e01fc03e817d0dea040409e417d8182008413180811f6601f403f80bf02763ef431889b702021a6a0a3c0c10042098c040807f028e05f47d9813b1f7a18c44d589b71cce19ac4dd41b99dda3da20a3c14702fb18d485a89bc828f03040108263028e39a47b3414781820084131878b028e1e6c7dc414780fa3df40dc80811f660f542568023001e149c2ca85c110960cd4230843108f610347d741038182008413180bf003e040c3b2876d137a052c4c486350c623d9c7de85270f2a3ee2081c737020504f606180c1010201fc869413b9f561a047de4087818202fc03f807d1e7a445479e80c1017e01fc03e80870c9e04063a0926e810f3cf409e8087020204ec0ad80c3018202fc040800f00fe008472581df0d46040c3a18555028e0f12081c0c1017e01fc081413d810e040409d8f3d02b6030405f800f004204f43a185551c0a0f1484b81479d5e49fc24282471312149c7d3413d80fe3cf406080bf020701f493741018202021e0818f3d02b6030c05f8023001e175c2ed80870ede05f409e85e7081e462209ec9b5028e04f20bec4ff0aee1542081cf3d018602fc011800f0206150c29c85d7010e26d40a392bf0279051e843914a827b25ec4da815b0046003c208897107f210ec7ef4103818602fc2ed41019cd218bc0ad808100f6008c007807d1ec63ce47bb8f710b2a12cc0dd83d50206118441888331dfe3b5c20c81010a4210c47a58f751eda144c207410381023dc403d8f390046003c23d8483081a3db2043c0c3017e175c75885da810b06e408183d5095a149c2ca814710ee11d440f89c9066a42b40be8461054e0aa4042808702793cf606080bf216a3e044928eaf1e7a0eea7c0d0b5129a42d41b88f3d12bd) (q (ReplayFast.packedGroup 6 0x2b407f84ad02ae21bc81141a791523c120abc05500ea06ec35c8ed7078a0e6485640ab81c2007c00c848901ba0344069805720260154086900d00ea044408780ad01fe009c0128e611cbe1e2c3cb879b0e8a408c0dd895f203a12bc3df85950d721f243ff8ed7109220d485685c10732147c05582c3202a01dc31786ef07761bdc1e39279063a405a055c67f0c12119c05583d52035038600f80dd00ae404c139902481bf1e5c93740dd80ae404c17a8057202603740ab901503fe128c086900d00ea02b406f901b098e132481190270376220c319902481bf037c80f801104f1037e06e8157202a128c05e80572026043480680ad003e12ec3eb84bd2036409c811863b037601da06ec057021a122407082ef203e069c79b80df01ba405c80783cd11f6256c81041a7a01a038480f84b9203a12f481185950976409c0ad81a70ca6056c807901301c2407c25d901b0c76075c51f42f59006405c13a884b1e6d055e086900d02ae06ec0d99023201e131c25e88bf2035055e0088157098212e480d901f04f302f417a4157821a403403a80ad0946015c80980550d723b5c3e4883502ae02f407f8011004a407413c82c3073242b481184c7097a406c80f82f5887223d213cd01d204e128c03a80ad00aa1f2441a87c7109a19fc74682790b2a408c26384bd2036407c31d83d50d92135423142798946009c008846708ca0f4c23d840d2031055e25180ff004a132426584c52036408c80e8595215a0f540ab4273891209cc13c901711923cda177c019003e122406980e101a212fc80f4249821e043401384b7095612d4811901f2036498459740578222043c0128e611cbe098c02b901b02eb1914326874480af0444087802504c6096c086900d015a015a0abc46701c70e6446740579cbe3984058805711ca3cda02bd027096a015c20a826500ea056c409900f202e40940d983c901c61f1c3d583ee815b00947308e5f05de02b40ab902704c605d4805810f022202c20bac67d0fd5055e17a90170d66055c05682ef004a1224131825b10263cdc81282f908a2407a0abc0ad05de007c012848904b63bdc813902505ea405c2468293203e114479b40b18c861922056c2ef004e004400c801f004a122480982fb05e60bdc8139017202a092480f89611e5623248078f3712ce383c05682bd02ea1bbc058811102ad02c67308e5f0c8e10e480d40ada0260bdc80a89670752009c00f80190022383c4b082fb204e00947308e5f0d1e02b4811817b0a0e4c0c2a48116815b404c17b901505f6409c348901d0cfe259c1d4900d07320bcc80b801f12c20064795900f0492407c05880ad01fe009c2f08595215a1f6441a884f08ce16fc1ea851f1a96406a4b3d01305e6405c244801f05de258400c80d105ee40540128b3106620eea4b0d01305f6409c264901b0032092416b901e84930bec8138489097e09224afc68d1d99256e0ad816d1e6d204e149865281cb147c0a740e181c20394409495984060b5415e495182b2402a4a6c20f05851226244900f02b6070443b8f3689130564244490f819a02e4279490181c6037c409d00f02b63cda1f7c2f507dd1fae0ae8f368913073480543ef8df60c72128c05f010e034477a82ef06160c0480a9013202e07fc487825101be1fac409845107de407c3408489203923f673b8f368157132405542f9810e0be480a82ef091a406c47e843f1e6d23f6149820885f30bc417c9017204e03ec25f8e7281ef03dc480488d861a1324377467d82b60564807415b911a40940ad867d203e021c02c8851861e070c47e467d82b6409404380f100b222a480d84c91e520c3c0adcaa5204a40640ad84472041056e813894d20324094809863324b209940d8901102b6442422187eb203e21442f6867d0ee648824a6d019204a1bdc37c901f088e40842f68afd1299247600a9230911b409448e888d20352536218901a923b016407881c3010e0c2c06884bb203e2a942219018923303c402c8938922300546a5490f810e18d4319901b16fe409a483c5db204523d69188f3691cb10fc812415782ae402a0bdc1d102f5233e33f82c29193016407980d084930bcc17b901704924052463c3db1dd522fe454901e91770e641e2488d954a2232454c439085a3cdc5529018911b10c480c407780ee468a401c27320490b5e21b9024800b1bec319827305e607e403b8075000a405480682d704a20ea418382c50fd60afc409867f0d9107e6179805511061f1c40181f903fe213416290150d923b84598867f074a4fc2244c4c100be1bec319827305e63bd480a81ff137e0b5c3f582c710264044364867f08e6122480c844b111e3cda43bc15d201521be0e6814f029214e40089021086a10f480f92151e6d212e3e18269202120ce04386f90df6407c80b830109191f063e08554812302440d748318d4e23b240fc0d10db639e425e87148f2b1e547ef843923891e5621684331ff91bd62ba886e8cef012409946698cd2390c0ae8e8a8cd305a40ac8e3c8caf1aa419790628a6714ec299874485030a041304285850a3e440ae90c4850b05b47ff428386fa329a140d24f054109fe3258f2284db05a40ae90bc84bb132412e864b005202aa10fc21f228a0a347cc421f85020a0c7dd41dd83920eaa0edc7410d1e49ba0c3c18703ba076c4e641879552) (ReplayFast.packedGroup 6 0x25d40de41d78d7a075a2b5c5710ad6158c6b846498a26192237bc5ef27f617c2082c551020a26ba369c077052d1b2e0e483c28d9321cc92e44718afa1df21afc6a112c501d634f807484d3087442c880706be186a10fc611005901ae10f826880c3132c0e881ab00fa1c94030939b00d61e1c03086c9061e07443cd81ab0e4a06bc03e84710d96495c70b849c8d971d243a587870e9a157432484a088e301ac0d781ab0e961e1c3a681070f36074418784cb16920ea4725933d08e101ae03086c9061e07443cd81ab0e4a06bc08387a300fa132c1e283a70bb64ac407e89630ede01ac3a285311c2e17da030c725035606bc02f805d0f461e6c0e8830f0996467407e83cf0d8601843b785da81fb1e6c26587c507de2d92035d27b00d600f4384870b01f91b267fa8e4e8d871c2c3c446b98ed61724346c6e90f391a1602f8b368cfb3f742408fda8b8340ac87145498a92170455d464980964cf420746439d26108a012c013004a04ca31dc30b1cb1178605d93a68b830fc479a45bf8252048c93d45ad8096337a2a4c3f51e69151e07580a28a7f1adca2d45398356010c0d444d7854a4ca2262c10b25ed130625d854c896f1a1482d839c896b0c8c11d81a68963041c0c441db820e076a257c0eb0086027a256ce93084d12ae33184aa843f09dc10f44ab8cd62baa244c65f0cce2bb2233d2ad08ce19bc3328e1a88cf4ab42338e2684d3087c13a82691f5111ee39387312405119e30a92ad0b5905ee0bd866f27c1119601482bb05820c2492a44638d5220c220cc0250022091220ac3230c510fbe3c08ec287ab1aa4199871887931b4c72343998c521d041b342f78806146a17ac2f705ea228c96c431d8c16107c32742f585ea0bde3ab875119210bd617a82f70eae321217cc6af05d90bde37486eb0eae0e5496c85c5152a24d44998c6718820ed41d8902910790bd63a9875719110bbe013801502610b5e5c58b7309ae2d02165c08109863c92070c0e120aa4114163904c850b298408d8c2e84f309e483881651ee509e60aa815d1eb509ce2d88dd084e336cc2da8dd484a337646db8df88493072c5a441ff83fe431c0ae8f9283ff05a40ac8f7683f71d2446241f98f2a11147f541db837e06220ebc65b0bf623320b5c16b050906ee27f827c83670d440918eac834f1ab4315418f8b0a145a0bfc32b079d05ee337861e82cf08e4097836682b7291c2d48d9082af1a84357824c82234efc9ea410d8d5e202a07fc6ad04623f5a07bc82f02c205b40b340e5861e3ca2071c595031d0386070918505964552070c2cd0592453206fc1c91add0376181870d0685015602a92cc815f480c27840ad879a43ba055c3010681015e02f80d100461092002c0571e6e0014244814910ed015e02b867d201501de185826280eb180c3154057800a12240a440558d460bb2004c2ff04c500160048f3702b6403c0028950801321dc002c057000a0c3c813400580ae00141809016800b015c002830b2025001602b80bb00220014132827111f9001648080ab00ae033c086900d00ea02b40138005204612dc0048f3700aa406c712890100ee0c1c80a4055920218ec0fd901105ae1b0c80f400981560154086900d00ea02b49658eff0f8e4b1424480af203618ec883800901ca1062057c057019e122467390250a7a114c8104005804e001425584b5203e044480d40058156240400290248157015c06780bb021a403400c801f015e06ec0d99023201e393c0ad8f2b0616409c79b9017202609c4055901b087a408429c8e6281571224128902480af0434806802701ba038c80d8057037622848114057803e006424480dd01a2037c8078f050156409c07b90170dfa12ac07080d300ae404c086900d00ea03fc0fc40df8156409c12480de8223151c59740ff81c6406c06e80271c49037e086900d03660374071901b004e389402b901300aa04348068075015a007c00c848901ba034406987c7109a038c80d80df203a02ac81380271d9a19fc36488332049038e06f901d0156409c070801f0032122406e80d101a6015c8098055021a403403a80ad01fe009c31d84b5034e403c0d986b90f8e21bc29f88831dae21348118ecd001219fc20c86cb0b721e2c45d817e81bf02ac81380e1003e006424480dd01a2034c02b901300aa04348068075015a03fc01284b101be1e2c088901b0c76069c80781b30d721f1c43780771dae21348119015215a038c365411181ba009c21180df0f1602ac81384b1003e006424480dd01a2034c02b901300aa04348068075021e02b428f9261204606ec2ca86b91092170206fc0ab204e12c400f80190912037406880d300ae404c02a810d201a01d408780ad01fe075c80d80df24c20f14811839903762cac85640df8156409c258801f0032122406e80d101a6015c809810d201a02b407f8157120d02ae244810d0222043c7308e5f015607fc06f81db0e89037e05580dd04e61bcc37b8e5f1cc21224086810f022207fc06f901d01c2007c00c80d101a6403405680ff078a0f0c1cc83c724f2405c18e8801139242b4811854902f509ce72f8e6109120434087811103fe037c80e80ab0c8e075c80d40df8d1a1a4406f874483ff02ac06e8111021e009c7308e5f16ca191c80d81d71d9a40720ebc01f0032122406e80d101a6015c809810d201a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc873837f223226e249fd27f18de269449f49ad888a3dba4d4c05f00b626a44d684170d6a43ca4dcc05f00b601644c785ed0e4526de73f828a921b243414549b5825a146a4d8c6b510f526ae3a1851a924f04b428e42f981360be2145c92705160e541bd894a934b105c49d805f00b6016400e800d081e24ac1fa8fd902ba43824d1c57d228617624ccc93b127a250a145c0c7018a0a2a4cac05f00b601647b28433217d264e0ce8f38931f016c02c898984da3db44bec1591f1125763548e90924f249c4ae497b8b0a05aa493c383124d257606380c512ba25ec3b283c292f71de44ae49738d6a1c024b8c04b2831259e3aa8757125d246e48d86670ce6387248dcaef0cbe2bca2ebc5d72002246c8e84961a2d209d47e5495f85be4a424adc7410e6e1cf43a1865528760fe24a8c7430a2d24d63498699061205c2499c307100524861ea87da8baf46b42eb8fee923f1aac2009226922f02f405048498e921e0c6a393028a231d2c0848511085d15463b688490aa1242630382010c4d015602a82e48df31be437f91b6920f19ac67449059bbe388c3358e34920303c41e747db8fb619bc951867b15d91f6e95787db15f523f6207840b11f71aac7eb48f591ea1684a2948f59baa166c6c5458f8862163a159c6f7056523963e18b85079d233e8e491d7085a47921e0c0bf1d5e0f02385c7550e1523368fc851a872723346528a9107263112466c8cd15de0de469548cd87020df455548c5918a23344fc8381143923361bc8393141523164e589d906fa2732416c73f1059170681585c1205e121c87a41c58bee07142f748bf920a401a45dc22d06d122a658081ae822707241d38112914b452482082c922a11f2e9bf8e028cc319843e593289143472c8c78681238522569bd85a927612236446855b0ada3202446cc650aca31ca441d19720be0b248d946fba3ce1bec8d8487d964e0dd4587487781f613ca439cde3079d212e2728719093a03b4425486f8e86140428192c119c9213e0138f1c909b1cdc3a086509097127492684988e0b197c2fd870490931db41eb87eb0849074e00781d2908b19bc555483d943a167c68c48358b3e27e2110c6e3044120ce9d689e89063485c27f921d0a2920be7e8811d02362fa2416c11724f520ae50b85a90b42286a409c4e50e31202e71c851a900f03c40fc48038e6e1cbc39e874312991ffe9a28c1a8fd71734783420f8e821cdc39e8743041e4b3472986508e171d5c3a88c828acf1824385448986be159a0dec65b03790bce331848885570bcc15545d7886e175a259c74b0965036606c8eb68fb31a744be41918c2a0642041c61501051e8639587a085eb177417a431d8ede0c723ebc64b1119037607d80dc8f93480448443458f363b6a149c29306891f1e3538ed084d7182413543058f020c123dfc3331bd11e363b789a2887b1dcc21e44af834a12ba0edc19f03b51bde34f8e6a8d9b1db47e9427b8d3a1b32039c0731c89040e27f8ef880fb1e040e180f9061e1e3495586f7010e3c9c03e8ebd0efe485c79985950f06277c785807b0f0a3afc174827b02063bea077c0ef1fd91e563bf91da85f71aa443e405380a648fa129c2fb04a50b461a682d08ac31d6c2b044fb937236c221ec75109f50d262ba8348886b19bc9ad42af87ae0f8428d40eb81d60aba217c049250d02461d480b901761fb468b8107012107e60fc8795087a10d42178fdc83f307e43df844908823fa23dfd1bb089e3f620fcc1f923791e8639987410e7212b23cbc12b024a49ea3c5c63b12a51c9e26787068e1b20ac8f9457b8d524a422b3c45f049913d619b856687cf080c72943158d7a13d20bbc6012226193c186833a82870c543938c2b02863ac45fa4143828630b439390b51855050e3938c2b24fe1e2c28f814302ee30a43768c211dc61af4331841723b90cee26586f0828715ec0bb8c29067630b438687970aae0f9c61588f111321ec438383110f422f042db81428e1b05dc1f3870c8f430f9c9548c2a87cf1e5c2be83e717c91e5e3df8bc12006050a386d1eb185515ee26783e717ca17bc2f9857d18561c340a1445f8d5e258a0a1c9f50b3e300a09fc143027e1e8219dc7c7123e24843938c2b0afa117c5f2833b0b4e2f4c2ae83b517420dec5e0433b8f8e1c9c615857b17ea4e44359857d17ca1f243cb833a8f931f1c3938c2b0afa2f9422f891f124239c49d947978e8e1dfc0bb8c290d7230843af84170cc61e7c60c85fb07ea1e5c76586188f8f247c4908e330be217bc5d086f727220e0c61546f7897e0392148c6f70a2905de56981770e4e30aa0bbc29109ca1a9c3df8bc1256605dc18d47bf86f62e82393c38317411c360f58a4083171d2c508417793ea1e0c0c58bad02ee300a19dc5a717a50a4614884e517a620b40e8874b0e1a0cec14884e3122d0cee3a5833b0522179c275870d09fe3be4918889486771c9c2ba8c2a85231c3438887270e1a247c49084cb03a21c6491e927906760a42393ceb124fe2fd43be857d17ca13e42f385570e1a16bc610875f082e4a2442288670b4e2f4c3888c210bce1c3448f89210d661e5c60c87270e32172c36d80ed05591e5e2fd865f0c791c9e9a484cb1b3d1c363538ad283f307e48e74291914a2abc5408393178100fe148803e8e171b7c110869b0d462be20dec5fb2616) (ReplayFast.packedGroup 6 0x20b6006882c90930034424442f801a10ba437c00d10dd1e5e006879690a30034428494b801a3b4a4a3c00d2729087e006821e882b003420a44b5801a12d2165c00d0595131600684c492870034738493f801a49ea49dc00d260916fe00685be879300341e44805801a2012463c00d118d0ade00682b681cb0034072481f801a207a191c00d064524e60068e00925f00344bf492d801a3aea495c00d1eb924a60068ebe877f00341df4923801a36aa36dc00d0db5137600684dc922b00345594353801a0d4a3ddc00d0f7523de0068a7490c30034430455d801a157241fc00d107d23ce006939a91df00349604795801a1e52470c00d22bd237e0068e8491b7003449c48d7801a3c4a469c00d1e5512a600684a8918300346e541b5801a06d2045c00d011522e60068e4e873700341cd48b7801a49e2459c00d241922a6006920e81a30034068402b801a00aa44dc00d23f121ce00691fa90731aa427d4817a21e0fbc04147b381320baa22fc45f06be06423d7c74d07dd12de15284b68d7700340668e971ce119f635792528c23003446092b309be36aa2ecc6a724a515e63bf895c89b71dfc4d244d18efe0fb63a3920286e71abc04d82ea86d708b4195836905424b8c1e742ab801a36ac19b88728517182436f869a837f1d2423c41538e960fba0a0c00d0c2103260068816818f1b7c4a740c59af206ba05bc6ab094102ce0df819f03dd02b61fd851480bf0ea43ee405d84063a6a02dc15305550166006812915090076577838f14f9006e7c4816302b23d5471f8f6c803319f47a0400d803600344d3800d00ba016414e88d2801b085400d800d0032016c758892f003a0dfc4c288df24fe31bc4c189810c6e42d44c5405b8032006c06280b728421de44fa873700b60d9200cc00d122a006c75891432841003600d877d0032003400d80c5016e15f44fa805f1d4e016e096805a80bf003400d857d003227d495580c5016e017c0968bed06ca3a445808eef0359017e06280b700b707c40a04019801a006c4d1836a801b003428f801b0afe48b41f6400d801a1de400d400d8036016c28f828b0192031c06280b70032003439b87330eca1d9c1b2813311c2236c0f5919505be4aec4de89b72856099447786f300be02b449f84f106da27240c889a880b7147c02d8059003200342ec813709a222dc87780f700361d1c95585ed01660dca268c01b05164aac006831b03d616dc6bb911f1dbd0fde219917087db20e400d41958bfe06521b5c77d0035085e7bc8169219102b602e805b015a05a40ae90b8833b05647bd40ad80ba016c02c8f6702b23e1a027d10b1edd006e145804f255602dc056874b003607ac3c487af025a2fb4454836883373b7c0d7401b91e60324145801b067221dc05683cd0283016c02c816b21de144c02f40ad91e60a2c02d8059015a161c098c3cd02d502ce8ca8788815b013c056828b03d623cc00d83392556006400690ef233a04dc3c49195131e032405b83831256017c1fa84f113aa24ea056c04f0516016c02c80ad0af2066c0968b690b0607ac0b5405f931e017c02c90c3135a10b4222910a815b15e4027828b255602b44bc8b6903d63a448ca898f07e20fd44b789d5136502b602788f30516006c19c80c91e3204b443b89c0809f23cc145801b0672032402d80590032003402780ad0282270c0598131026605ac2bb836b10ee24b20a0c01b051602b402788f30672032402d8059003200340598133026205ac2bb887707060502098c04f0032003405680b302664aac06280b700be01640f885771d063a4488e8864816702dc02d805906ca03dc87780b3137502b600680190262066a027c28b11e6003400c804f026202b20cdc8f3015a0a2a027c8f30516013c056416f8336067483f413f82ba05647ca404f91ae259c00c800d0266006c14580b711e60cac04e833906220e0c45c892f128e1594027805b00b205bc0b48992809f4aac7488383125e1594479828b00360ce44a3832b11ee22cc4b38311009e19d49908893113221643d887070e06135426d84d1125227244ea8943133224ec4e286bb07da0fdc10b813e82df0464990892311361ecc0b7492380be016c33a932111321ec438384cf087226b428990ec91af00640068133051623cc4c3894b12460f34955828b1d220514479801b0672032405b805b00b205ac28989b9135a265427885e7091605a40ff8f710b16265a00dc01b11ad25de11d86ad153d23be4a388ef046a25da4fad2ab224e4a424ead2ab222d272695589c78d423a42479c01b26aa235e46b88f2935b017c02d805924221c8c4d690ea938b0e0c4b3893b02f62cd41f989430d4224a246bc38311ad27061b592ab00b6016413c84d909a6270c0c5896e9247031405b805b00b2176409681f112f505060a090c2921b07c41e748db8516006400685b702650dce02f80592252426c84c84331eb5006e02e8059050e099495580c7016e017402c800d00360dcc74888db00d50dce486892306e6252a4d5c9ab06cd26fe09689ab19c92546096895119c926f614592ab018e02dc006801b1d220f3c46dc2df11b60d024ddc05f00b64782486c381121926963538e90921b0e5c4a548e382660d9a46dc7210489007695587471d622434508801d2556357200ec37f11be158c46d911900b60074006840d11c6)) (q (ReplayFast.packedGroup 6 0xa9447f872081df30b41688773010e24e400380ef067215bc4098a2086af16a49d740ef8cf603bc168940520ee1a941ab822b0572357c3988e9085730d8c15c825a86af0b44352808712721dcc0039077280a0e14077804d0c021d245bd82410a82189c100884b16e6204c56d86d71dca1e22077cc2d05a21a943a4896305a2501483b8773010e24e40038573046a0ce420980ef113e1dbca029077009a1d24409840b0f1a0d5c01f87c88ae70b44300876f1782501483b804d0ee6021c49c80070ade15cc20592a50f1915ce35283fd1d9a212a2b7c08705a224e43b98007113d15a6572859915b915061bb9052870b16a44e542d187260e14168876b010e13ec36a89530a821a9c559830b0ade15a43c587bb049a19bc4a4456f810e13ec353866f0cf62b2a2b4c08706721c5c0da8e7e85a30b441c9c66f1bb10a0e1418d2c85a30b441c4c66f185a1dcc1c483931ba50e266788c45071237445ce42d18cde32fc6d98d8b1cfe0ce40e18b37078a0b4451f43858ae619bc33a83850ad215bc6cb85891b1115060438838870b19d43378dd5070a1d342b9866f0efe1dbc3b980870d9a13ec36a89530b121a9c2e7854108121ffc2c38dab108a251c38b894101ea02ec5a983bb069a05d414f4dab810e22dc38b88971cfe362a422c37d10891ffe6d58c6a870b0e1433787fe870b15cc04384fb0b120e122b9c66f0cea15cc6ea481b986e0a822b9c81b0ae619bc3b98c2d07270e4c6e8c74d045a36ec32b820f24b915ce40d866f1ba215ca6e9c3772711374661687ff8cea1ffa678c67b1521206e40d866f0706329a40dcdb31b1619bc40d8087150132fe1c18dde9037376440d8e7f0672070c59cc3c5166f02ec12c871c903737646ef8b371672374c6e88cbf23ee0df440785a7103633c265fc395197d377e1ca8c449bb319d46eac38319452cde1be8b369ba70df46944dd186fa168468e4dcb86fa34b26d9c66f25a536c663585a9140536ae2cd8c869b2324fc3284d8b872e0e0c3378a909767168c5d94d7d817a0d0a5a3d465168d35466a880d086070c0c14f4d7987fa43526b8c109026535be0228049035d357e300911307ae353a6a8c94709d6104a6a3c40121a935162e285f29a831d24355925299d308d46744d3d8a0249a2568c34315a1349e19585b69a2f345c6c785a31a81345e2d08d5e956b08dc112802a873717c41cd85f693a32ad42d589d099fb169c4e74ce9810e18a41cc8ce78c0a181c5554ce1819602e41a04acf95ce168456749cd8b52273266bcbc51c252bf60f785f28c5b0044203862d0e7336a43a480870c4a1cfc39c873315f9148633285208c4f1a948b38e3b0c4d32169be82e88c5b021c3168627080e0c8a641cb8121f218b213ec4011d8e09f2633c6a525212dde5bb87c3082530b6443808707ab28ec42883d4985729c439048178f06205a614c7831349289e2d38a26984319946934c1996e61a9c2728e6f1095303e33792e0980700a400a824497eb00646b24a339afa167c5194be5802202825e9c4ff0aa91f2e3e58dd297831b5c210864e975b226c3a24bab810e22dc15c80d0803b1dcc1cb801c974349941268114970b00f428d4b3f8e2e2cfc05887870e312aae0978aaa95972aec2d38aca8a831cfc2a0864e96ff166c2d08cd696e71a9c9cb4b69824e24fa595c10316552d967748516908b19ec4224b378cde33f2595c40d1d052c9e38b882105352bf6217851a95db176c2f94ad3836239fa559c6510ca6182c6704aaf820e0632555c127005528f62d4859b14792a7e2c1894a899313240724a859a523b246964a819d4e0d3492e8223046636ec3a68783098a2a0449d85bf0c12049c51f4a81898a3512036d3f506ee01b253ec751129616dc2ab83110eee1c9e51888990b5e1ec439392b294eb141449d4a4783da290619b83ce83d307a44484a3f869a497411992651d4e286e0838132942f226c05649f58f063a424eac86f0a2d272619c8ea30e2e1a9c44b49c7838629bc0f8481b8d4e139440d48138d4e204a148c4ff052127162bb8e82852342442bb82908a7307ac2db8887257607440e492b3273a06ac29c8eb4938304b44e049c3813606aa4e0c9830a2d26f634382c70a7d252e0f590791296400a4ddc781138d1b8e3c086208dc31b8437180d08ba7174c4a947d1867a1f424dcc1890962202a4d1c04d113525be4b792648af71dfc2bd49718e961dfc09687af12ba1e2412686a712e2161427f851b1c72268a4dbc337064a03422c6c85710d2516a295c4ff127513f627e858d0a55045e08b82f70055174e0e885d3077526ce28d89ab0a06140411c8227005526b60ae81551ec107060e0814e83df02f406681ee8b9b173406845c182821a6a00cc5c102ba00644d4cf4508fa121c7a1468d854e248a0d6c76d0b9a1a32062c0c50359268e3f6941a92e3145c28e85030a0210344b8804701892666802815d2201265e3f681aa932b1ae4155499388d221da4c7c57d245925c64b8840c8397072c777498b839a15524c3c29d1c920a62020c29d053201047244985930a15542c24985838e35424c1c12d17b52606552904a8d7702fc06580cd0392070c35d8943092a06aa4bfc1c9241125e6012836692df062425884191d51259e36689228f77254c2e587ba8a2303b4051400d801a1442466c00d1199) (q (ReplayFast.packedGroup 6 0x2b361da834516dd255e4a4925d06ca08cc4ab4acb8456199255ecc0d0b422f8a55acda3169a47dc6684aaf86860a0254ecab50c51212609689bf0a3608fc4244a6f83a24aea375c6b9129e1bac4a14a6b83d616dc4cb832b066e009c00a86b101423a442c981aa94ab0e0c52a4137820e04da52dcd6f05bb0b7476e4a55872e2a5a509c14d1b5e140c28b42e78e9a08b41958dbb0a5a083c17349e59412296c4f291f71425293625e84bf129d290e47b80c88adb15942b68d7484fb1aac13e4a3798b216ac5014a359ace16ac52a4a29897a12fc8574a27944e28dc2d28d8e944f16842d48a4c9443338c4514a01897e1bc24fcc7430e6e436442649f18b9e332a4adc72f12b50a06140829e91e71b344b380b903ce23ca484c37d16aa34723aac75727511d4e3a9875484e309c42d98dbe81fb03f438b44b792120df425b48399072288a4ebcaab1d4d25be571834d12dd238e19c82a1053e0c2c92741398052009c00a824511c5044e08981c902720d924e8c383072a30f42d38c3a92f325e462b85a718d1265e4a38233044601624bcc5a30b4231424b8c1cd03a215524b2c505135d255e262810492931d0c1a889ae928f49741b4812911ed25060e881cd0a9924e61b18652923f02e41e2405991ee01641b2483986fa148629085a5107124269bc85a9271523fe1ca8383105727e42d48c3c86af20ac1be835718d216944fe48fd87060e544fc467b8cf62cca365c34d15c61b2c932467b997a47dc67f4677a4ba0d9420c86768ccb0d3c4bc462da81a21ca290c9fb0b46280225bc4b718a216ac4fe44b78b52169c4fd407d93a216a467e400d80fa003433a8665070632aa168c34b096d01f600688fd0a421dcc168800700fa23f4006852105a219943378435193e35942d18c0f12d2242203ec8fd001a148416886650cde1dcc3538007086a327c4848e7f06723a8c03e8e908a4314844bb84348a43195c116832f12ad0b4616885210cca19ec47e800d010e23fc3528da90c5a029447b891e8eab1d543ab8c7c923f2dac7488a6b13ae2af464180890fdd23fe332866f001a0e0c64f473995560d9a168c52111fa0b443538401123e4ee4093873885a31484332866f001a327c16888fe8a43199400689390a42289c51a4939913e1a9c47e800d1e123062495cc8505cd2426337800d11ff0df461040078e921a94929800691fb1994006838f07062e7a425c76b0d721d14211895a909308ac44d47f1825a35644a885170a0622ca3efc34d1cfe4974753878d83b649922a0c3830a8115ce2b98a290b3a290a2b9c5ab0b3e354a2a0c3951895084e12b8213106e15cc15f4389971e17ca077c6011a8d00360068675071203bc33d85410db20e0c54b46d9810e33a474f8b6b0daf0ffc1a78aaa8a8319d4006839387060e3c5d14389801a0e4a1aac5c705210036006838901fe1f7c2a083548a571d2c2954389871200320e7c1cf23123f642218fe88adf041c7624541985a003206ecde70b623722006c67b01de15bca02878d001a037411a82b9872a349206ec355010e1a946d49077080e24e4a0282b90a821b5c1de8b430f061b643a59141113602c43f880b90e3a037439280e50be51fc60438d50857341dc20386a51b52021c49c86010ede13fc42483bc801b03bc3c6856f0cf600343528da9280a41dc043823504563a4415c8aab0e6242446af400da80a03bc3a586a512c62dd4043893920ee1dcc003800d0a821b5c1208339082613ac5d581e51cfd09061c1884a801b1d2c352896320ee101c6d49405010e24e4300876f21220a44120800d155e171c36c873d24dd1e362b780ef20ee101c3528da9280a021c47e88850f1a15bc0779077080e1a946d49405010e1fc447ec22b11f723dc462caab06c91fc63b980871272001c3f8478d8ade03bc83b84070d4a36a430094050ee6021c49c80070cf61e344628783168612cc2a086d7075e0d4c47988b701f2104a3c6c2350f1923163008d470d4a212c19c841312ca33dc537484b871e29ca120d4050d4a18046f686711212090241cc5ab18ad1fc61bb89f08f1b2a3c2d289ca8adf15bc3378cbe8adf15bc3c689691b151e362b780ef1b661dcc12689711b160ce473f81e1167115be6d980870ade362c19c8e7f03ca07b459b80d10dae138c38b456f810e362c19c8e7f038649444e480e5166e24ac36a80f1078a0a8414f834d17422cfa168c6a70316362c19c8e7f1d4601f603e871881df0b440778675286d0b462b780ef05a219ec33a878d0fe21e3416880ef0cea3f5c35585a718be0df467947f1846a2ac41be8a968f1b20e42b786750cf603bc16887f10f1a08d42cd8ade8f1b501c7eb86ab24ce1e3400a81eb0b6e2b8c76f89968fe319d433d856f01de0b4468b87f1159d20e607786751071211628388b2907316a42cd8a429067165c1e247f1846a23ea3c6c8fd1bf6011c6c94627826a00122b7c0ef0cea1fc41bb859b191903be168940501de15bc3b99377046a19ec8dc456f85a250142b7823501de1dcc0438939000e16a44624573819e34022b7c0ef0ee6021c1688939000e16a42b7837706fa27aa2b7c83313f115063898363070b1c44938865281df30b416886a50e92258c1689077010e24e4a02867b01de0e1419c82350ee6001c44f881327ba0ddc9e9438596ea2ddc5668a67153a) (ReplayFast.packedGroup 6 0x70c0da87df03eb0ce459c41b58daa254c1d981b50e2d040e73f81c306722cdc1e286d5152a1b344e44017802e03c40fa8eaf0f76040a0fac0f1002e07d416383bc87830fd462843a3946e0e8c2d5839518750e8e4ff8a0713f60fcc86641f58b120ef200bc01703ea093447f41f5802e03c41ab81f50ba60ef20fac00d0ee615d42c381f5083e17a20fac76f0cba0b045a6919882071b2c1938b36802f005c3b9818f16ed005e1ac80f1002e040c3c18806802f02d405f81f5002d040e078810307790e7e30688c485fb0bf414c42c792a61dac36a878b1565040e27f876f0e9a1dfc36a89f102060d341268f31031626e2081c6d513e21e2c15383bb0ca613ec05d86830d4e1ef2078c103001a1dcc078896b058e0f042b687771126203c2a0839f147e2a7c285439f873e16842d483a3153e27921e0c2c7020603c44b5800d0ee61dbc1e08411150214a42ba87771126203c1cf85a913ca16dc4cb92bb083e14142e3898a8a5310443b78a27132e00a420f858712ad142e1268a26873f2ad463842c787820b1c1a6839e89fb4994274c3af09610b1e1e08411020603c44b5800d0aea1ddc449880f058e04b44f2859f07063232163cadf06ca0da439e83511d220b1c47743c1820615021d1cb711c1a32648fb8cda858f4f443584289927e2eb20c7c12d1306063a141ceaf069a3a9c093852a83d3182ca1841d981820f020e5c41f0cb1040e08180f1001a072c141834d0aea0a240ec8a7d24ba0d9451f9265075e0b1a0ecc00d0e161ddc1c1889d103207a46248ca1164a020ca3481d9140d0a262ba8529069a0a241cfd25d06ca49941d7812d058f049c0c4428985122384006870b0eee224c42c8ae3042a42146e542838ee600342ba82830b060b1c1cf8a7d25d20e0c6fe439f801a15d49748dc1001a15d4974870b0eee224c41d885912ca2f3c1fa899d0c32085438f88c30a150b1e38585751212252c5a1838318ea37746534283801a15d414182c714fa4ba41c18dac858f00349748dc10e16275c006877711222104449880f06fa0e7c685896d09fa3452141c70b001a15d41c18cb5194e42c41f58bed141a167c64841cb81e21dcc08185750b0a00343858777112621b442c81cb05060e0c7178acd0d0e14fc9c98b35058e2c62141c00d0e161ddc449885905060e8c9c9838318e90e8e2f18e108507366c2d08e028397072c141841115be145c09688c085071c2c0068777112247f49748dc106fa347c7158d0a8397072c2088adf0a2a2d9428b812d024e13a41fd8a4283971c2c141906b001a2cd410a895116ed040e0e580f1020623a41d14529870631d465385a9010628321d1c00d0aea19ec1d188f114fa224c42c886d070637f45998db1137a42121d1c3a318ea166c64843a3801a1d5c3bb889310b2203c43686eb0a524e4c66a8b5106960a9436383a30b22361a375cd9b0b36379a33dc00d121223c444988590cf6377c6e093930fa919ee006890911e2224c4b2867b0dd5275e1be8cc092cb0034478889123fa1d441be8a8492130a0c144800d0eae1ddc449867b11c30df469a467b901e21649c9867a82071dbc2bb84ff2122040c28a8127020a107c48488e1077924ee3a68685127523863a68eaf11c1242620886850191072e3b787730396161c4eb890908222592484c9d7049a072c3b986f51211275e44f81cb839623a67578a80839713fc3b788e9062e04b45f6899706ca4f4420f941b038e072c2aa48e981e215d4460c00d14964ba447485990b3e2942403c34d0966182c30689d68bd33fdc4cb40f18bd210444ca80f10efe1dcc2c283831d221ac45af8ae515be02b45bd45e981e217a45b786b9069a1dac1db8eaf077203443bf874d0c861dcc92986b10aba201c1c18835025a230404981ae900f160c5d588070bed2dbe1268b7696d31d0c9e88b7a93ab0c5c4cb83fb17d917a6078800d0bd20e0c6f587ff072a356c7818c3c8dd70df45b7859b19fd17a607889d50e9a0e0c41a8317025a21bc4e092530a361ac424b8491035e17a43754835872a20d462049d58ee615d42c289d512112b3663585a1192524260068b5f168e1d5c3bb889310b2203c48492c3272647dc5b449d596ee0c5c09689d481e32dfc20883b1132a06b43468337079e079c44f8b7f035a0ec43468337079e03c45664ba1955623bc1b44acd88222b941a884ff0ed60a84477841f159a0c725bfc76b0efe2dfc5d08ba317561ae41a683b91d5e1dac1db85c50efe1d3492986b10aba17cc2548d0697570d343a68cdf0b5a08cc7544ba3849a227a5d0cb7f0efe1d345d085c5114e23fc35d878897431dac3b9858706ae3fdc4b2c997004e107c4b24b9d883e25224edc9db0b4a2c7a5bfc4ff0e9a2dfc18b812d0a36265c3bf83fb287d2dfe54a8b7696f70d3c55582f711ed2dde1ca8d0e96e71dac32783b507660d1437480d103ce2b3a33dc37d0cf52dbe1bd8d1496d30df465e4b4d968e2d3497d82a516fd2d365a682a5199a16646674b5fa5ea16845af4b55a8aa36225a6d2971b192d0e6d385a914bd2cfe35b887a96672c642d489da8e031c048ef8681232d2b963b5877f15be1d3492e83650e8a08cc5b44adf8e86140c28080c8846308c437dc32b05411be637c86fa8e3707ac38d8d9295bb256c1b242e78d5e0b9a567c76b0f3a0f3c37483370d19)))) (q (q (ReplayFast.packedGroup 6 0xeaa36cce35120a19e433186d915ee0cbc71646d98cf21b6457b47d5804e04ca3e8d25126351ece77383e88f3b3acc28981668f17143c3a2475f9d6608ec196c32d06d11d5e5298a5f0c6e295a397c3cf19c24aea38fc7790e6e11ec33b45f5971e17d2385c70b0b5616744f0470b93ba167c59e46878d0e33b42cf8a148dd71bac4f7859b13d91bae2d4859f17b9121e51e8a32855b1394156939888fb11f4243905c8dd31f8c04e84e70bed1b566a48dda8d732e542d38b928d1b2ff42a646878b56167450c46838d0633ac2d18cfa8d0716842d38cee8cf72d54a2a8814880f2c0c2d08b0882cf22f411d81671d5a356420388f68cc30eac0ee84b08cbb14a445985d28caf18341b240838aea020a320c685129115ee1ff84070af517365b4836481070e541c18083072e2a1a2bdc8f724b915e630084b289f3161c4d744d797da0c5c1ff847482a301bc61b87cd289d03fe565834d15c63a9c9f8823f143503c60958125064502668b584dd0219020e1c18dc1070620d41c18151001a221400b80f11e3203fc04c8083046a1904404889911221ec48fe87d51e3215e417a859b191a198443d42f59632166c58e4083870603fc04c8151110a03c478c8017001a1f542cd808305ea1dda041c0830af6003444988991122216443687b123fa13e484282150c82197433d92e91652135c657457b962a312c62385cd1869020e78c8082813303fc0a8888501e23c6400b8383001a08b43208809112247f46dd857b0b4e026432b465d99564dac65c465798be316c8fa8c628af731c463691f518e915e678c8657187903fe1c18151110a03c407f8f190faa169c2cd8c5509b60ef207fc151110a03c407f8f190706197404140ff8e9a35342bc83bc81e30e0c07883951886168461e40f18706221400b800d05ce0e8c1f580f101fe15ec9468395188d15ee449889910b21ec449e84f9188903c60068383110a005c2bd824d02a218e418b812d09fe1dcc3e7899701e20d941198027055e35ec39b8249130915ee1d183eb05ce15ec6ef9363216119ee5898b3f1871020e04187fe8cc3323435a8c888c27184c9ae465d846a378430286a5243e30a46fd8ea88c831db42e28a21019a190232bc59b1a264dac68d464195c601c22e7c4d912e5173615286608a83173c2e6415182a20e0c6e04151872a054227ccca3164226c464f41519ab605440068777112621646ad800d110a005c1c18c3d187e311c27c85ff11120d1c92e8215046a3b3c62243a38a8226d20a8c885070612141d18753001a1ddc44c8867112621643a587730a8204b4173851b0a2e0fac42985851302195c0a8893d18f6190420b8a0f031631642ce8c8682a32264433889310b231fc650841702a21c145078a1118b9195e64f893d19510b9e11a82e6830305340a7810f0301121647e8383072a167c62041a7911611fc67390d082cf236424281a70e82059a320cca3193e32840ca8c7a82a332a4658815118fe17ec7108cb48c3314fc320460d8e862dea2f4c6a70fa1178e1d8868c886b10d448d420f8e5e083a2e9c52911bd0b9e17383171091164618b87f080bf072402f456d89ca3e8a2a0c31710dd14fe3b687ea8a5318146bc43a5874a24ca285c50127a102169918bcc80f301e404244fb9d5e0d4a25ad2cf1d55121645e84b4832b1d7c0ca4475922a251a1d1c01711090dce0968e9f062e03c44b48a6a865f180411a942b1d3e0cb60258e4c85d736bc6fa814c842722ec0978dbb0656084c96684fa85cf0c5c43040ff845a1f3a00bc017045a2b8c07f41cb8ede1d040e588f681331abc11688bb0a5a0d3c1968e4d01320bb417382ea865b0dcc17c82e7863e0b0a149cf110eed084e296822d052e30dc91888b50176200a07fc017045a1d3407f88bb24ba0cac173820f116a12bc1e740ff81fe005c116874d04261abc23a88bb0a5a083c1498373002a3932149c6af0e9a083c3d988f68427274407fc01706d6005c3a680ff0d5e2d1429640ff802e08b410989bf01fe14b43a185150aae0a4c2bb883885270e0c1d14213802e08b407f85bb0426195c19792cd1afe2c9a109c01701fe16ec0e98213045a23643a688bb0a5a01045d085130e6e1d0410783d709f64b9c1fc8293097e2192109c0170ee608b43a6800d0ed6084c24288bb0a5a04bc3a1820f130e13ec19682930a2a142c27685850bae1f5c29a879c8a172a5435c84f10bae108c3eb8023129e172c73942898ed61dfc1444485802e03fc3b5877f0e9a121410780ff0efe1dac24285bb03a6084c11688d9117601045d0851307ae0fe437484fb065a0a4c278886489f708b440d88b4890b1d340b3944684271aa424284fa82ef1ba44914017802e08d45718529002e08d47eb86ab0f0a5014300942b0e9a142c74f8b6b0822267c084804b04261a1402083ff263e05dc12c8e4d14024acc69c450b8a52005c11a8fd70d565014300942b133e0da402580410a1609646fd83d7263e2f14568450b802e08d4300942b11b20ffc20382130042142a109c8f7042600aa294c017046a3f5c3c294050c0250ac3a6876b0a523a7c5b584110762042402588f70d0a0ffc5b981328a53005c11a8fd70d561804a158b6b15c60d3c4e8850b91b20ffc20382a70055140e3a185030a0223bc1b340f190de4f444cb401781e2005c20883391cfe) (ReplayFast.packedGroup 6 0x1c4420483d710a61a9c6a583848e23219456d87570a921a9c24d8711122202723abd1c9238a11447ef428d94e20a3209ccb53097610a4426813887970f2c339800d19ba388c5bc82a500ca3f2238fc7eb098e39e236dc04b081d15ae3df83a524b903fe00f80ff15a62e0209ccb2f097610a483b813881ff03fc3ab87ab003e15ac19c8a3f053e0c2c36d871704fe219236dc1c301f207c427185e3078915ae07f87570f56007c2b5871f0d4a19dc1a78245002a1b6c432471f8ad603fc00f83cd0e3115ae3ab87ab0efa0d24538801f0e9a1c7c35286a70e1219dc20487430e6e3c3c426856a8e3f1d5c3d5877d0e3d1eae00f85830ef249fc398873711c6357433b475781fe0f5400f46db88462cb492846d383da1b6a2b5ce5116a503fe07f82eb0c2d03fe00f8e7f0e9a0d841e782eb110e19dc07f86a50ad64a940b58583094e49fc85a87eb1b3d15ae00f8e7f110e0d8433b857f0ad630aa1ead09707a9129e272870f0f1250a47f944818ca61c442f986a5098e09140148422820318cc08043f791863de445f836d18fd04ee7dd8fb91f623ef47b3813b0c621f92146c74d1cb9085e92e834f0da5036e06d8fb681c7120407141e3809249243a2842f0c0a091209fcff31d21036e8b9844522f101ce1d9881e803f007c03981e301b60bac09f858312c227b4482413f8ef2508439b8a47111e497206dc07313222394039c01f03c601cc2c18a0c80e70a3400f877924fe42d4637873724ba085403940d9827e085a046c3f712e501ce03987df0b521d5a039cda30b3637c2018c073121223fc06c80db10021eac04687b9056e00c42538f56851b007c0f1828d0efa28364198961801a1b62146c28d134e160a146c5830afe25843bc927f0e621cdc146867706ca261411f8db50266009c50349618472160c3af857f0e9a1de493f90b50e621cdc23d8365081204cc083802712c2281e21381ce9403006455f49f180323172425d351081d007e3a6801f0ee600342c1834910960bac4f6925d06d21cf44f7c7370e8200f46b849ed8362279689e8159220127868e4900516a6111472891e48817102c27689dd87ae21924ebc027002a04ca4dece4d06d122562228b2f23c9212e00f87730692160c006883385d626622ebc0bb019607c2090c36d2201010e18085e71d2e0484857401f8bae007c1b48e4d0b060d2400a804b007a010c44a410b909a077c0bb841d0de1007e2eb874d0b060d24175801f12ee08d411f80ff0dfa29c407b8133004e042c0ad911724ce20cc2138b529067180442592a50fd620cc680401f803e04c60d89048803f175c17583490b0605ac07b80490266007c4cc87db08ce08b451f815b148e07944ca8131166e1fac068489596a62b6c59788948c17182c329931507d126e625d8876912b126c44a49b1a4a21f4421181f8933f160c4cec2eb02d526461b4803d25c638c473b498b9d26492c321471f86922d722ebc74d0bae1bf493f90b50efa1de4398873724ba0d9402494210266009c083842712c20a3420581ce851b445c38f427584ea0a324b0c7890bda0f3c8d482df0e5d0a364618277027509d6146827512c245fc3409176930b00dc4c1c5ed079d26067d08fa5085a3e7a4b9c9731f6920ce187883292fb0b7c74849739f5e10b47d8496d81861fac0bb894f098e3cba4b5c3cd22c21cba4b2c7310635255e13a83f787ee111421c916e87ef0fdc8ba413b82763eca49fc077053d24161b4803d1c99175e637927f0e9a508452390b50efa1de41b586ed05d61cc439b8a3f24ba0d94119888f16ea04cc013840f084e073c2f687890d62122c2eb816902ba09b422590c88baf230c49f84311209073e0e785d6837306e40ac836d1f0d24fe7e08fe50d023f6a49ec15d02aa1c8a499c6b11d2124167f38ff10d023f0a252c97d0e450cd624d92430be50556222843321d5036606c88fe811b242447f827901b6036440083350f7200c47ac84a5120900c60aa8031011a3d8a482cf591ebe3c047a640d9920a05547b480d91ed5246e0b2815d1d292456025804d06d124260b2815d1d2a09e2482cf5101b23d4a47fcf3902aa0012470c8e1088a114482c48e1a0be112c82b44a7885a129c39190ab1fc1237e4e383ce91873fe47e586812011230655283ce916b158c56b442b8bde2194263842a8c5b1cfc39a862c913b2b5c54c889d028a43c244ecad7082e2bca01bc0fb006d222e2ce8ae0910b1ac497f849a8d6f2bec56b8a9915fe051435b910490f73fe445f8f850b2a36e2437ca6d13a610b4507486194c2373c57d8b8b196e35b40328089028a3ce2424c8490cd6371c6f285b91c5121266e78df70b7238da420c88f246204bc1b4483b8a26195e1fd8656907315c42b18dc4906b13b47e2881b95be145428b83fb024e206630680c88dfb1f345c083688df31be48f891b50dfa4792291c0cf017a4944291478b86c623ac92e904706d109ce3a6827289fb084c1a68ae309fa3a9a139ceaf069a3a9c1cf878a84a309cc128439f8e82182c1cf48159dc63c8c9c8445d95861174570480f8cc62bca404c2a5169d201e2d4859b14891ffe52687f190ee4c6c1e742519b8638542dc825084e736dc13982508fd7033c4c84345868a3cba0fbd25d06ca01240fb47d79d4e2b8c1a684b10fae25ba3efcd9d1b2a18dc6d347d785b6)) (q (ReplayFast.packedGroup 6 0xd3c085825f041e40c40fd89a700d610d4171817b1332144c1e680430be63b9c0e7420fa4ba0d3c1b4812f15c6000447d807912ee094c42983fb01d5042e00d803106d249741a7873d0ad62b8c1099031041e042c1e784af05c9042e3a0873706420cc44758d4f0046042a0bdc3cf095e0e9417240e38032273c2cf8ab680f3269c2c2403180c6006c03c80310472089c11d821504261d3423884350fce1e2481889e305b60b7c440828705c6038c509899881c70a1c1e781c3003617b40718e39029605ea071c0e305d32b6c0e742e38aea22d20bdc85307d611c421a8557113a29543a99321113205ec4148ad515d6115455d40e3879e070c00d8be101c6145444d87d70001038e3f4828708e210d42f68a01039e3c8c2464079806208e4113823b0036084c08980e301022b6c47d83d904a601e4357827389da073a089c3330d52221c0e185d724a207c425480f905d21c545b6899a81c700c411c82270476006c109811304e6094c429886509da1abc07142738036084c2c28079079e42d40e187d7138d094e3be843500fd01e62c2929f00f1044e00d8213047600c411c822705be3e347f980790efa10d403f885301c603ae276886481c70fec81e88fa80ff03fc4f0407986361612018c01b0062020456d807900fe0ccc354888725e24da40f680e50e2901fe11c8227010223ec013874d07b226cc1b0828911360e7c10992a51a0a0c3c30540798062006c1138239010223ec1ec807f066601e203fc01b044e08e404088fb07b2226c28a8273079e1e140e1832c80f749441e74079844e08e4040889b0a360c84113823901022b6c3a6812706c20a2498a8938806300c4031c3d5110d00c61298239044e08ec00d82130e9a01fc03d86af079e074c71c840d11360f5c952803100c6145c1b086530f2a2144187833b0bdd018e2898adc8063094c03f807b047208ec357840d07ae13b4432825300fe01ec35784ed0036084c3c28239047638e411381d311364a9420683d707a20f3c0e1814b073e0b8c16d862f078e1d342c285130ece3a9c1a2811304f2246c47f80790f5a018c01884d309aa2b9a031c26f00c63f3c7ea8f6b01c63dfa03ccfb91f563d9c7be8fb300f23ec203dc22700361d343c483cf0e7a2e241b2807b01d60fec55543f989da1ffc9388cd707f101fe1298239044e08ec00d82130e9a01fc3c282db0d5e0b8c1e781c3065a2f8409383610a32145439a898b10e5146600d8be1079e1e142be85ed0fb60f3c3a6850f06c21fa49528287039e2804323848d91862284222815d21fd0cb611c82270e9a07c405a839f1366226c1b085150e8a1d9c2c2407f84a6089c00d874d00fe1e241e789630e762e24438885f0a2a24ac2f6849880ff094c11c822700360cb4139807f00f624ba03fc23b04262bd43ed87e7003e0d840938239044e1d3424f82e900fe2aac1cf828911360fa410482eb0c8e0a1c50086b70aea1be452a4273803616141e787670bae49440e184a905d22e24139885e84a708ec00d821306660b7c12943f987f640f41fc88c484a749fc3ed87e71d2103fe2ba8838803f2f6c28c401b8e9a007c3c0801b01fe49744f7836881ff04c400d405d86a62cc434d80e5079d006e00f874d07de006c07f805d054101a62768a4709e1017600f80ff046a08cc111822d00d20172110c36d04a501a6204840f07b21a8492a80270c1e1a64184863080bb007c07f8069046608b402e8221091a07e202ecadb084e10a479187a1004e033c34d813300b9123607f8223003612342c1422180d2006c72885c1079e17b42b385c100360f3c2f6877c80d3006c07f82a101fe007c1978233044608b403486090812103c1ec86a110ea009c1108631857604cc75340698c6203fc119927f0b06007c304801b05d61e043a681f9053e1934034463181fe007c197927f0692160c2e089bb148e102427884bb16a5170600d832d8fa20f3a00dc0ff003e0cac192801b0cca0cb492e8ae306d21d0467c8e4d002a151c2e082630539023e04785e30dca0ed42e490ae8b8349fc2c1856786922d4a2a3cadb1a961a6a00dc3cd133e03fc1198235003e49fc3bc877d28421cdc4dd8365081204cc0138427003609b62f681ce820304047d886311f79013e06c816902ba42fc31a90b8803703fc3bc873706ca08cc099801f06720cac111927f216a1ccc4dd8027011e0ebc213823508120bac13680d9003610c4027426d84da112c06c408f99f21fac0478f0c8a4f0964068846f0ace1faa005c07509ba002a246d27f127d0f0627884bf100a030c2e0438589e23a5c24684bf0ca50a36791869a81ff1bf400f874d07de03fc14683490b06007c95a8138851b03fc4d3425b8782316207fc01f01fe1a7c29340ff81fe0d242c181398fb620ca07fc01f0ef21cdc1b28049026626ec93383050dee1062034cd7101ed007e00f80ff00d204e473f8147a5c60da209cc6fd00d303fc00f846101fe2b8c07f89a70b060d24538801f0e42007c07f8665134e1c4417d825b00d2051c1a48583070a007c07f8665134e1c4417d825b207e0d242c1832d10a204e2034c01f01fe19944d3871105f6096c034828c84b70b041a4858311d6096c2eb88130a8e3444385471181fe269c4cf43858e321a9c20485490ead0a3607f89a7003e0cf433282c10692160c1e5828d10ca) (q (ReplayFast.packedGroup 6 0x300c2c280ff04a6007c8028609025e46ac94c854681af003437b801b08e21de44d084ed0e6e1ccc1b2812f060a4a646018547039d01e64e3872e806726ec9db40318dc6003600d8031001a49741b4805b0e7a0d3c0978e9111f600cc1fd86d70d6211840068369003600c402d925d00661b5c28986c90e7a04bc1a788fb07ae1cdc3a182eb016201ac4ad82e3086a2662019c00d00660a7403c40d594ba167c6f940b7837205740b490c121761a048654079803601e4006925d0e861454018805b016e0f3c0f685ed01aa1c5c26481ce81ab01e400d800d24ba1d0c28a80b7079e17b401883690fc615f43a080d4816f00cc00d8079001a49743a185150e7a00c457187370e9a02dc06b83290d8627e40e7871f0851035e3a6803100f20034571801b24ba1d0c28a8033016e15f43a080d707660d0407680d481af1d340188079001a2b8c00d925d0e86145401980b70afa1d0439e83690e5e3a2406ac62907a102de25385ed01f61cbc1d983408067006c006925d0e861cf47488369025e1d0439b8031006602c415083390c520fe2058c74d1e1d00ce00d8079001a49743a185150afa1cf4018834f00b60bac3a685ed0bce0f3c73d8e5d00ee501c00b899501a9003600d80790062003402d803304660ce45238adf013a1f2414f80a79cfe079419c82230e9a01dc185899503ea0d3441f807701621c5a019c03100b6003400d8079016e013406b8345009a4edc01986e9014d035e289810b16960d9205bd2a5001a006c3a680b70a2a1cd439d873f0a024a043908d4f086a109c4f081cf05c6397414340b7801a01e4018801b17c204bc3a692a5004201fc05b87c90e42300c06b40eb8e46055409c40d7839e352c38b40b7a54a008405b8c030e42274c5368051085a06da05bc56d08ee4a940108ff30d86073c21383cd0901029e35382ac8043129c4c1400d8062006c006804d00b60d14018805b003601e4006804d0042029c523881b013e1ac474887ef01ae1f241e6881c814f013401093b708e21f6c3f38e91092210aa010c51306ca016c39e88f710763a441ff86b0801b006c03c803117c2049c03f800d0a2a140402d8adf1166008202dceaf04a9008628a85010e6a1cfc940873b1d224a946a7842705d62f8409782450fb64a641e886b100424d7c27384df06a6248c39786ed014e46ac1fb813a801b00c403c801b17c204bc2be80eb001a08d4111805b08ce24fc3f383f91d21016e00d800d044601e45f0812f082223ec11a80eb0a1e0d840188ae500b60a7c192860b15b6221409f405b8446115c1b0828f04b20f3c0f281db24dd0036075801b05d601e45f0850f0afa155c018807f06c20f1c95283d1045602dc22b8275039e2b6c2148f23019e02f41a082871402016c006880f10c1016e45088c3088a016c87f845586da45ea13ac03108ae1d3401883d10c0218943c287450ed61d3c05b82eb039e2b6c3238455001a1b6413a80191585115e15e82c10176033c27d445587aa280435b88a111861ddc52a844511321ec438043d584ea0dfc4f843d18fb61f9c74886b105d2126a075c01b05d601e45f0857d00620d842f685e7079e03ec1808341046a03ac137c46701b103ae1e780fb00620c041a0841100360bac00b8ae501ab036442481fe80b70354470805b001a112c228845d2381016e4508445236645ec8cb845700b501fe0ea8d2e80f300c400d874d00fe497457183690e7a0d3c12a812f11f609bc0c580790a260f5c4328e5d01d509f600c8a8884df006c03f925d069e0da4097803115c6095447d873d00f21b5c1fd893280f301fc92e8743003601e428a414ba432052c252407980fe01e211fc8851a5d052e0ac8139a4163dba03fc01b00fe04e42c280ff14e2062c0a58233044639fc92881c3112e07c405a88fb13ba006c0a5807f1cfe070c0f880b515be04e48f1414b80fe006c09c858501fe29c40c5803102961c849db414b80fe006c09c85850062007c129812f20ee239c1228c03040e2b146a7413980fe49fc471877d00fe00c400d874d0ef21cc439b873321020d9428991670f12300c09c927f140d040606c804f809e040209cc70f01d70f3c928889680ff006c09c823f04de03fc0758235106a119c03f900510a6464a075c23f003609bc09c803104a6214c0a5827d01d5052e07f843508322194487814b1331094e00f8253025e08ac69e83d084df1df411fc1390062006c3a68585047e08d4119822304de1de439a87310e6e1ccc208836511f61e24358851307aa0fe6174888487ab394424583e884df16141e785d724a21bbc1379237272109be00d84fd138d08fe00d80310e9a09bc115823f07aa188c1ff896304aa23ea1eac1390062148c21487f1039d0f4647d83a59d5e0002137c01b0b0a00c429187f10272042c3bc873706ca04bc1228029140d04e609c801b002e09bc57a84111036289209cc01b04de2bd407f83a5009a04e4311822b07fe0fe447d80c30846219209ccaf502710e96137803100361d3400f812f024e0d841d2822b0c02189493487850e6a140444d898b249602d4060864f0bc61bc21d2c01b003e04bc1228029136226721a2c22b06770ffc47d432d816a03041a0426fa4fe1612107c08d04de255c7e78b5b085a3f32085c04d0a2600ca018c01b042600c492e8ae306d215ac175873d0e6e) (ReplayFast.packedGroup 6 0xc044ac907903d606ac0e487a30aba40c42f98061216a49fc1e28ee70322176c26180d9009e063670c80b7193d042e2db907903d6251c571925d0e861cf43a0831b027a06ac66c8497091e49fc3d985f281170c5c41d8bec8063003407f804d000e042c0f585b70602022c0188c6f031a08ec85a819a831b022c094818c811716dc0f5836914b6364a018c00d0252048c07f804d021615f420485b7060241e40f580070e9a06341b082dd035607245be82df0d6205043bc90b524fe1cd42ea83c50062066c523808b11ae11bc1f4419b930a0e241a0418d8b6e07ac571925d0e7a0c6c76f81ab027b0724777410b801a01342bf812d17da1f3c26b92c906ca38e439e8e910216079c58080c4821704b41b2873d1d222fb448a819b079d03fe026800d0e9a16140f590790b6e160c0968bed035e06a448a8e810f1220ec76f404d8efa013207bd0fb1dfa3dd2026c007001a042c0db894b009a0ff409e8474809b0bac07b81b906c2042c3a6800d036e076c4a580ff14e216b4175804d081e0f5c003899908ce1dac2e8885b031a19d412841db862e04b432b41b9801a06dc003894b06d2048c0dc813d0ba506e60858915001a25441a48a71036e103c1eb886509223a420dbc10b001a06dc2c880071296245420541b78812074c2dd812d12a2268c28b410b801a252c0068927069200dc003800d124e0d245a980db89761fc201bc757006e110c2229004806f3ff422591e4800f036c0858007006e06d635280fd92ca1de201bc0db001a042c003891524fe00dc2bf8409081e16dc840802907b201dc7f94007801a160c2c2812d1b26001c02381b5081a0f5c07e41b5862e20ea07ec12d03d606a400389690e9a38e407e93b70b26443a07ec007025a364c023840d07ba07ac4b485bb1cf61d341f78ce51d521cf439b82fb25222e1c76f85f30caa03f2085c77d01b60034003810b025a25440db85168217003400380db0692102453889a481b7003406d810b036a49fc5f68ee31ca24acc2bf41b595b600342c18585062e04b44df82af03d61f1c4d98d931ade245c211410b81b61d341f7800d021649fc5f6857f12d216dc1948261094e073a085c74d07de00342c18585000e0dcc18b812d137e146c0f58d9313661cd439d873f0a0235bc5c3818b1d22239c2f98edf1a9e03f206dc1f503b600343be8bed069229c474886a700c61d341f7894b049a001c02d81b901b639fc19c88e303c206d459c40db8eae4a94601854901b609dc08541b98d4e018c1f7824d1cba12ec38481b903be27241e741f5801a1df45f6856683b700343be8bed069229c474886a700c61d341f7894b049a001c92e834f16a607d43ab84610692152403581db11d61c5a0face5d0542077e3538e510f7a1c2405d89f883b720dc12e83ca8373394425d87bd0c861dac95341b78e761404026818b081904fe1a684e927e104ee09d86a50c0e18aa09dc6a50c561d0430287388273076c2588e970bed042e8e48b53112a4012034c399025e105200fd0ff088a43a200dca9107e62a22006c01b001a210437e8337120100363a6800d07de007c006801b027201a448a810b11b249745718369054210441a7868511ee33e42898325066e0fec09f8864821701a400f800d046a042c4dd81d28217007c00d80690446055409d8235122a042c00688fb07ae0fec175893f166e23443e98ea70a260f3c43285eb02ea063433a866f14690636424885b087605b40b08f6e82eb26640b681611ef1055648a808107b223ea09dc01f066e0c94147822300d22454085800d0f02006c3a6841111f6009c1eb83fb027605541a683b10ee2231a0aac01f046a042c00d800d00d20a3c192833705d61044111891511f60f5c1fd813b08ce183c0138f1f0d36063409f88650b0a144c0aa86e50555055643285570d660c4476a8155087a0a4c2b941559546242443d413f9d2e0f0209dc1df070a0d94289886480d3007c09c800d003601a492e836905420a742088743069e04bc192833711f6098c0aa8adb027d01a600f8223027624fc00f813b053e088c119800d0272006c59b841115be23ec0aa8adb08de11b403481ce82ab18243c0874d07d205d4326827f069a05c434d413b803e088c119800d00360cdc09d808115b623ec09fc46f08da13c40e7413b803e0cdc192828f03aa088c1198139021600343c0801b0e9a04ec2088adf11f6183c1f4813f006233e41a683b10ff904fe30783e9070a107406885150b0a07940e885f282771a8424f4139845a1bea085c01f001a006c4d384710ef249fc63789a1216a00dc1b58233044613b439a873321ba0bac47d82e9014a0fa42148ee324a213b406c81ff04a2198c3358bf481af169464d403195b60a3200fc00d0e9a0fbc00d801f06d2497439b874305d600343c089a7256a1f6c0188513016201ac17189988063007c92e87430036145400f803100b62b8c00689a724ba0d3c3a087370e861e042c289bb130a02c40e78adb01ae3c8c21482d90d35035e13586510e5e07940f686e0803f00343a683ef003d00ce56d8f231d19007e006801b003e0134018805b068a00ca01bc7790efa1cdc2898364803f006c00686f701ae1f6c371805b0832300c00f89bb254a2f8409792990282151c09c810b13c2073c1718037050d04e63168515021726140e7401f8dee))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c1b281d500023c7c3a0835104e6007c7608087027a0c8416f82391d421a6447b853d08361bbc1ea80e2803f006c753801900020da407f836506a209cc027401b81fe00bc003812f024e006c4bb832d0646007c1b086d700d1007e4bb832d09fe13b43a6925d11660ffc1309268803703fc00c802f0f1613b400387db00f61cdc1a6834f06c20004555806b041a0f5c045813122f640048e3853d003e0db400d407b81fe00bc0978127003213b4003874d24ba01ec043822721ee3a4c1eb853b0261021e13f8c03084901ee07f804f805e1d3472d8112803300bc07f800700320da41b2835112b6013c0b3832d04e5013e1b284ed0fb6013c48a81d30d09013e750853d009b26b41294019805e001c07f812f024e0a0c00c83610a5602d405f80871cd207c406c4019825e36f43c584ed000e49741a7804d027601ac555840d11ba02047348018809b49741a78007009a107c55588bd04a9013692e8127025e001c3b7878b09fe26bc3ce832d009d00be50f8007009a00bc1b48223127e0da4119841106ca23dc20f83510e6e0c7402ad2b1049e2f4a027c8f706a2093c027402f809a001c3a6812f00f60d341a78361052e01dc12c80a5005e084c02a86a3013e494c48f40a58e8204bc20888f7083e049c27f8737135e144c5c8834d017a03342938292805f03fc026807b069a0d8414b812f082223dc3a08737024e099400384ff09da107c12c89af0a262e441ac83c715f204bc052812709fe26bc289802f17062f4c0e880d101a605e433f820505ae0e0c4ed420596b63f1c4859159130210cc8ae407b824e04bc208800724ba14ac111893e809b01ec07f84ed000e01341b48365069e087c11d89210472081447d813b11020a1c045900102ca42a210fc36506a20da49c2805b043e09cc6018425022509ce6ac88b2843f0d941a88369000e13b44ad841f027a22cc75087db254a14f42a9828704a609f40458454809b08140268361069e1cdc09380ff09da001c555813b04be01ac10683d700d21f6c0458131200214f40ae8252841b049c27f89af0a2609ca09dc41f12b50136093812f01fe13b4003874d24ba04ec11d8921044e08142958aab11020a1c045804d23ca144c6028272840b02d405f890c82774974093812f000e13fc07f874d00b614ac0f187330276109429983d724d2300a09dc4ed022622cc1ff81ce82274edc13940ff81fe451c00340ff81fe287a082c6bf0b0e1532081c3e507be04ec41184b481ff040c07f833d000e0ccc02d896706520ce43a684ff020a033495d8031069a3a9c024812706de078c3998113083623ec25882048227044c10686c30999083606684cb09623c848d441138986044c2a6410581fe001c27f833d0666016c19480d1020a0d9439b89710a3604f648a8684827711cc46a8ec0820b049c09780ff06720ccc194833d00b603440e6878b020614443a683cd06a6041409d813d02e605ac14786c307aa09f405b8568827b09ec10f8425005233e209dc0071282044e14781ce820b0fbc0bc410381fe1d3413b40ff820a161c00380ff051e1c844ae83691d4e4f3408188e281ff001c082858709fe0f3c2eb81c30e9a0d141e2876d01fe082c106810300ed03fe0038345020a161c1e781c30bae0f143b6837309fe07c405a9251112e1d3407f82970466492447d811302763a4a089c08d01d60db429040ff800e0d140828587079e070c2eb83c50eda0dcc27f81f1016a494444b84a90e9a0e1429a85530c3242bc4a9935d0d9e0d3c401811301fe04ee1b0851a81ff0f1c1ac813b086a0a1c07f80e1027a26a4532438589fe15549588716868b0f3c3a6834d1d4e2b8c4ae83ef0f1904161e781c303e202d42eb8007068a0f143b68373070a2454082864106c904163b68db509fe049c082893b0aa10e1600383cf24a2225c74186f5006d0dce35f8df502910d161e79251112e104c57183cf1d4e494444b874d068a36ec11183ef027d0d161e781c30e321aa434e896e860b1e0492f87310e76179c9688555038e06aa17fc7db0fcd0bee31c877485d7277420742ad855a0ba62c3813084eb397413a92b285c717dc2f880fb1cba12f427842d98f5e0932156c4ff13690aae92f89af004e2512149cd57004e11da147c5131b690a3617f90d884ff033c05e834084ef397427642758b8e170c45b426b8e9a4d74a18884484c314cc0e7425d90ca1edc098c131006e114c223844d1fb9094e00f8f7883eb1e0430481b683bf08ac30081b6839713b4204803683731a7438c41b79a6e29d4015402f890606dc22284392336461c0179156836f120c5ad8fc7005e22920a3ca690b36299a09ec44522c646cc0179196826300dc098844908824002098cfe3089e471a085c5eb098213c207fcfe322b64684017918e8117022c26984d91581022e57384d51571013e39b81cb083e4ac45e9404d8aea15c4574400d8362051a003c00d000e04c41b4400d800e003409492e30f9a2904918403195c60f12003c00d009a00c4045857f03d6001c7538365027a06a2003c00d01fe0134018808b0afe16dc00381290216013c11d8c6f1ac61aac4b5404f801a001c02680ff0062022c2bf812902160d842db83011342013c0d191a90ef242d439883c50636066e0e886ba809f003402680ff0062022c2bf8129021616dc1b182eb1342) (ReplayFast.packedGroup 6 0x7b400b808d000e01541118233005a0d942628020805b001c000801900aa0f3c0f68017011a1d0c010c0a70e3900661e680170e42006200fc93d0295006600b833300020ce400c800700b601e419e89670cee0d341b08095257500660038001002e0ccc02d833d12ce1d34508832906722b8c92e80310fd61d0c39b8741039a171c4b8828d096a153c081802d004217ca00bc001000e3ac400c8017206208b411d92a50fb6007c1e7828703ca0dcc02684090a9243a40ae8fe2809b15dc54a8831014a219200fc01912fa005e00c8001000e1d3402d8017079e07b40f28373003e3a9c1b290910e861cdc3a08351069e1f0425a813d009a4a9403d80e51de601740279117270a13c403e404f80f64a94601804f084901ee29f87ea809f07b44b680e50ce1013600388ef083e24fa00fc001002e0f3c0f2837303da016c00c800706c2012403f804f254a01ec88b822b010e023c0998db5004e1bdc09f8477003e2614085401f80920d8402687eb003e04c430c826a811f0cec4e2407b8e9a091433b820709fe15dc1488a9510621d142a28864809f01241e781e506e6001c11184c5127e1dbc027401780b6005c0478ea700f501f61ea807c811f001c0008a47064a0f34753808f0086157404ac1cd0c2d023e6a285f30b8e4aea00bc01900b6000400383610092005c13f8301079a0d0407d80790cee445c0438db5009901e62bb839a809b27140e7815f0265005e00c804900b6000411a83cd00f2005c3ea840e802f000402d8019079a01e411a8361000e3ac40fb801711d209ba00bc001000e016c00c83cd00f20124099802706c207dc1928a47046a07541b18311042a3ac43a6804d13760cd41cd84df0bce15744918597013e14cc74385f9002e035406c808f012a07fc16782a50fee2034434839d07421a241a58595191d027e329826e809b010c09880690a6a17ca021ce9709e212fc45192ba80330da492e809f206200641e784af05da1a8c0bd40198002027c8188043000e3ac43a683cd009a1d7c3ed84090032152489781691fc502962bb89c507ae2caa04fc04324ba0d3c3a087370e860da45718001000e3ac402d809f079e02c459886bf0fc61f0409e89c50c521f6c03580e1028d027e0218ae300f700040038301079a0d0439780fb1a89010e000800700aa0cac02140558822497439b874306d20f3c10b86bf009f013c3e04043800210441e68079064a2b8c92e8737000e015403d9117065e0e6c0218d450be6171c018407b8002001c571841124ba0d1c758807b132a005c01885c7039a035406c81ff011e0254152839d102221ac243866b0d8e162c6fb409596f219ac5c5408f920e337203cc0070e9a15dc40d804c80ab001c57183cd064a291c208925d069e1d0439b83690e9a26ec0268d71002a023c4ca80311d2e2632026c57705c50006000873d06ca4974024877f0f06001c46f83631fe601345ac87eb109e04ca026c0010e7a49743c1877f11be07541b2800700aa41f439887850f021cec02882930556497c2c385130942138402687c880ab000439e925d00aa08b411d82fe80ab000483e873d06ca497402487310efe1e043c1873b000e01fc03c822300a20a4c155925f0b0e144c47d805510dd014652c87c906c60142000c001000e2d6444f408d9d5e0cfc12a40878e9a077a027c74d054201241b08223036e191414f404d92e222da000c001113d00be13f88768003000400389a5005e0134043804f1d82027c0468365027a486a046c007009e3b044d2874d025e049c32e808d084a43dc1138522811b0fec601841b011a02a404a80ae813f021c003836924ba069c097813d0c1a106c3f8808d8932126c35786a1047d013e20f804e810f3abc0468254809f0e7c30684b2809b00bc000800709fe1d34208881b107614ec9108127009a013c21783611d25013e92e834f010e24fa026c41f009d00be000802f009a0e942e6802f000201341d281270cba00044d2802f0fb6049c04f890f02921f4406c409f90ca20ec0e7405588d21fc2026c9a5000e13fc3a6876f009a492402a895b06ca12cc097839f048a0236357903c80ab3a941b08578809b256c92e402f800226940038411103620ec9108127005e013411188ef127e0c9419b81cf121e48ac0a4880517a61ccc5c8404d8822206c41d800709fe49743a0834f0c1a0fa449f8993039d00be0008411103620ec00384ff009e0e7c1f4846d002e2922000c001000e2d6450f401f811a03ac107836d04f9000650f800108220154003802f044608cc47d83e307ae007c07f823508ce13b43a681310a6614f41b0804c805f007c0178001010f0c9403d4055943e03fc276805506ca073c147886480ab00040178325003e03fc03d8223082208cc47d8027046a001c27f832b09da1d3439b8741069a05c40e782b700aa1a6ca1f407ba4ba0a741a78262803f000420880ff09da001c00f841f009e01ec11a840905d101ee1b48dfb05d1013e1cf84b306a20d3c5d0401f800203fc276801f00d208d4003876f009d01a620481ce809f49743a1835109f1007e0008411005e001c1cf84b306a20d3c5d08015003e0d8c496401f80021044003839f09661dbc4a480ff09da0da428981ce8003000450f401b8b0e1bd40e54019a4ba01ac1a788ea800300bc07f84ed000e1e2c00c801b06d2)) (q (ReplayFast.packedGroup 6 0x49648ae31d5e265c11a8ea71706161c37a803b0da21024498800d09de04c201dc783091210240e584ed00ba00ec01f83e10c8e015a046cc61168247dc6b5408b8bf618f4765861a810f36944048cd280ff1cd439983e880eb08d403a407d932e005e3078465002d01ee05d80bd0de501e603c830d060501e63798d7d050101a634882c080cf097474c829e80bb0174392855880bb233c2c791c5086e46f202bc4670812233c8f291c922fa3b0423e812104b500c601880571b3101664038d850b3e28e2004c2a100120a7202bc3f107ea35a2018c3f307ea350a00fc0750d3e137449a4015802a00340008930802b007c3be8015003e01341a68ea715c608cc296874d0afa04cc083926507de01341a680011d4e2b8c1198015003e15f409981071d8a14b4065927f00b1007e026834d1d4e2e0c57182330002007c0188133020e3b140e1816a806301345718223069a14b4000874d00ae013475381271d5e2b8c111834d002a007c119889b155602b4000803103de1784033805c806317dc74b803080bb07141e1401f809a0d347538ae30466088c2968eaf00021d3400f81330b06041c9328ec503ea0fbc02dc0cb00b300dc140401f809a0d3457182230a5a00043a6801f00af0fbc3658327007b0a7c59b8076803f00044988e55009a3a9c00a8b831d4e144c2bb8127069a14b4000803d003e00c43a680cb1d2e0154365403d9d4e049c7578ae304462aac1a6852d0f0600043a68e930ee2193401e40558f0211e2028c3fb1031005600081d90029013e39b8b9c802b0054296834d0099005644f8015000201341a68ea70d96049c0658030808b02ec13140078e9a003461b80f30176001a00ac6e30029010e2bf91470b0d005600a889e80470d3447b8465004500560a98014805b1e049484015805a088c11988fb0c1e009c44d82350f0200043a68043009a0d343a28045004e05340f98015004e05344bd404d80020ef200ac7670ba207fc00a80d8808700040168223046623ec01383bd069a010c022c00d017200c2021c001005a088c11983bd069a1e0414188fb00ee009c01ec29f006200de06580b9068500c60c48ec4805f23f4505837b143900b60008ae30779008e3a0801711ed005600a8250804328ac2cf8d5480371cdc3a1897080331d6418a401788da21d200ac015002e196c9a380dc802f09c46f785b11b99005600a865b0f9500561388e0a801f29842cf8df6801b223c918803d06d1001e17282ed0d462532000c00700021f0c00683ce800f00041b492e3079e0004747836880030004003800f03d6252c2db80150e7a1ea492e85c706c64acc1828ff2802b0004003800f1e3216dc83c874d0f1209d40cd8015002e40c4016833103f60b7c1df8ae30836010c03440158002003c2db8301000e41e44cb8a47002a009c28280d116d605242e1841b235d005e3a690790b6e09d4180894b03d60d0407d80ed256635146c9871b0a6214dc018836103c50056000800f0b6e0c040038f1920f2265c52380270a0a03440a485c308364acc2aa855d100a1ccc2048b90801f0004003800f0e7a0d9409691470b0e0bea007c001000e005c4ae800f09ae08ec0d986ad1d6622f4454925d128e0f5c39b831b09f1003e0039147002e0004003874d002a003c01180b501860c5c057840f0559005600b8001005a00a4013801500324b247538dbb0b0e006c3ed8099121e0dbc0ba40198002005c016836b003200841e7402d928e089c11c8058804300040f0837303ce005c003874d0052009c00a80211196026449480af24aa033c16140218a0a00a43ed851f0e9a13b400d82ad025a055415783650e6e04ec49b8bd3050e022c3e291ed21fe45ec8ef822123a1006600b80010e9a480c00d895f0f9d005e00b8001222e135c69c401780b600040038017003223cc1e781e705b21fac0728713224a1c5a00cc00100320d94094812d002e001c8a3858700420f3c98d85eb09760412010c2eb026100661a887370e86016c00080070032451c27c813d01b60ab200cc34d06a21cdc02d8001000e04b45f681db027a506c0e3824917a5005e00080070032008400b8339005a0d94094884b228e1d3472e82ac805b000402d801700320d8419c8c0311ee011401680cd0e821cdc3a184190042001c0a48729228e161c2f284f8805b037c45b401780b600640108001000e005c1b28129005a212c0179147055900b600083650252048c003874d132e29d48a386f50b0e119c5c18998802f006402d802106a21cdc00b4021800204b45f692c906ca24540ed835105ba031200cc05b0002001c3e7836924ba251c09187430e6e0064194833d0042106c20f805703c207242318e9080431de427c40198002497439b83690246016c3e78017800e1de439b87430dea161c27c89b9027a00da000c0170e7a497400380011d620064116823b00c60bfa00cc0170e7a49741b287310f021cec000800700fe014492f801912e21ea200cc6bf0f81005e3a680170e42443c0008019079e07b43a68017142200b40f2802104160dcc046800712ce300c9db89c50cee1d0c39b8741069a1f041e287eb084a0c3c680402d800200641e781e50042082c1b98017011a001c0f6896715c60da492e80310fd61d0c39b874106a20c3c3e0813d138a04cc00a8d01084900860008019079e) (q (ReplayFast.packedGroup 6 0x22ec006801500162a5452489d5074602fc48a803a805f066c9294023905a06da00ac00724fe002c01181110046063c00a8023805e00f44ea800b0002008c68c859b1a05008e017803d13aa000400580230abd00f6000800b107a0dec018ca0b0b3e323a017c00b005e08b4023402f8002001c00682c700161d3403e80db24a61ac41738854800f003485a8006801f157424e4007801e0d34296800f005e00c4005803f000e00040c8803c805f003c1a6852d005e00fc007834d018a0112017c00100160134691837b01ae00ba026c03f001e0d340268223012a0112026c00f1d520034003834d1d5e1e0c00080990cc2025455082b5015a0ee42ae85f70be61e6451740459d4e003a01fc74d00aa001a018d433001f002c00780010abe1ed4011c59b06f6323a007c00713aa003a010c0290191003e006800f09b6001a007c00f0e9a19f4003400f80160164007800b152a2922007c00f002b002c524400f801601640118223000e008400580010e9a119c00a803f008a00c40938aab0152003c03a805124a61194026831300b6073c3d38295234e4684216888280b7179c245807f00e100c62818b690061011605a80c1111e2aba01fc0b9111e016a018c50b029e1f7408b402381ba04bc02240219a82001a00acd0d0ac634ac6268d311a1a330c68c87610bf6051420b834b0631001e00690b50042001c96480d4800f003401080010efe0054116852d0e861cdc1a7800700ee0a5c74882e1063e0eec78d8d80802b42d400a800b1ac200c40118233046a00840968bed017e00ee01d941a80630054010800b0b0a27046b04023802a002c01087cf1ac100563a6802124a6008c005808b046a08cc35880af025a005445185c50d9a1b7438482a7128500565ba821508120d240188583231a021c00a80b110ae20342d3803e815f0d946bd83510fd9022e005804780421f3c42a40238f0218840238d39004204b401140478042011c7588f1901a9011e006874d24a61a7c1f7804701150116022925c8117002c85a80ae80470d941b482330045011e01087cf025a2fb418b82e7045a0d9471c80468107105c04540218042003200ac0151c45008601090b500162892010d0b500162154000800b131e1a1c01085ab010503761b389ab069e01dc0204045869e011206dc00b004216ac2ce8a4481ab002c42a40d38a823022063c09923a603160128094817f13fc40540b78a0e184a058c61d1e2e17ec71640af8b06119c204834900624722056c66103de234c48c829a81070dec50540799a620dec65640239c12008a03ac9e70b3e2d9a005c0010016020c00686a31e11002e03c80010106375c03a800b07fa11d40008079010601d40058405046a069c4de400b80f208d4571800a803f0f6c914400b80f208d4000808300ea375c2bd8079046a00040418075001a34ec933801f06ce012c00584dd05761b9c746401f8002020c03c823500ea34ec9338603001a1dfc3a687430e6e245400f40a9825e285c55540a587921a5203cc0790002020c34e8f09001901e600080a900f24b2405289d080f315d4054834d001a2b8c1118001010601e475782331d4e198405293850ee61d340568a95024e2aac44d925305120504233868b015e04e483088fd03324482057c513009a0fa2056c001014a12da054c00d0002020c3a6809f198e494c4e8812d07460c5c1b28e7d008d027e000848480fb1dac36f8609129e02b445185cb0cb20eec56d8307051501e60008083013e01e4054807d12f20df4341407d80023fdc03e40ad8c76031a054c00106ae01e60008083013e02a409687cf07460c5c1b2891500f102a60008b76814b0004041800d0e9a331a04fc74d013e4b2405240a78c1e1dfc3b586df1d26193a052c35f1a71028691a87f8805b1a84016409f872a00043a68055144502663308211012b4fc4258808f81960af40ee408d838e0734762407b83ba0f0a033c1c703510176289805c808f008c02380c480af223c3e1805680bb275c36d405789d61c62026cee71ca22bf4214403d994a0dec695401599ba0a945bc400d80021d3400a83ef009a35343658ae3064e02ec111800d007900fe0468cc880770174062401580ae01341a68ae3044601dc75380151706000401d8a4f046a14b43c1874d007e499436581830176033c006826f1d620c6c21485db0d6217cc22f84910916498c376818d00ce329c65186bd011d019e1bd80b71a5100fe026834d1d4e0054000803b149e1e0c3a6803f00f60c6c1af893127d2066c2788aec807f00540268ea702462b8c1198eaf02820d34000852d132e4b2402b803f24aa019c498800c80cf2b8c11a8409069a088c03b82330f060a7c1808066811f023c0b4819c811f44c489c84331f2d01ee0268ea7069a00545c180010076293c57182352592015c233858306922792033c52d00021d341408343017a03ec130806680f30d84116802386a20314011805d1af501160048987008a003201fc057000200fa02bc00100ae00ec93f8015009a4b241a68ea7149e36bc2c1816b001a4a742fa405d814202e45a44057802a1d3402687831d5e0d345718ea7132e08cc0918a74807700540268eaf069a4b244cb852d049a00ec92a8d388077005402692c9284200ea01fc07b001a01e201dc04d002a1d34244804d002a0d34296824d0e9a) (ReplayFast.packedGroup 6 0xd6c359804728b500e602a873523c500be1f5809f0e96117c3b9879900aa06942c2851c802f027c007874b08be014427a802d04aa4d5c1e7830112460ed4033831101e6125c078802f007202bc00b40398eda13fc069402f89ea248c3cb80a70f321e6c263864e802f03241c987530eee22643d893170d6a043a007c09f002e07ac4a58557001e01849ce804d0a4a02fa007c09f002e252c2ab85b70622003c1c980450e4e23c200dd42f269d005e04f801703c2079c02882a300da006c35380910672012c0398045252628c42d7802f01ae1acc05290ae805f027c02881e7049a1fac0728ea28037027c00b82a30726006c03681e103ce00bc0228039263a043c304803a8073027c00b82a3003607840f3802f0d4249cc06a402f8d4249cc017892280370e4c03680c900364ba4022401b813e005c064806d0546079c491801b07d642c404981ad01b9006e04f801703ce0a8c1e689230766093403880c90bfa01b40f08615003600e43b68541035a025429f8a29020601543598b910932025c3c380b70aaa141c01580930eee2cd402d8893113208541ae886d00a5024e1c7875480b717f43bb8b351126226410a886d0216014e433910d28b6092c023c63f01d100e600b809f03c2079c126807105460ecc49180470ee6160401c876b02ee253c5148055098e30dc0fc40398ee61604064806d0ea62cd4029809f049a2d34846401b808e128c064809f049a01b430a87331452040c02a80970342016c0a7803900361d4c858405b8e661cac39f8541016e302201cc0c900da1dcc0a7858100361d4c59a803900a70d74a269340807300e48539093211a428c839907b01ce0bc40fe83d300a5011e064809f049a01b43b98119034a01543a7876b0eda1ddc59a8581008e224c10a8d090216101a02aca290206126a00bc09f00aa016c00b83eb008a01b4478889310b2187c049835d00bd024e085805fa89a2f7a02dc3b104aa024a02ac01707d6015402280c900da4dc202ac09f049a095400b83eb0efe0f3c1d983b500a203240368067015a13d485880e3092e03740758788802f015404f805b0d422d8c04980450726005c03683af25264c74359810f0c1200ec778805f24ed043e1c793f8802f0e4c04f805b0d422d8c04980450fd6043c00b811914c5005e00b875100da4a4c3bb931d0d66224c786810b0c124fe2087c3070576175445840938d4249cc049405b80b6015673f805480b7016c022839300da1d44478889123fa3b24064405b813e1dcc033858701c630dc0b540478ea64b5c085804680ab01542d0805a808f050c3a9877711321ec4023410b86ee09a417a4047808e1c0c35a8abc81e303c40d441098936069428d41058eda150429f80b717a5040e1658dfe81ff125c9f940f3835e06ac0928b4881e3360c28d40b78292043c05b40eb8a8214fc13340e387620ed475c40679706019a05bc1ad016d024e1d883b51d72024c01785e281231a9c939404b8e62064a01dc6e10d423bc434982b10075003e04f861501c641e435080910b92172c2f180bb0126139c9478d93001e012c236840e81c7064404885c90b964cfc04985e281c302442e485cb0bc60ec4049933e80c307ac9ce84e50d4e41e49d088b90126018206fc9e31aed01f603e8074809b0134028402f8d4200bc82140dd871e4c92026c6a709ca01349d040c793d216a45ca409f813e0e0c06340db871e2e62063c38f018d01b63b9806c81af1a8473f83af075a4a4c35985e92742138440288db0d2d03563f580e511b63bc202dc05b06ee29da064c38f0285031e02789e8818b0e0c5c940c1899e1fea05fca9b071a1e3a052c69d01960c1c05240b9800e4b4a058c38f268102be1c1838f0aca2e5a056c337064a0aa4068404d876240fc0268e7e8153001c37e40a787622b3a04cc781037d024683c861080bf024402f40958eda34ca045c74b05a5021e39f80f10a3501fe0ac881c80fb1fb45f2933e80eb07ac476407187660afa001c32b0005016e81c8b9480ab0e5c9fe8a7a80a30e5c120404f8b3e2e62026c1e50da5011e5f385a1182101161c7934a807f1a342a5403d800e19da01dc46b01a100de2c69084805f1b9c37280d0804700040104015802a0e5c548401587020052010c0070f4a0e5c00382b8803f2b1c2d08ad880371d04416401587062a42006c00704be2204585400b872e4f9a003c74d000e002c1a6800d003607a4757899700160d34006801b002a14b4005834d0e9a001c0f4876b1d5e1e0c06386090212032200dc74d00161e0c003800d0ed60d3400a8eaf003616fc3a28123025a007c284852d0046002c010824c8047002c1a680070e9a029a010c74d00160d34003876b0f06419c01483b91d5e1eec92983b7004608d4053802080472b8c0054021a7e21ac40d1855d0935006e00a8007001a1dac005834d0f061d3400d89d7004a48e43a286090a5a025200dc74d000e002c757834d001a0054097812700420a2200acea70017001c93f80150016044400a800b003604b45244015801a0054003800b00021d342c48a95114e00bc02c401b80160054003803b0036008c845899706ca161c02740238076002c0ad801b917600343bf8015000e00042c488a3114e0a9c0e680370392008c1a8801b083e192c47782988047001c3a68367044608cc011403b9d3e)))) (q (q (ReplayFast.packedGroup 6 0x16dc4a581eb20f20c0400992b303a2034446480ed035e06ac38d801d0b7a000429a80e7039d00761d887ec8027004c2db830120f207ac00480fb12460d4c06885390e5e07244e184f0802716dc180907903d6002427a8d27136e39044bf81d103924acc0d58075253a125403f86690f11002606180cf017a033402f84b9097e12f42ae84e30976007c035894b03d600043d4801d1a4e01d40e3807d030a0ea41d380130ef20114396873f12c6193c34d86b100121cfc04a8501153901162ae85550b061d2c94880950e8a146c043812b07821ac2009c06b017a033c06180cd00be157400e8d2700ea12fc03e83a9076200040f5894b0b6e007c25d84e309721ccc025869b0d62004c022847124fe0022009c06b00960074693805f09c6033c06180cd0aba02f403a84bf097a01f41d484b90e661a6c358800103d6007c3b782910013038c00982370011011602585830ee2025449c9406803b01ac06681eb0f52017c2db80cf0186011c0fd800100a2252c2ab831109c6157426780810126011400e87db07e61c1c43f882708b20194445408180d603340f587a900be16dc06780c3008e07ec00f84e31d6249fc69f80b701b101ae01090b527d1007e02f80bd186e21e441080bf1b2600843be8471003e035a02fc06b004216dc959805f0b9229ba02fc05f00430084489405f8f0602f493e92b30002155c26385c30b061d2c948808100be349c04a81cf186e21e46c9409583d6144c2868d93035203fc7c1405f83d616dc93e805f00de0b840e785131b2502062db87830672205c390801c80d71d1c85a8eb10efa11c49f487eb1a7e1de404085b712c64acc0f580010f063b8c06480b511c642046ae92b90812037c0358094819330dc06b40b5800216dc0e780e91ac61ab43118d3b001209fa00dc7790e6242d43a3801b077a14e42db878903364aea00dc0b50ef21cdc75890b500360ebc2ed92b280373484498801b01960c04185871d050e176c3c985f301923a9a05ac471186e02d497187cd000e035a05ac7790efa11c40408151186e05f40d792330362004c03b88d3053102ae86782cd21bd010e93f87790efa238c39a8043246221e417b40a781de000a050c7790efa1ccc3b48d470afd026e4e580998b522a2a041c5ff0d820b4202fc0ab079d011665b837f15f500de09a813300922b8a015c4630635007e2f680430ef21cd428d4003808a000c162889f1a72000402f802b0d421a9c355815725862d34050867b043a007c088927f11ea196c01b402b8002017c07e8111003f0ddc5af4003808a227c69c8b470056000c088800f0cf5000e5a38747113e34e4022848913420fb401584d10cf6000c00f8099014219b4000808281332684199809b1475000e93f80630dda000a022c04501320dc45af409b85f20f9c465409980be001c00f837916bd02063b3876f0b0500ae04086ad00563a72040c081016a030c83c909701e500ae294802b01323b6408389c281331d243568099014e232a04cc1e7013614a4015871b01321ab416a80f1019e0c2451d8ecd01e713cc08640f18e921dec3c4407980f203c41ba8cac81e3000461240eb86ea31ca06fc0df048503a63248409092e364a073c5131ae5039612980e51ece18cc7bd40e588a2112c8724027815e214c2138e51004e053407b40e39d6a04dc0d740e18cd6198c60b40dd8dee035206dca9906ea2a0a06bc1af0356041c70340c1818210c42258f8a81ab080c12380072531034e84884930a361474a1a85ed0c2d01fe03f87f4819302cc67a40c5800e0824185807a818344b421f8f88817f001c0a840b7816e19e417986731c3502de17984ab15e102c605d8e64815f10a421380bd1239019e0338426815b2dd417e40958a922622049c095158500ae114802b047a174a00ec01d012501ce2da809680e301c403940a793be1e22052c5770375024e0498aee812f1d6c9e58975273d01a641b868f00d22a3204ac38b17ad024e1c58c1c809b198c02640918d7a1b12042c5a917d1020e69c805f160e4b0c357809b0436030422d407380e62ab2038c39100e101ce1c38a7e80e30e2c5df406d8b3229e2033c2ef055d00de35a803680c30fcc0eb405b843a197c041405587e61c34382404d809a173a029c5b5037901364318194808f03ec06884e30681007e00f85990b362b22022d3db26cd01064e68aa6807716944f9403980820a745c28986805f16845f3401ba7d20f0c0e88942802f095c963400f800219bc04f800f002e16dc1958050802f02c42cc802e801f027c0078051007216dc4a58969148e0c442ab839300ea07241c780c5002e15dc03e84d50762006a00bc00f071e005a01cc0b1001e0e3c2d180c4802f0e0c35c400f813e003c01c8017129600b42ab839301924ba4070804480731d2c9c6818b0bb2014473f81e1171a0f12017c38301b5005e007802d002e01141c980c90aea4ba200bc09f002e0784007874b08be014427a8255005a18541d98923007202bc01740398e960412017c09f001e1d2c22f805109ea095449183b3002e078401680c9005e05dc01c83eb01ba42c201cc94f098e1dac514810300aa042404b873f1136095c042402f813e1d2c22f8173019217f43b987530eee42c459a889311320fac10a886d10ce00bc01c8097034a146c46684f70e6a443444490af0496) (q (ReplayFast.packedGroup 6 0x42d493f8779193a325439887330e9e1da463c80011736007464985fb00362c7c03183ed1932315c35e88f8803b000c6a386d48037087402d86370d8232641f78c96802f001c5cd40138672104a007c00518ce13b2004c0050006003c2d285a30012004c6a4401589b20242009cd47080211fc043400993f6002400e400f800a000c2d185a50b32003c0098b5924fe1de4398801518b231ec64f90811342328c0268ca0802b0014001927f16b242d400a85a318c6314c62d85b50cbe105c04b805318ba150c62f4015800a000c3bc873124fe2d642cc9081134232346448c77009a322a009c599191d003e3b9838f00420074007801301720052009c4d71731004626c866b0431002673a8d46800b007c0028eb1004e25540028eb1003e009c010800d148e002400e801110f242442d4801680230014758801f004e00840068a470012004c00d801102fe0cac0f2829f0542080403b8259045e1dbc06885c308420a4401f840904d9006e00980051d62007c0138021001a291c004801b02fe0cac23d920503ca0a7c150820100ee0964068855d0b86108414887c1039e240c0a4401b80523ac400d802d06ea32dc0158ca4805b006c0148eb1183a30bc015c66b005626dc0f281cd01b100ae2e1829100b1006e52383cf053e0a840f2830b249e0804068855d196610840e7401781d62fa2009c027000a3ac4010801f001a291c0048749046200443cf80a5105e04d43f9401190fa0074051801701120044009909106aa05840b6836f1e71005e9b08bd680270044848857706aa0dbc7a3815d206500464178626801b01445b0805101b500160068001004e006c0048013001a00ac1ba837f124a2fe45418145000a2c3c0bf832b00c626540e08c2f1866004404585630ec630bc0a18ec91156210c2b08c0680232fa441781350ab641a483990750dfe17b483840058056009c00983750012007404282c50056009c009837517f205141bf8a830036002400e803101de30740088813185e005c00282c50cd62cdc02090df01560b2486d802d0fc1005e3d3829f002e0a82008c009001a004c0158375004e2fe42b1801b01de30740a2837f15060cdc19c8c2f00724d4c3d3809d01a60044201814d0cd6094a01cc01300560dd4013800d06fe2a0c19c8c2f003603bc60e8bf9028a001401c8a130cd6440201cc01300560dd4013800d06fe2a0c19c8c2f066e30745fc8145001200743358041008a41d40b28163032e3de486490b7052a44440f2811500710116004805d10f2094c2f680d88083071c0e08daf02dd0016015802700260dd45fc81450cd640d46628daf1e92059400240318026009c0158375001228b400e402b804e0024009803080530ce440940278012027a00dc0090026007400d8027000e00a41c7804e8053009c003801b0012004c00e8ba5023600ac09a888d190201e42c1841700524272015c00900260074013800700362e9408d8c8100f2003403384170056427c331865f196e329419c88e31b42104c27592308057004c03c801b1902105c2b18009004e001c033800d1b5e00ac289804111c6073c65b85ed0cc60362020c027001a291c43c402ba1da05740ac8feb25c644d2013c01b0026007c0288b3b1531007e000800c8037004c006837507060dfc00d80011505006e1ba83830026001c5fc814500f2002400e800d0ac6105c00f8067004e006c0b2802b050a4c1c8788cc51fdd00ae00380630672238c43e8813186e33145eb80892059009e004800700f22fe420b801f00ce36bc87890ed27564c1c2898c2f2772238c3528056803701e40038bf9082e006c84f88e3260e30ba00fc583105e04d4013909c803b00741ba838306fe27dc00389d8803b282c1c7839713d2001c4e54013801a0024238927f0ef2000439981350026007450289ff13fa27a420b811f071600a44e5909f0cc6197c5048a030672238c8b38821082500760098471003a16a4632401da4fe11c4009801d0b5231b200ec00d24fe00040048471026a004c00f802b003a105c014909f0cc640da014c853015e394421484271e46033c0668029029e098c13c80e502ba26b42218f54805711c400680010026007c93f8009026a00ac5cf8b9714e6199c20b8065213e02bc7b0402b8716026200ec0630012000409a833911c6204c61b80af003a2c5c58d8b1916460fc420b88c12129007e08e811b1729007619c8813000a02246298c5b082e427c847865f059a0b2462c9083211237b4412822500d1006e0578cc520d9004e0048471001a00041ba86ea801b00240108471001a001c009837b06fe0102009c00d000e026c1c8882a801b00344158387018d00361ba837b13d616a45da40098026008400e80bb003e223c75880cb029e00243bc876708521cc43be801b0bce17b485a80d903fe00ac003831b001a011402383911526198c0808709152d011e5438667188d01161bd837f155a198c0808709156100ae015804506f6177c5e34045972e2e9c2dc8b9880570dd41c38c3f189e16e4620401f80260084758801d0196053c05d87790e6e002400d877d0bda1d9c92e801f0f2601c4037866701b1007e00980210ef21cdc92e80090efa006c2f68471003e0324150401f8602007600480130042006c3be8779216a1cc42f6874707860ef449881830f1200ac0cd40138012) (ReplayFast.packedGroup 5 0x14ba008c00906ea0e0c00680270ef21d943b4874f24fe002c1bd8bbf176e2f1c0a285b5082e14bc423800f915e1e42001c00f001600241ba837b00062f0c1c1800d00222ef400a90b5178d005633584d9003249fc5df40118bba42d45e380a7177e00542d98bb8801f002c004837506f62ecc001c00b0bba00241ba8383001a49fc0088779216a1cc43b480a1002e000c00784d90036008470f802c8043309c0218663082e050c01991d08037168c5e540038006002a00bc00b00120dd496d401180120dd41c1800d24fe002c0088c1b1846005c5ea80290b4e2fdc5ac8be6802f00241ba8383001a005c00883b1175e1dfc93f8c23001600e40a1801b17ee205469f8145082e0fb45868173007d006e5ac802e802f002c00483750706003493f8011184600c40108bf71836197c014807300362f52008c00906ea0e0c006927f0016004460b8017183e00542d98bfe802f00241ba8383001a49fc0088c170016008440a8d3f17e2051400b401180120dd41c1800d216a004200bc4d90bba105c02690eb028626842764011806a0044005800906ea0e0c006927f09b2168400b8b590076309c5fd80430052050c4d08bd8807749fc00c803a802f2f8c00c8bea802300241ba8383001a49fc0058017028616840088b5917c621745f5401180861d7442e80110b6a2fca021cc27009a2fea01ac00906ea0e0c006927f01c1005e0048375070600344d0927f0016177426c84ed0b42005c02185a30069010e5f98bfb00c22f2a00bc00906ea0e0c00689a124fe002c28f8145002e010c8758417005b00b45e840439dc6488c87e404180120dd401b806d00150086005800906ea0e0c00685dd004100fe15290d6807300241ba83831342003201bc37f001100d65ac8bc88063000461840038bba000a016c5a30015008e85a80228057041c01a819f006d00563ac8014803f030400f40298cbe0152013c55700120e0c1ba877d001900865ac8002803f44dc89784331f29006e4d08142801b008400d800c803b0084006c0010019006e00280071826001c98940179b5e50d40c0400b80120014005837507060dfc609800715d1002e00583750011004e3bc873324fe001419c88e303721f6407a804309dd002e00287790efa1da42bf800b000a00241bd8bbb24fe0dfc53d801711c61de43b48bef028a1ccc3988c0d198a02bc20b90f10cbe302c6a3800f0025005e00290b500163054004927f181a304435e87790ed22fbc0a284170cc634fc8788f232209002e0038009000a0dec1bf80011551002600280090016326c00d8cbb18862e6c1c88007151d002e1c780170015006e00480050e8e))) (q (ReplayFast.packedGroup 4 0x44ca005c00d00120d343c180010046001c92e8ea70092002c3be8471002a00941478a1b07563b1416d82b3011d002e006834d24ba3a9c02487830002008c27680b1036a01ec007831a801302a41a680230002023496480110016008406c8013131210c42258fb11ede0db40044013801a0d3492e80190ed24b247578783002e11d4009401981520d340118001011a4b24010816b000a15fa008c00d228e00341a6925d1d4e0124000800b1d5e008c00c87670852214c067807b00220b6c4fa40198f06006400e801b1a9603342b78d90805700a4899913b087e3e3a014c029087210dc7ca40299f16114489b4027804633d2005c02300150086000834d1d4e00ac67a401380263c5200ec0130959006e00986428033004c749401780260f6a006c00d003900563c480138e9a000a008c0dd0fc1003e16d80d4801b001c001400b869a0312001c00906ea0e0c006800324fe010400888e300c61de43b287690016177400980af198a050c00a8017028a003c6138b111762105c15290d716ae02b200bcbf317f62c140418ba8802b018c12688ad1cfd003e005800906ea0e0c00687790e9e16d400a800f00120dd41c1800d004e49fc42385611801005600585b5001205141ba80110706003400180410026050c01387790e9e4f2c4558843082e) (q (ReplayFast.packedGroup 2 0xef40038ea70f9a3a9c1a68001000a002401380f9016500260028011001a002c004834d0f06003c3bc873321aa004c23890310079004e00480370002001c0c3400f801e002a008c00b0022007c015800f892227d2005c00b000b0014004803700220d340008023000e023405481f3030e03640148f8f087e) (ReplayFast.packedGroup 0 0x180010046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35808 : (runProg 6 (evenMask 217) (s35808,get4 s35808 0) p35808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h64 h76 h91 h94 h95 h100 h109 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s35808 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R Z6876 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4959 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5392 u109 109),Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,Z7087,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z984 28),Z5084,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1928,(R Z5479 u91 91),Z1928,Z1928⟩,⟨Z2735,Z6128,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z392 1),Z4236,(R Z7288 u116 116),(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5194,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2117 121),Z5614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6508,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z626,Z4598,Z7637,Z626⟩,⟨(R u28 Z1403 28),Z5305,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2291 u76 76),(R Z5764 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6772,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z6897,(R u65 Z29 65)⟩,⟨Z888,(R Z5004 u109 109),Z888,Z888⟩,⟨Z1808,Z5408,Z1808,Z1808⟩,⟨Z2596,Z5857,Z2596,Z2596⟩⟩,⟨⟨Z296,Z3868,Z7158,Z296⟩,⟨(R (R Z1022 u92 92) u116 116),Z5110,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1976 u110 110),(R Z5495 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2806 126),Z6224,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z465,Z4300,(R Z7393 u116 116),Z465⟩,⟨Z1210,(R Z5216 u91 91),Z1210,Z1210⟩,⟨Z2194,Z5635,Z2194,Z2194⟩,⟨(R u57 Z2946 57),Z6656,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z680,Z4662,(R Z7710 u116 116),Z680⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5323 u91 91),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5782,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3319,Z6799,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z6954,(R u65 Z65 65)⟩,⟨Z911,(R Z5032 u109 109),Z911,Z911⟩,⟨(R u36 Z1829 36),(R (R Z5435 u91 91) u109 109),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2651,Z5968,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z4082,Z7196,(R u71 Z325 71)⟩,⟨Z1074,Z5145,Z1074,Z1074⟩,⟨(R u71 Z2016 71),Z5517,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z6300,Z2836,Z2836⟩⟩,⟨⟨(R u12 Z499 12),(R Z4352 u91 91),Z7493,(R u12 Z499 12)⟩,⟨Z1231,Z5266,Z1231,Z1231⟩,⟨Z2226,Z5714,Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z6723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4716,Z7803,(R u71 Z736 71)⟩,⟨(R u95 Z1603 95),Z5348,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨Z2427,Z5798,Z2427,Z2427⟩,⟨Z3384,Z6821,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3783,(R Z7032 u116 116),Z141⟩,⟨(R Z968 u91 91),Z5054,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1893,(R Z5462 u91 91),Z1893,Z1893⟩,⟨Z2671,Z6032,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z341 7),Z4162,Z7265,(R u7 Z341 7)⟩,⟨Z1118,(R Z5170 u109 109),Z1118,Z1118⟩,⟨Z2059,Z5578,Z2059,Z2059⟩,⟨Z2863,Z6428,Z2863,Z2863⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4516,Z7552,(R u28 (R u12 Z556 12) 28)⟩,⟨Z1322,(R Z5287 u109 109),Z1322,Z1322⟩,⟨(R u36 Z2250 36),Z5736,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u57 Z3033 57),(R Z6746 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z787,(R Z4929 u109 109),(R Z7842 u116 116),Z787⟩,⟨(R u65 Z1700 65),Z5376,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,(R Z5824 u109 109),Z2463,Z2463⟩,⟨Z3491,Z6860,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R Z6883 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4963 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),(R Z5396 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2544 121),Z5845,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z267,Z3835,Z7111,Z267⟩,⟨(R u28 Z988 28),(R Z5091 u91 91),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1951,(R (R Z5483 u91 91) u109 109),Z1951,Z1951⟩,⟨(R (R Z2744 u54 54) u61 61),Z6172,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4249,Z7301,(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5201,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u109 109),Z5618,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2907,Z6524,Z2907,Z2907⟩⟩,⟨⟨(R Z647 u109 109),Z4616,Z7661,(R Z647 u109 109)⟩,⟨(R u28 Z1407 28),Z5309,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u46 Z2296 46),Z5768,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6785,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,Z6901,(R u65 Z33 65)⟩,⟨Z897,Z5009,Z897,Z897⟩,⟨(R Z1816 u100 100),Z5412,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2610 u116 116),Z5862,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R Z7165 u116 116),(R u7 Z304 7)⟩,⟨Z1041,Z5120,Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z5499 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),Z6240,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z483,(R Z4326 u91 91),Z7428,Z483⟩,⟨Z1217,(R Z5221 u91 91),Z1217,Z1217⟩,⟨Z2210,Z5639,Z2210,Z2210⟩,⟨(R u121 Z2950 121),Z6672,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4674,Z7718,(R (R Z701 u94 94) u110 110)⟩,⟨(R u95 Z1487 95),Z5331,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5786,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3324,(R Z6804 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,Z6976,(R u65 Z69 65)⟩,⟨Z916,Z5036,Z916,Z916⟩,⟨(R u36 Z1833 36),(R Z5439 u91 91),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2657,Z5984,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z4096,(R Z7200 u116 116),(R u71 Z329 71)⟩,⟨Z1079,Z5150,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5540,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z6332,Z2848,Z2848⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4360 u91 91),Z7507,(R (R Z540 u76 76) u91 91)⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,Z5718,Z2234,Z2234⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6729 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4905,(R Z7813 u116 116),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u28 Z1623 28),Z5363,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2435,Z5806,Z2435,Z2435⟩,⟨Z3390,Z6825,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3800,Z7042,(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z972 28),(R Z5065 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1898,(R Z5466 u91 91),Z1898,Z1898⟩,⟨Z2677,Z6052,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z361 71),Z4172,(R Z7270 u116 116),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z5176,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,Z5584,Z2072,Z2072⟩,⟨Z2868,(R Z6444 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4526,(R Z7576 u116 116),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5291 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u36 Z2256 36),Z5741,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u121 Z3047 121),Z6752,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z799,(R Z4937 u91 91),(R Z7846 u116 116),Z799⟩,⟨Z1706,Z5380,Z1706,Z1706⟩,⟨Z2487,(R Z5828 u109 109),Z2487,Z2487⟩,⟨Z3505,Z6864,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z6887,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4975,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,Z5400,Z1763,Z1763⟩,⟨(R u121 Z2551 121),Z5849,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z287,Z3858,Z7122,Z287⟩,⟨Z999,(R Z5096 u91 91),Z999,Z999⟩,⟨Z1962,(R (R Z5487 u91 91) u109 109),Z1962,Z1962⟩,⟨Z2761,Z6184,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),Z4272,Z7329,(R u65 Z428 65)⟩,⟨Z1182,Z5207,Z1182,Z1182⟩,⟨Z2171,(R Z5626 u109 109),Z2171,Z2171⟩,⟨(R (R Z2925 u116 116) u128 128),Z6620,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z652,(R Z4633 u109 109),Z7668,Z652⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5314 u91 91),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u46 Z2304 46),Z5772,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6789,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z6912,(R u1 Z40 1)⟩,⟨Z903,Z5014,Z903,Z903⟩,⟨(R u36 Z1821 36),Z5416,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2619,Z5866,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z316 7),Z3886,Z7182,(R u7 Z316 7)⟩,⟨Z1051,Z5124,Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R Z5503 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2821,Z6264,Z2821,Z2821⟩⟩,⟨⟨(R Z487 u76 76),(R Z4336 u91 91),Z7467,(R Z487 u76 76)⟩,⟨Z1222,Z5234,Z1222,Z1222⟩,⟨Z2216,Z5645,Z2216,Z2216⟩,⟨(R u121 Z2954 121),Z6692,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z705,Z4684,Z7723,Z705⟩,⟨(R u95 Z1583 95),Z5339,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2402,(R Z5790 u109 109),Z2402,Z2402⟩,⟨Z3335,Z6811,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,Z6987,(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z5041,Z940,Z940⟩,⟨(R u36 Z1837 36),(R Z5454 u91 91),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2661 u116 116),Z6006,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4116,Z7220,(R u71 Z333 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5156,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u36 Z2036 36),Z5548,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2854,Z6360,Z2854,Z2854⟩⟩,⟨⟨(R u12 Z547 12),(R Z4392 u109 109),Z7517,(R u12 Z547 12)⟩,⟨(R u121 Z1271 121),Z5276,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2239,(R Z5728 u109 109),Z2239,Z2239⟩,⟨(R u57 Z3019 57),Z6736,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4911,(R Z7825 u116 116),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1659,Z5368,Z1659,Z1659⟩,⟨(R Z2448 u109 109),Z5815,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3437,Z6833,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3806,Z7048,(R (R Z193 u76 76) u100 100)⟩,⟨Z976,Z5072,Z976,Z976⟩,⟨(R Z1919 u109 109),(R Z5470 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2681,Z6080,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z365 71),Z4180,(R Z7276 u116 116),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5184,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u100 100),Z5602,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2875,Z6468,Z2875,Z2875⟩⟩,⟨⟨Z599,Z4548,Z7607,Z599⟩,⟨(R u28 Z1395 28),Z5295,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z5754,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨(R Z3069 u91 91),Z6758,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R Z806 u76 76),Z4945,(R Z7851 u116 116),(R Z806 u76 76)⟩,⟨(R u36 Z1723 36),Z5384,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5832 u109 109),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3521,Z6868,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z6893,(R u65 Z25 65)⟩,⟨Z877,(R Z4983 u109 109),Z877,Z877⟩,⟨Z1791,Z5404,Z1791,Z1791⟩,⟨(R (R Z2581 u54 54) u58 58),Z5853,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3862,Z7147,Z292⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5100 u91 91),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1971 u110 110),(R Z5491 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2770,Z6208,Z2770,Z2770⟩⟩,⟨⟨Z440,(R Z4284 u109 109),Z7380,Z440⟩,⟨Z1204,(R Z5212 u91 91),Z1204,Z1204⟩,⟨Z2186,(R Z5630 u109 109),Z2186,Z2186⟩,⟨(R (R Z2930 u116 116) u128 128),Z6640,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4644 u109 109),(R Z7683 u116 116),(R u46 Z661 46)⟩,⟨Z1447,(R (R Z5319 u91 91) u109 109),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5777,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u95 Z3256 95),Z6793,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,Z6920,(R u1 Z45 1)⟩,⟨Z907,Z5019,Z907,Z907⟩,⟨(R u36 Z1825 36),(R Z5430 u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2631,Z5956,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z320 71),(R Z4062 u91 91),Z7189,(R u71 Z320 71)⟩,⟨Z1067,Z5141,Z1067,Z1067⟩,⟨(R u71 Z2007 71),(R Z5507 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2828,Z6276,Z2828,Z2828⟩⟩,⟨⟨(R Z492 u76 76),(R Z4344 u91 91),Z7473,(R Z492 u76 76)⟩,⟨Z1226,Z5241,Z1226,Z1226⟩,⟨Z2222,(R Z5709 u109 109),Z2222,Z2222⟩,⟨(R u121 Z2958 121),Z6714,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4698,Z7731,(R u7 Z716 7)⟩,⟨(R u95 Z1595 95),(R Z5344 u109 109),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2413,(R Z5794 u109 109),Z2413,Z2413⟩,⟨Z3373,Z6815,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R Z7014 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z5048,Z950,Z950⟩,⟨(R u36 Z1844 36),(R Z5458 u91 91),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2665,Z6020,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),(R Z4132 u91 91),Z7232,(R u7 Z337 7)⟩,⟨Z1108,(R Z5165 u109 109),Z1108,Z1108⟩,⟨(R u36 Z2047 36),(R Z5561 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2858,Z6404,Z2858,Z2858⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4448,Z7541,(R u28 (R u12 Z552 12) 28)⟩,⟨Z1288,Z5280,Z1288,Z1288⟩,⟨(R u36 Z2244 36),Z5732,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z3029 57),Z6742,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z770 12),Z4919,(R Z7830 u116 116),(R u12 Z770 12)⟩,⟨(R u65 Z1692 65),Z5372,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2452,(R Z5820 u109 109),Z2452,Z2452⟩,⟨Z3449,Z6856,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,Z7062,(R u7 (R u1 Z207 1) 7)⟩,⟨Z980,(R Z5080 u109 109),Z980,Z980⟩,⟨(R Z1923 u109 109),(R Z5474 u91 91),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u36 Z2685 36),Z6104,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u71 Z369 71),Z4216,Z7280,(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5189,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5609 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2884,Z6484,Z2884,Z2884⟩⟩,⟨⟨Z615,Z4582,Z7623,Z615⟩,⟨(R u28 Z1399 28),Z5301,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2271,Z5760,Z2271,Z2271⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z6762 u116 116),(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z811,(R Z4953 u91 91),Z811,Z811⟩,⟨Z1729,Z5388,Z1729,Z1729⟩,⟨Z2507,(R Z5836 u109 109),Z2507,Z2507⟩,⟨Z3528,(R Z6872 u116 116),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3548,Z6878,(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R Z4960 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5393 u109 109),Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z5842,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z247,Z3830,Z7088,Z247⟩,⟨(R u28 Z985 28),Z5086,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1931,(R Z5480 u91 91),Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),Z6146,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4240,Z7291,(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z5198,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6512,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z628,Z4602,Z7639,Z628⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5306,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5765 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6773,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z6898,(R u65 Z30 65)⟩,⟨Z892,Z5005,Z892,Z892⟩,⟨(R Z1813 u100 100),Z5409,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2605,Z5858,Z2605,Z2605⟩⟩,⟨⟨Z297,Z3875,Z7159,Z297⟩,⟨Z1023,Z5112,Z1023,Z1023⟩,⟨Z1977,(R Z5496 u91 91),Z1977,Z1977⟩,⟨(R u126 Z2807 126),(R Z6228 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z472,Z4306,(R Z7397 u116 116),Z472⟩,⟨Z1212,(R Z5217 u91 91),Z1212,Z1212⟩,⟨Z2198,Z5636,Z2198,Z2198⟩,⟨(R u57 Z2947 57),Z6660,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z683,Z4666,Z7712,Z683⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5324 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5783,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3320,Z6800,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z6955,(R u65 Z66 65)⟩,⟨Z912,(R Z5033 u109 109),Z912,Z912⟩,⟨(R u36 Z1830 36),(R Z5436 u91 91),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2652,Z5970,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z4084,Z7197,(R u71 Z326 71)⟩,⟨Z1075,Z5146,Z1075,Z1075⟩,⟨(R u71 Z2018 71),Z5519,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2837,Z6304,Z2837,Z2837⟩⟩,⟨⟨(R u12 Z500 12),(R Z4354 u91 91),Z7495,(R u12 Z500 12)⟩,⟨Z1232,Z5268,Z1232,Z1232⟩,⟨Z2228,Z5715,Z2228,Z2228⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4722,(R Z7806 u116 116),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 (R Z1604 u91 91) 95),Z5349,(R u95 (R Z1604 u91 91) 95),(R u95 (R Z1604 u91 91) 95)⟩,⟨Z2432,Z5799,Z2432,Z2432⟩,⟨Z3385,Z6822,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3784,Z7037,(R u36 Z160 36)⟩,⟨(R Z969 u91 91),(R Z5058 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1894,(R Z5463 u91 91),Z1894,Z1894⟩,⟨(R u36 Z2672 36),Z6036,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z342 7),Z4166,Z7266,(R u7 Z342 7)⟩,⟨Z1121,(R Z5171 u109 109),Z1121,Z1121⟩,⟨Z2064,Z5580,Z2064,Z2064⟩,⟨Z2864,Z6432,Z2864,Z2864⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4520,(R Z7559 u116 116),(R u28 (R u12 Z558 12) 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5288 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z5737,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨(R u57 Z3034 57),Z6748,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z788,Z4932,Z7843,Z788⟩,⟨(R u65 Z1701 65),Z5377,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u46 Z2469 46),(R Z5825 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3498,(R Z6861 u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,Z6884,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z4964 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z5397,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2547 121),Z5846,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z268,Z3837,Z7112,Z268⟩,⟨Z989,(R Z5092 u91 91),Z989,Z989⟩,⟨Z1953,(R (R Z5484 u91 91) u109 109),Z1953,Z1953⟩,⟨Z2755,Z6174,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z422 65),Z4252,(R Z7305 u116 116),(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5203,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2160 u58 58),Z5621,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2908,(R Z6528 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R Z649 u109 109),Z4618,Z7662,(R Z649 u109 109)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z5310,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u46 Z2297 46),Z5769,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3211,Z6786,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3658,Z6909,(R u65 Z34 65)⟩,⟨Z899,Z5010,Z899,Z899⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨Z2611,Z5863,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z308 7),Z3883,Z7173,(R u7 Z308 7)⟩,⟨Z1044,Z5121,Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z5500 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),Z6244,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,(R Z4330 u91 91),Z7438,Z484⟩,⟨Z1219,(R Z5227 u109 109),Z1219,Z1219⟩,⟨Z2212,Z5641,Z2212,Z2212⟩,⟨(R u121 Z2951 121),Z6680,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4676,Z7719,(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1498 u94 94),Z5335,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5787,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3326,Z6806,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,Z6978,(R u65 Z70 65)⟩,⟨Z917,Z5038,Z917,Z917⟩,⟨(R u36 Z1834 36),(R Z5440 u91 91),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2658,Z5988,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z4100,Z7201,(R u71 Z330 71)⟩,⟨Z1082,Z5151,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5541,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2851,Z6340,Z2851,Z2851⟩⟩,⟨⟨(R Z541 u76 76),(R Z4362 u91 91),Z7508,(R Z541 u76 76)⟩,⟨(R u57 Z1248 57),Z5273,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,(R Z5725 u109 109),Z2236,Z2236⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6731,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4906 u91 91),(R Z7817 u116 116),(R u71 Z746 71)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5364,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2437,Z5807,Z2437,Z2437⟩,⟨Z3415,(R Z6827 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3801,Z7045,(R Z190 u100 100)⟩,⟨Z973,Z5068,Z973,Z973⟩,⟨Z1900,(R Z5467 u91 91),Z1900,Z1900⟩,⟨(R u36 Z2678 36),Z6056,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z362 71),Z4174,Z7273,(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),Z5178,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2076,Z5598,Z2076,Z2076⟩,⟨Z2869,Z6448,Z2869,Z2869⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z4528,Z7582,(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1343 28),Z5292,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u36 (R u12 Z2257 12) 36),Z5748,(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨(R u121 Z3055 121),Z6753,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z800,Z4939,Z7847,Z800⟩,⟨Z1712,Z5381,Z1712,Z1712⟩,⟨Z2489,(R Z5829 u109 109),Z2489,Z2489⟩,⟨Z3506,Z6865,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z6888,(R u65 Z22 65)⟩,⟨Z859,Z4976,Z859,Z859⟩,⟨(R Z1764 u100 100),Z5401,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2556,Z5850,Z2556,Z2556⟩⟩,⟨⟨Z288,Z3859,Z7124,Z288⟩,⟨Z1002,(R Z5097 u91 91),Z1002,Z1002⟩,⟨Z1963,(R Z5488 u91 91),Z1963,Z1963⟩,⟨Z2766,Z6188,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z430 65),Z4274,Z7337,(R u65 Z430 65)⟩,⟨Z1197,(R Z5208 u91 91),Z1197,Z1197⟩,⟨Z2177,(R Z5627 u109 109),Z2177,Z2177⟩,⟨(R (R Z2926 u116 116) u128 128),Z6628,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R Z4636 u109 109),Z7673,Z653⟩,⟨(R u28 Z1412 28),(R Z5316 u91 91),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2308,Z5773,Z2308,Z2308⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6790,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z6913,(R u1 Z41 1)⟩,⟨Z904,Z5015,Z904,Z904⟩,⟨(R u36 Z1822 36),Z5417,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2620,Z5868,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z317 7),(R Z3915 u91 91),Z7183,(R u7 Z317 7)⟩,⟨Z1058,Z5125,Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R Z5504 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z6268,Z2825,Z2825⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4338 u91 91) u109 109),Z7469,(R Z488 u76 76)⟩,⟨Z1223,Z5237,Z1223,Z1223⟩,⟨Z2217,Z5648,Z2217,Z2217⟩,⟨(R u121 Z2955 121),(R Z6704 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4686,(R Z7725 u116 116),(R u7 Z707 7)⟩,⟨(R u95 Z1588 95),Z5341,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2404,(R Z5791 u109 109),Z2404,Z2404⟩,⟨Z3337,Z6812,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,Z6988,(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z5043,Z942,Z942⟩,⟨(R u36 Z1838 36),(R Z5455 u91 91),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2662 u116 116),Z6008,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z334,Z4126,Z7221,Z334⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5157 u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u36 Z2041 36),Z5549,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2855,Z6380,Z2855,Z2855⟩⟩,⟨⟨(R u12 Z548 12),Z4396,Z7518,(R u12 Z548 12)⟩,⟨(R u121 Z1279 121),(R Z5277 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,(R Z5729 u109 109),Z2240,Z2240⟩,⟨(R u57 Z3020 57),Z6737,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z758,(R Z4913 u109 109),Z7826,Z758⟩,⟨(R u1 Z1666 1),Z5369,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u109 109),(R Z5817 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3441,Z6834,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,Z7049,(R u7 (R u1 Z195 1) 7)⟩,⟨Z977,(R Z5073 u91 91),Z977,Z977⟩,⟨Z1920,(R Z5471 u91 91),Z1920,Z1920⟩,⟨(R u36 Z2682 36),Z6084,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u71 Z366 71),Z4182,Z7277,(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5185,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u100 100),Z5605,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2876,Z6472,Z2876,Z2876⟩⟩,⟨⟨Z602,(R Z4560 u109 109),Z7608,Z602⟩,⟨(R u28 Z1396 28),Z5296,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u12 Z2261 12),Z5757,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3071,Z6759,Z3071,Z3071⟩⟩,⟨⟨(R Z807 u76 76),Z4947,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z1724 36),Z5385,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5833 u109 109),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3522,Z6869,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z6894,(R u65 Z26 65)⟩,⟨Z879,Z4984,Z879,Z879⟩,⟨Z1802,Z5405,Z1802,Z1802⟩,⟨(R (R Z2582 u54 54) u58 58),Z5854,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3863,Z7153,Z293⟩,⟨(R Z1019 u116 116),(R Z5101 u91 91),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1972 u110 110),(R Z5492 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2771,Z6210,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z452 12),Z4286,(R Z7381 u116 116),(R u12 Z452 12)⟩,⟨Z1205,(R Z5213 u91 91),Z1205,Z1205⟩,⟨(R Z2187 u110 110),(R Z5631 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2939 57),Z6644,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z663,(R Z4646 u109 109),Z7705,Z663⟩,⟨Z1464,(R Z5320 u91 91),Z1464,Z1464⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5778,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u95 Z3257 95),Z6794,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z6926,(R u65 Z62 65)⟩,⟨Z908,(R Z5029 u109 109),Z908,Z908⟩,⟨(R u36 Z1826 36),(R Z5432 u91 91),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2632,Z5960,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),(R Z4064 u91 91),Z7190,(R u71 Z321 71)⟩,⟨Z1070,Z5142,Z1070,Z1070⟩,⟨(R u71 Z2010 71),(R Z5508 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2829,Z6284,Z2829,Z2829⟩⟩,⟨⟨Z493,(R Z4346 u91 91),(R Z7481 u116 116),Z493⟩,⟨Z1227,Z5258,Z1227,Z1227⟩,⟨Z2223,Z5710,Z2223,Z2223⟩,⟨(R u121 Z2959 121),Z6717,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4700,Z7798,(R u7 Z720 7)⟩,⟨(R u95 (R Z1600 u91 91) 95),Z5345,(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,⟨Z2417,(R Z5795 u109 109),Z2417,Z2417⟩,⟨Z3375,(R Z6816 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,Z7022,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u91 91),Z5051,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1871,(R Z5459 u91 91),Z1871,Z1871⟩,⟨Z2667,(R Z6024 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z338 7),Z4146,(R Z7236 u116 116),(R u7 Z338 7)⟩,⟨Z1109,(R Z5167 u109 109),Z1109,Z1109⟩,⟨(R u36 Z2049 36),Z5569,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2859,Z6408,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z553 12),Z4460,(R Z7544 u116 116),(R u12 Z553 12)⟩,⟨(R u28 Z1290 28),Z5283,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u12 Z2246 12),Z5733,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u57 Z3030 57),Z6743,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4922 u91 91),Z7831,(R u12 Z771 12)⟩,⟨(R u65 Z1694 65),Z5373,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u109 109),(R Z5821 u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3470,Z6857,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3826,Z7064,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z981 28),Z5081,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1924,(R Z5475 u91 91),Z1924,Z1924⟩,⟨(R u36 Z2686 36),Z6108,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4221 u109 109),Z7283,(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z5190,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,(R Z6488 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z620,Z4584,(R Z7625 u116 116),Z620⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5302,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2274,(R Z5761 u109 109),Z2274,Z2274⟩,⟨(R (R Z3120 u92 92) u128 128),Z6763,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4955 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5389,Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R Z5837 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z6873,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z6879 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4961 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5394 u109 109),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z5843,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z262,Z3832,Z7089,Z262⟩,⟨Z986,Z5087,Z986,Z986⟩,⟨(R u46 Z1933 46),(R (R Z5481 u91 91) u109 109),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6148,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),Z4246,(R Z7292 u116 116),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5199,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5616,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6516,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z631,Z4610,(R Z7641 u116 116),Z631⟩,⟨(R u28 Z1405 28),Z5307,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5766 u109 109),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u126 Z3197 126),(R Z6777 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z6899 u116 116),(R u65 Z31 65)⟩,⟨Z894,Z5006,Z894,Z894⟩,⟨(R Z1814 u100 100),Z5410,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2607 u116 116),Z5859,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z298,Z3880,Z7160,Z298⟩,⟨Z1032,Z5114,Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5497 u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),Z6232,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z473,Z4308,Z7405,Z473⟩,⟨Z1213,(R Z5218 u91 91),Z1213,Z1213⟩,⟨Z2200,Z5637,Z2200,Z2200⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6664,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z689,Z4668,Z7713,Z689⟩,⟨(R u95 Z1484 95),(R Z5325 u91 91),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5784,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3321,Z6801,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R Z6957 u116 116),(R u65 Z67 65)⟩,⟨Z913,(R Z5034 u109 109),Z913,Z913⟩,⟨(R u36 Z1831 36),(R Z5437 u91 91),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2655,Z5972,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z4088,Z7198,(R u71 Z327 71)⟩,⟨Z1076,Z5148,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5537,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2839,Z6308,Z2839,Z2839⟩⟩,⟨⟨(R u12 Z503 12),(R Z4356 u91 91),(R Z7499 u116 116),(R u12 Z503 12)⟩,⟨Z1233,(R Z5269 u109 109),Z1233,Z1233⟩,⟨Z2232,Z5716,Z2232,Z2232⟩,⟨(R u121 Z2964 121),Z6726,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4724,Z7808,(R u71 Z740 71)⟩,⟨(R u95 (R Z1605 u91 91) 95),Z5350,(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2433,Z5800,Z2433,Z2433⟩,⟨Z3386,Z6823,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3787,Z7038,(R u36 (R u12 Z161 12) 36)⟩,⟨Z970,Z5062,Z970,Z970⟩,⟨Z1895,(R Z5464 u91 91),Z1895,Z1895⟩,⟨(R u36 Z2674 36),Z6040,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z343 7),Z4168,Z7267,(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),Z5174,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2070,Z5581,Z2070,Z2070⟩,⟨Z2865,Z6436,Z2865,Z2865⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z4522 u109 109),(R Z7562 u116 116),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5289 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u12 Z2252 12),Z5738,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3045 121),Z6749,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z794,Z4934,(R Z7844 u116 116),Z794⟩,⟨(R u65 Z1703 65),Z5378,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),(R Z5826 u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3500,Z6862,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z6885,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R Z4965 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),Z5398,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2548 121),Z5847,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z269,Z3840,Z7114,Z269⟩,⟨(R u28 Z990 28),(R (R Z5094 u91 91) u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1954,(R (R Z5485 u91 91) u109 109),Z1954,Z1954⟩,⟨Z2757,Z6176,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z424 65),(R Z4254 u91 91),Z7314,(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5205,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z5623,Z2164,Z2164⟩,⟨Z2914,Z6532,Z2914,Z2914⟩⟩,⟨⟨(R Z650 u109 109),(R Z4622 u109 109),Z7663,(R Z650 u109 109)⟩,⟨(R u28 Z1409 28),Z5311,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u46 Z2299 46),Z5770,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6787,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z6910,(R u1 Z36 1)⟩,⟨Z901,Z5011,Z901,Z901⟩,⟨(R u36 Z1819 36),Z5414,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2612 u116 116),Z5864,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3884,Z7176,(R u7 Z314 7)⟩,⟨Z1046,Z5122,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5501 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6248,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z485,(R Z4332 u91 91),Z7461,Z485⟩,⟨Z1220,Z5229,Z1220,Z1220⟩,⟨Z2213,Z5642,Z2213,Z2213⟩,⟨(R u121 Z2952 121),(R Z6684 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4678,Z7720,(R (R Z703 u94 94) u110 110)⟩,⟨(R u95 Z1581 95),Z5336,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u46 Z2370 46),Z5788,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3328,Z6807,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R Z6980 u116 116),(R u65 Z71 65)⟩,⟨Z926,Z5039,Z926,Z926⟩,⟨(R u36 Z1835 36),(R Z5441 u91 91),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2659,Z6000,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z4108,Z7209,(R u71 Z331 71)⟩,⟨Z1088,Z5153,Z1088,Z1088⟩,⟨Z2024,(R Z5543 u109 109),Z2024,Z2024⟩,⟨Z2852,Z6348,Z2852,Z2852⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4364 u91 91),(R Z7510 u116 116),(R (R Z543 u76 76) u91 91)⟩,⟨(R u121 Z1268 121),Z5274,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2237,(R Z5726 u109 109),Z2237,Z2237⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6732,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4908,(R Z7821 u116 116),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u95 Z1640 95),(R Z5365 u109 109),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2444,Z5810,Z2444,Z2444⟩,⟨Z3425,Z6831,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3803,Z7046,(R (R Z191 u76 76) u100 100)⟩,⟨Z974,Z5069,Z974,Z974⟩,⟨Z1903,(R Z5468 u91 91),Z1903,Z1903⟩,⟨Z2679,Z6060,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z363 71),Z4176,Z7274,(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),Z5180,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2077 u100 100),(R Z5600 u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2873,Z6452,Z2873,Z2873⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4540,(R Z7586 u116 116),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1349 28),Z5293,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u12 Z2258 12),Z5750,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u121 Z3056 121),Z6756,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z804,Z4942,(R Z7848 u116 116),Z804⟩,⟨(R u36 Z1715 36),(R Z5382 u109 109),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2498,(R Z5830 u109 109),Z2498,Z2498⟩,⟨Z3517,Z6866,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z6889,(R u65 Z23 65)⟩,⟨Z864,Z4980,Z864,Z864⟩,⟨Z1765,Z5402,Z1765,Z1765⟩,⟨Z2560,Z5851,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3860,Z7145,Z289⟩,⟨Z1008,(R Z5098 u91 91),Z1008,Z1008⟩,⟨Z1966,(R Z5489 u91 91),Z1966,Z1966⟩,⟨Z2767,Z6192,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z431 65),Z4278,Z7347,(R u65 Z431 65)⟩,⟨Z1198,(R Z5209 u91 91),Z1198,Z1198⟩,⟨(R Z2183 u110 110),(R Z5628 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2928 u128 128),Z6632,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z654,(R Z4640 u109 109),Z7674,Z654⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5317 u91 91),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2310,Z5775,Z2310,Z2310⟩,⟨Z3254,(R Z6791 u116 116),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z6915 u116 116),(R u1 Z42 1)⟩,⟨Z905,Z5016,Z905,Z905⟩,⟨(R u36 Z1823 36),(R Z5418 u91 91),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2623,Z5869,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z318 71),Z4056,Z7185,(R u71 Z318 71)⟩,⟨Z1060,Z5138,Z1060,Z1060⟩,⟨(R u7 Z1996 7),(R Z5505 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z6270,Z2826,Z2826⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4340 u91 91) u109 109),Z7470,(R Z489 u76 76)⟩,⟨Z1224,(R Z5239 u109 109),Z1224,Z1224⟩,⟨Z2220,Z5649,Z2220,Z2220⟩,⟨(R u121 Z2956 121),Z6708,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4688,(R Z7728 u116 116),(R u7 Z710 7)⟩,⟨(R u95 Z1589 95),Z5342,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2407,(R Z5792 u109 109),Z2407,Z2407⟩,⟨Z3341,Z6813,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R Z6990 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5044,Z943,Z943⟩,⟨(R u36 Z1839 36),(R (R Z5456 u91 91) u109 109),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2663 u116 116),Z6012,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4128,(R Z7225 u116 116),(R u7 Z335 7)⟩,⟨Z1103,Z5159,Z1103,Z1103⟩,⟨(R u36 Z2042 36),Z5550,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2856,Z6392,Z2856,Z2856⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4416,(R Z7520 u116 116),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u121 Z1280 121),Z5278,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,(R Z5730 u109 109),Z2241,Z2241⟩,⟨(R u57 Z3021 57),Z6740,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z762,Z4914,Z7827,Z762⟩,⟨(R u1 Z1672 1),Z5370,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u109 109),(R Z5818 u109 109),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3443,Z6836,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R Z7051 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z978 28),Z5075,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1921 u109 109),(R Z5472 u91 91),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u36 Z2683 36),Z6092,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z367 71),Z4184,Z7278,(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z5187,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u100 100),Z5606,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2877,Z6476,Z2877,Z2877⟩⟩,⟨⟨Z603,Z4562,Z7613,Z603⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5298,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z5758,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨(R u28 Z3091 28),Z6760,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z809 u76 76),Z4948,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1726 36),Z5386,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2505 u128 128),(R Z5834 u109 109),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3524,Z6870,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z6895,(R u65 Z27 65)⟩,⟨Z882,Z4989,Z882,Z882⟩,⟨Z1803,Z5406,Z1803,Z1803⟩,⟨(R (R Z2585 u54 54) u58 58),Z5855,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3864,Z7154,Z294⟩,⟨(R (R Z1020 u92 92) u116 116),Z5105,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1974 u110 110),(R Z5493 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2800 126),Z6212,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4288,(R Z7386 u116 116),(R u12 Z453 12)⟩,⟨Z1207,(R (R Z5214 u91 91) u109 109),Z1207,Z1207⟩,⟨(R Z2188 u110 110),Z5632,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2941 57),(R Z6648 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4650,Z7706,(R u46 Z667 46)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5321 u91 91),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5779,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R Z3258 u128 128),Z6795,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,Z6940,(R u65 Z63 65)⟩,⟨Z909,(R Z5030 u109 109),Z909,Z909⟩,⟨(R u36 Z1827 36),(R Z5433 u91 91),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2634,Z5962,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z322 71),Z4068,Z7194,(R u71 Z322 71)⟩,⟨Z1072,Z5143,Z1072,Z1072⟩,⟨(R u71 Z2012 71),Z5511,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,(R Z6288 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u12 Z496 12),(R Z4348 u91 91),(R Z7484 u116 116),(R u12 Z496 12)⟩,⟨Z1228,(R Z5260 u109 109),Z1228,Z1228⟩,⟨Z2224,Z5712,Z2224,Z2224⟩,⟨(R u121 Z2960 121),Z6719,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4704,Z7799,(R u7 Z723 7)⟩,⟨(R u95 (R Z1601 u91 91) 95),Z5346,(R u95 (R Z1601 u91 91) 95),(R u95 (R Z1601 u91 91) 95)⟩,⟨Z2418,Z5796,Z2418,Z2418⟩,⟨Z3378,Z6817,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,Z7023,(R u71 (R u65 Z126 65) 71)⟩,⟨Z966,Z5052,Z966,Z966⟩,⟨Z1879,(R Z5460 u91 91),Z1879,Z1879⟩,⟨Z2668,Z6028,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z339 7),Z4148,Z7242,(R u7 Z339 7)⟩,⟨Z1114,(R Z5168 u109 109),Z1114,Z1114⟩,⟨Z2054,Z5575,Z2054,Z2054⟩,⟨Z2860,Z6424,Z2860,Z2860⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z4462,Z7547,(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 Z1302 28),(R Z5285 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2247 36),Z5734,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u57 Z3031 57),Z6744,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z777 12),Z4926,(R Z7832 u116 116),(R u12 Z777 12)⟩,⟨(R u65 Z1695 65),(R Z5374 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z5822 u109 109),Z2454,Z2454⟩,⟨Z3472,Z6858,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3827,Z7076,(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,Z5082,Z982,Z982⟩,⟨Z1925,(R Z5476 u91 91),Z1925,Z1925⟩,⟨Z2688,Z6112,Z2688,Z2688⟩⟩,⟨⟨Z386,(R Z4222 u109 109),Z7284,Z386⟩,⟨(R u71 Z1158 71),Z5191,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5611,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,Z6492,Z2888,Z2888⟩⟩,⟨⟨Z621,(R Z4590 u109 109),(R Z7628 u116 116),Z621⟩,⟨(R u28 Z1401 28),Z5303,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2280,(R Z5762 u109 109),Z2280,Z2280⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6766,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4956 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R Z5390 u109 109),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z5838,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z6874,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z6881 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z4962 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5395 u109 109),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z5844,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z265,Z3833,Z7101,Z265⟩,⟨(R u28 Z987 28),(R Z5089 u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1937,(R (R Z5482 u91 91) u109 109),Z1937,Z1937⟩,⟨(R (R Z2743 u54 54) u61 61),Z6168,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4248,Z7294,(R u65 Z418 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5200 u109 109),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u121 Z2125 121),(R Z5617 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6520,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z646,Z4614,Z7660,Z646⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5308,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5767 u109 109),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u126 Z3204 126),Z6780,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,Z6900,(R u65 Z32 65)⟩,⟨Z895,Z5007,Z895,Z895⟩,⟨(R Z1815 u100 100),Z5411,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2608 u116 116),Z5860,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7163,(R u7 Z302 7)⟩,⟨Z1038,Z5117,Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R Z5498 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2812 126),Z6236,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,(R Z4318 u91 91),Z7417,Z476⟩,⟨Z1215,(R Z5220 u91 91),Z1215,Z1215⟩,⟨Z2207,Z5638,Z2207,Z2207⟩,⟨(R u121 Z2949 121),(R Z6668 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4670,(R Z7716 u116 116),(R Z699 u94 94)⟩,⟨(R u95 Z1485 95),(R Z5326 u91 91),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5785,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3322,Z6803,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,Z6965,(R u65 Z68 65)⟩,⟨Z915,(R Z5035 u109 109),Z915,Z915⟩,⟨(R u36 Z1832 36),(R Z5438 u91 91),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2656,Z5980,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),(R Z4092 u109 109),Z7199,(R u71 Z328 71)⟩,⟨Z1077,(R Z5149 u109 109),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z5538,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2847,Z6328,Z2847,Z2847⟩⟩,⟨⟨Z519,(R Z4358 u91 91),Z7506,Z519⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨Z2233,(R Z5717 u109 109),Z2233,Z2233⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6727,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4732,(R Z7810 u116 116),(R u71 Z742 71)⟩,⟨Z1606,Z5351,Z1606,Z1606⟩,⟨Z2434,Z5805,Z2434,Z2434⟩,⟨Z3388,Z6824,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3789,Z7041,(R Z188 u76 76)⟩,⟨Z971,Z5063,Z971,Z971⟩,⟨Z1897,(R (R Z5465 u91 91) u109 109),Z1897,Z1897⟩,⟨(R u36 Z2676 36),Z6044,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u7 Z344 7),Z4171,Z7268,(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),Z5175,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2071,Z5583,Z2071,Z2071⟩,⟨Z2866,Z6440,Z2866,Z2866⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z4524 u109 109),Z7572,(R u28 (R u12 Z562 12) 28)⟩,⟨(R Z1339 u94 94),(R Z5290 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2253 36),Z5740,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u121 Z3046 121),Z6751,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z798,Z4935,Z7845,Z798⟩,⟨(R u65 Z1704 65),Z5379,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,(R Z5827 u109 109),Z2485,Z2485⟩,⟨Z3501,Z6863,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z6886,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z4971 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),Z5399,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2550 121),Z5848,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z270,Z3854,Z7121,Z270⟩,⟨Z997,(R Z5095 u91 91),Z997,Z997⟩,⟨Z1960,(R (R Z5486 u91 91) u109 109),Z1960,Z1960⟩,⟨Z2758,Z6180,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),(R Z4256 u91 91),Z7326,(R u65 Z427 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5206,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2166,(R Z5625 u109 109),Z2166,Z2166⟩,⟨Z2920,Z6604,Z2920,Z2920⟩⟩,⟨⟨(R Z651 u109 109),(R Z4624 u109 109),(R Z7665 u116 116),(R Z651 u109 109)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5312,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u46 Z2300 46),Z5771,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6788,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z6911,(R u1 Z38 1)⟩,⟨Z902,(R Z5013 u109 109),Z902,Z902⟩,⟨(R u36 Z1820 36),Z5415,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2613,Z5865,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3885,Z7180,(R u7 Z315 7)⟩,⟨Z1049,Z5123,Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5502 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),Z6252,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z486,(R Z4334 u91 91),(R Z7466 u116 116),Z486⟩,⟨Z1221,Z5230,Z1221,Z1221⟩,⟨Z2214,Z5643,Z2214,Z2214⟩,⟨(R u121 Z2953 121),Z6688,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4682,(R Z7721 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨(R u95 Z1582 95),Z5337,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2401,(R Z5789 u109 109),Z2401,Z2401⟩,⟨Z3331,Z6810,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z6986,Z88⟩,⟨Z938,Z5040,Z938,Z938⟩,⟨(R u36 Z1836 36),(R Z5442 u91 91),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2660 u116 116),Z6004,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4112,(R Z7213 u116 116),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5154,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,Z5544,Z2030,Z2030⟩,⟨Z2853,Z6352,Z2853,Z2853⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4368 u91 91),Z7516,(R (R Z544 u76 76) u91 91)⟩,⟨(R u121 Z1270 121),Z5275,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2238,(R Z5727 u109 109),Z2238,Z2238⟩,⟨Z3018,Z6733,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z749 71),Z4910,Z7823,(R u71 Z749 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5366,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2446,Z5814,Z2446,Z2446⟩,⟨Z3427,Z6832,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3805,Z7047,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z975 28),Z5071,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1909,(R Z5469 u91 91),Z1909,Z1909⟩,⟨(R u36 Z2680 36),Z6076,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z364 71),Z4178,Z7275,(R u71 Z364 71)⟩,⟨Z1129,Z5181,Z1129,Z1129⟩,⟨(R Z2078 u100 100),Z5601,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2874,Z6464,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z568 12),Z4546,Z7605,(R u12 Z568 12)⟩,⟨(R u28 Z1351 28),Z5294,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u36 Z2259 36),(R Z5753 u109 109),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u121 Z3058 121),Z6757,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4944 u109 109),(R Z7849 u116 116),(R Z805 u76 76)⟩,⟨Z1720,Z5383,Z1720,Z1720⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5831 u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3519,(R Z6867 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,Z6890,(R u65 Z24 65)⟩,⟨Z871,Z4981,Z871,Z871⟩,⟨(R u36 Z1773 36),Z5403,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2576,Z5852,Z2576,Z2576⟩⟩,⟨⟨Z291,Z3861,Z7146,Z291⟩,⟨(R Z1017 u92 92),(R Z5099 u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1969,(R Z5490 u91 91),Z1969,Z1969⟩,⟨Z2769,Z6204,Z2769,Z2769⟩⟩,⟨⟨Z436,(R Z4282 u109 109),Z7371,Z436⟩,⟨Z1203,(R Z5211 u91 91),Z1203,Z1203⟩,⟨(R Z2185 u110 110),(R Z5629 u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6636,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z657,(R Z4642 u109 109),(R Z7680 u116 116),Z657⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5318 u91 91),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2313,Z5776,Z2313,Z2313⟩,⟨(R u95 Z3255 95),Z6792,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,Z6919,(R u1 Z43 1)⟩,⟨Z906,Z5018,Z906,Z906⟩,⟨(R u36 Z1824 36),(R Z5426 u91 91),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2626,Z5872,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z319 71),Z4058,(R Z7186 u116 116),(R u71 Z319 71)⟩,⟨Z1064,(R Z5140 u109 109),Z1064,Z1064⟩,⟨(R u7 Z1997 7),(R Z5506 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2827,Z6272,Z2827,Z2827⟩⟩,⟨⟨(R Z490 u76 76),(R Z4342 u91 91),(R Z7472 u116 116),(R Z490 u76 76)⟩,⟨Z1225,Z5240,Z1225,Z1225⟩,⟨Z2221,Z5708,Z2221,Z2221⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4696,Z7729,(R u7 Z714 7)⟩,⟨(R u95 Z1594 95),Z5343,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2411,(R Z5793 u109 109),Z2411,Z2411⟩,⟨Z3372,Z6814,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,Z7011,(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z5047,Z947,Z947⟩,⟨(R u36 Z1843 36),(R Z5457 u91 91),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2664 u116 116),Z6016,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4130 u91 91),Z7231,(R u7 Z336 7)⟩,⟨Z1105,Z5163,Z1105,Z1105⟩,⟨Z2044,(R Z5559 u109 109),Z2044,Z2044⟩,⟨Z2857,Z6400,Z2857,Z2857⟩⟩,⟨⟨(R u12 Z551 12),Z4442,Z7539,(R u12 Z551 12)⟩,⟨(R Z1282 u91 91),Z5279,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2242,(R Z5731 u109 109),Z2242,Z2242⟩,⟨(R u57 Z3022 57),Z6741,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z769 12),Z4916,(R Z7828 u116 116),(R u12 Z769 12)⟩,⟨(R u65 Z1689 65),Z5371,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u109 109),(R Z5819 u109 109),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3446,(R Z6837 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,Z7055,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z979 28),Z5078,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1922 u109 109),(R (R Z5473 u91 91) u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2684,Z6100,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z368 71),(R Z4194 u91 91),Z7279,(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z5188,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5608,Z2083,Z2083⟩,⟨Z2878,Z6480,Z2878,Z2878⟩⟩,⟨⟨Z609,Z4578,(R Z7621 u116 116),Z609⟩,⟨(R u28 Z1398 28),Z5299,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2269,Z5759,Z2269,Z2269⟩,⟨(R (R Z3092 u58 58) u64 64),Z6761,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z810 u76 76),Z4950,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1728 36),Z5387,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5835 u109 109),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3527,Z6871,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z6896,(R u65 Z28 65)⟩,⟨Z885,Z5002,Z885,Z885⟩,⟨Z1805,Z5407,Z1805,Z1805⟩,⟨(R (R Z2586 u54 54) u58 58),Z5856,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z295,Z3866,(R Z7156 u116 116),Z295⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5107 u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1975 u110 110),(R Z5494 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2803 126),Z6216,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4298,Z7392,(R u12 Z456 12)⟩,⟨Z1209,(R Z5215 u91 91),Z1209,Z1209⟩,⟨Z2189,Z5634,Z2189,Z2189⟩,⟨(R u57 Z2945 57),Z6652,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z679,Z4654,Z7707,Z679⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5322 u91 91),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5780,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3318,Z6798,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,Z6953,(R u65 Z64 65)⟩,⟨Z910,(R Z5031 u109 109),Z910,Z910⟩,⟨(R u36 Z1828 36),(R Z5434 u91 91),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2635,Z5964,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z324 71),Z4080,Z7195,(R u71 Z324 71)⟩,⟨Z1073,Z5144,Z1073,Z1073⟩,⟨(R u71 Z2013 71),Z5515,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2833,Z6292,Z2833,Z2833⟩⟩,⟨⟨(R u12 Z497 12),(R Z4350 u91 91),Z7490,(R u12 Z497 12)⟩,⟨Z1229,Z5264,Z1229,Z1229⟩,⟨Z2225,Z5713,Z2225,Z2225⟩,⟨(R u121 Z2961 121),Z6720,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4709,(R Z7801 u116 116),(R u71 Z733 71)⟩,⟨(R u95 (R Z1602 u91 91) 95),Z5347,(R u95 (R Z1602 u91 91) 95),(R u95 (R Z1602 u91 91) 95)⟩,⟨Z2423,Z5797,Z2423,Z2423⟩,⟨Z3382,Z6818,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R Z7029 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u91 91),Z5053,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1885,(R Z5461 u91 91),Z1885,Z1885⟩,⟨(R u36 Z2669 36),Z6030,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4154,(R Z7246 u116 116),(R u7 Z340 7)⟩,⟨Z1115,(R Z5169 u109 109),Z1115,Z1115⟩,⟨Z2058,Z5577,Z2058,Z2058⟩,⟨Z2862,Z6426,Z2862,Z2862⟩⟩,⟨⟨(R u12 Z555 12),Z4464,Z7549,(R u12 Z555 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5286 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u12 Z2249 12),Z5735,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u57 Z3032 57),Z6745,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z782,Z4928,(R Z7835 u116 116),Z782⟩,⟨(R u65 Z1698 65),Z5375,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2456 46),(R Z5823 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3489,Z6859,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3828,(R Z7080 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z983,Z5083,Z983,Z983⟩,⟨(R u46 Z1926 46),(R Z5477 u91 91),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2719,Z6124,Z2719,Z2719⟩⟩,⟨⟨Z387,(R Z4224 u109 109),(R Z7285 u116 116),Z387⟩,⟨(R u71 Z1161 71),Z5192,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z5613,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2897,Z6504,Z2897,Z2897⟩⟩,⟨⟨Z625,Z4594,(R Z7632 u116 116),Z625⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5304,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5763 u109 109),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6768,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4957 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,(R Z5391 u109 109),Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z5839,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3545,Z6875,Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35808 ok35808)
