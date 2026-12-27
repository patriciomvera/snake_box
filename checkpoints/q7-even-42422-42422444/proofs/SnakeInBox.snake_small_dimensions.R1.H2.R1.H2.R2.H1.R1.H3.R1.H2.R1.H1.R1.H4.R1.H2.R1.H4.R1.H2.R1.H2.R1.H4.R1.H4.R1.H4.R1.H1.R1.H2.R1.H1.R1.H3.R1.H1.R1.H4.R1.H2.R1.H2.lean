import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s13192 : Store4 := (node (node (node (node (node (lf 90117) (lf 1405189058061467672) (lf 130857655943338) (lf 1053936878858616876)) (node (lf 117110136348821) (lf 565257) (lf 17114718399) (lf 14630715482)) (node (lf 4228112411) (lf 1761367) (lf 3408225) (lf 936825696562053132)) (node (lf 1433647) (lf 9371950412022486253726) (lf 131951865233436) (lf 7969885260326791331908))) (node (node (lf 11275534473) (lf 4094074925) (lf 132507192058063) (lf 12080578612)) (node (lf 117659959279767) (lf 100344827939109294114897932) (lf 3244303) (lf 8043735291414593568844)) (node (lf 10625756950164884619280) (lf 53332287332377) (lf 3359091) (lf 6493920523659648335884)) (node (lf 16040452263) (lf 1876195) (lf 8633895973994342301736) (lf 16040452263))) (node (node (lf 1302673) (lf 1728709) (lf 958547) (lf 119858981978166)) (node (lf 720660063086346376) (lf 14966989007) (lf 3309863) (lf 8265105231896812109908)) (node (lf 88859811120685952419553286) (lf 104576584825608357357895706) (lf 15435874315) (lf 7674521155976508391444)) (node (lf 12282405043) (lf 1108016365720846502) (lf 8855464068462118993960) (lf 12282405043))) (node (node (lf 14026940557) (lf 125358554316997) (lf 7986667575) (lf 12483231802)) (node (lf 15944730714125) (lf 5839167571) (lf 3457357) (lf 1144042962843156570)) (node (lf 11879653513) (lf 6241755165) (lf 8265096191712208519192) (lf 7674638256163890004000)) (node (lf 855784546461073558) (lf 7584129065) (lf 125355869110316) (lf 855784546461073558)))) (node (node (node (lf 286739) (lf 94905178115550791936065562) (lf 7315742797) (lf 100067638165556)) (node (lf 116560313417877) (lf 1663051) (lf 1148553160883421374) (lf 126459138850916)) (node (lf 10805829783) (lf 122609976533143) (lf 3424613) (lf 7674638242969750470664)) (node (lf 3154468903) (lf 53332689952801) (lf 8265096193911231774748) (lf 7969930297422576746566))) (node (node (lf 614411) (lf 11732412989545260630046) (lf 140203773485287) (lf 8633995059783214399540)) (node (lf 2214797335) (lf 112713499443340) (lf 3227927) (lf 963882478497087564)) (node (lf 2886000675) (lf 6510288921) (lf 3187075) (lf 7453151215494289850380)) (node (lf 62125695672361) (lf 1876069) (lf 117659019165736) (lf 62125695672361))) (node (node (lf 1695903) (lf 1859783) (lf 2023635) (lf 131953610063926)) (node (lf 972865490711117960) (lf 14966972615) (lf 3244337) (lf 1008922872817385556)) (node (lf 100067236446375) (lf 122060489244826) (lf 98966247473176) (lf 7674566191972782178324)) (node (lf 1482805) (lf 9076870067985174806694) (lf 1144042959487713320) (lf 1482805))) (node (node (lf 11879587985) (lf 15503909063) (lf 16577781975) (lf 128656551526476)) (node (lf 88521223397517) (lf 14698586323) (lf 3424597) (lf 1080987063925211232)) (node (lf 129205167038635) (lf 53332690001951) (lf 6346436651858344083484) (lf 7969885240535582031904)) (node (lf 1107989974220062870) (lf 991345) (lf 17047060524) (lf 1107989974220062870)))) (node (node (node (lf 188423) (lf 102816351084699) (lf 7584194605) (lf 116560312827956)) (node (lf 84023517546408279848181766) (lf 129206509478091) (lf 17047617760) (lf 131956831289446)) (node (lf 12819095707) (lf 9076798001593970114710) (lf 3441003) (lf 7674737322161552801800)) (node (lf 7449600047) (lf 12986944727638820388896) (lf 1035913684256079900) (lf 7449600047))) (node (node (lf 95118293082253) (lf 140200551866551) (lf 140203773452463) (lf 954862085102796852)) (node (lf 5972959257) (lf 6376005711) (lf 3490077) (lf 1008918474770874444)) (node (lf 12081004712) (lf 123159866687700) (lf 3416479) (lf 8781316788803793485836)) (node (lf 132503030849705) (lf 1892455) (lf 126455112319016) (lf 132503030849705))) (node (node (lf 2214731789) (lf 1613893) (lf 1728691) (lf 8633995060882726027318)) (node (lf 120407194837147) (lf 7583965261) (lf 3227961) (lf 1080980466855444564)) (node (lf 3288670247) (lf 6241869909) (lf 119856968712216) (lf 7969786155846221561878)) (node (lf 12148162708) (lf 8121098343) (lf 8633886968994110799916) (lf 12148162708))) (node (node (lf 1543675923) (lf 5973352519) (lf 991321) (lf 117661971955796)) (node (lf 87971467575436) (lf 1794259) (lf 3359067) (lf 1053967665184194660)) (node (lf 128655344107691) (lf 140202699612319) (lf 8264898035527627112476) (lf 7674755355251759988778)) (node (lf 3691323417) (lf 1925227) (lf 918828890037256236) (lf 3691323417)))) (node (node (node (lf 79790579942186610048679940) (lf 102816283967642) (lf 1957999) (lf 125356405981236)) (node (lf 118209782161559) (lf 15772377291) (lf 3293449) (lf 15704457322)) (node (lf 14966841503) (lf 6510288983) (lf 3285391) (lf 5682263784414951669772)) (node (lf 11745452199) (lf 7181475939) (lf 1144008874626744360) (lf 11745452199))) (node (node (lf 112160656195725) (lf 1144019321196232862) (lf 7583965233) (lf 1035926878395613236)) (node (lf 119307280507017) (lf 7449731143) (lf 3277089) (lf 1053954471044661324)) (node (lf 1368103) (lf 1794139) (lf 3383707) (lf 7674566187574735667212)) (node (lf 1080961228892078224) (lf 61029808136231) (lf 17047027752) (lf 1080961228892078224))) (node (node (lf 3288604689) (lf 55531042086981) (lf 958549) (lf 8265123229802647207990)) (node (lf 119859250970779) (lf 1008921229322190992) (lf 3277119) (lf 8634085152666482901082)) (node (lf 335881) (lf 6510321741) (lf 128653061865496) (lf 7969786158045244817434)) (node (lf 3691307031) (lf 8121016361) (lf 8264961094718503436332) (lf 3691307031))) (node (node (lf 46732801122309) (lf 581641) (lf 892989) (lf 17047388244)) (node (lf 2214846487) (lf 118761551708356) (lf 3490139) (lf 1144046262183395430)) (node (lf 11068532865974057410602) (lf 8265145767599913156766) (lf 8264952078723155656732) (lf 7969930285327948841008)) (node (lf 8120606761) (lf 131407411962027) (lf 981879284820557868) (lf 8120606761))))) (node (node (node (node (lf 155653) (lf 1531963) (lf 129207784521898) (lf 1144042959756148780)) (node (lf 98966516727957) (lf 729169) (lf 17114587327) (lf 17047437402)) (node (lf 4228112407) (lf 52232641372183) (lf 3490145) (lf 936830094608564244)) (node (lf 3288719399) (lf 1843297) (lf 10469965852) (lf 7969930296323065118788))) (node (node (lf 106507) (lf 4094074909) (lf 132507192058031) (lf 17047126068)) (node (lf 1253401) (lf 114362968260804) (lf 3260687) (lf 8265096220299510841420)) (node (lf 88521357631641) (lf 8120901717) (lf 3424627) (lf 7010429357724455305228)) (node (lf 16040583343) (lf 15772475619) (lf 8043618178033072422952) (lf 16040583343))) (node (node (lf 1433745) (lf 1859781) (lf 811091) (lf 123157516910646)) (node (lf 972865490711134356) (lf 16040730831) (lf 3375405) (lf 963886876543598676)) (node (lf 88859811120685952352403462) (lf 104576584816600607743361050) (lf 983047) (lf 7305604288900155785236)) (node (lf 12550840499) (lf 1071983720075411622) (lf 1026913082071089192) (lf 12550840499))) (node (node (lf 10805715081) (lf 1630279) (lf 17114783975) (lf 954865383637680186)) (node (lf 18143888187405) (lf 6107603027) (lf 3490125) (lf 1080983765390327898)) (node (lf 1400875) (lf 1826911) (lf 954846691940007960) (lf 7969876233336327274528)) (node (lf 1107989974220161190) (lf 991333) (lf 128654404042796) (lf 1107989974220161190)))) (node (node (node (lf 1409359877) (lf 105015911276715) (lf 7315742765) (lf 102266661453876)) (node (lf 1237015) (lf 58829174317131) (lf 2089201) (lf 131956697071716)) (node (lf 12819112095) (lf 9076798002144061571270) (lf 3506533) (lf 7305793433487435923464)) (node (lf 7449468971) (lf 53332287299617) (lf 954848890963263516) (lf 7449468971))) (node (node (lf 1155085) (lf 1432179319744348190) (lf 140203773485263) (lf 8043735278220454035508)) (node (lf 1677910025) (lf 114362968211596) (lf 3277079) (lf 8265123241897275113548)) (node (lf 15369347241) (lf 8120901657) (lf 3219847) (lf 7674512144379207122956)) (node (lf 11215841098488869093392) (lf 6778806341) (lf 119858042454056) (lf 11215841098488869093392))) (node (node (lf 1695919) (lf 1728715) (lf 2023603) (lf 12214796342)) (node (lf 1269787) (lf 16040845519) (lf 3260721) (lf 1026937271326900308)) (node (lf 126455515512999) (lf 120410617757850) (lf 100065759117336) (lf 7305703368091958116372)) (node (lf 4094074901) (lf 7584145509) (lf 1080956277599633448) (lf 4094074901))) (node (node (lf 14027071633) (lf 127008023109831) (lf 16577781943) (lf 131955086458956)) (node (lf 86322065875085) (lf 1745107) (lf 3473749) (lf 139653010096224)) (node (lf 129205167055019) (lf 12913148743045081579550) (lf 6862945485923151052828) (lf 7969930276531855818784)) (node (lf 3691421737) (lf 8121098281) (lf 8265060173910305767468) (lf 3691421737)))) (node (node (node (lf 319495) (lf 104466155454634) (lf 7315693645) (lf 117659824472116)) (node (lf 84023517546408279781031942) (lf 14698520779) (lf 3318163) (lf 15436021862)) (node (lf 14966579355) (lf 1777753) (lf 3457387) (lf 7969885227341442498568)) (node (lf 11879702699) (lf 123710025179345) (lf 6715389554328785485864) (lf 11879702699))) (node (node (lf 112710479126669) (lf 140200551866543) (lf 8855513644349823500462) (lf 981883682867068980)) (node (lf 88520954929301) (lf 5302214727) (lf 3522845) (lf 1144037464345411660)) (node (lf 15302230184) (lf 1008925627905638552) (lf 3441021) (lf 7305604284502109274124)) (node (lf 97318390276241) (lf 7449927751) (lf 128654135607336) (lf 97318390276241))) (node (node (lf 2214731785) (lf 5704884293) (lf 135255098540210) (lf 1144026467752575030)) (node (lf 120409073885339) (lf 62128917192781) (lf 3309881) (lf 139652204789844)) (node (lf 3288670247) (lf 6241869901) (lf 123155503644696) (lf 7969876227838769135638)) (node (lf 1499191) (lf 925799) (lf 810742498980167724) (lf 1499191))) (node (node (lf 1812127763) (lf 663623) (lf 1007723) (lf 119860995244116)) (node (lf 86321998758028) (lf 102762974726248130400632900) (lf 3391835) (lf 1080989262948466788)) (node (lf 128655344124075) (lf 140202699579599) (lf 94568469331996) (lf 7969876242132420296752)) (node (lf 8120623145) (lf 109412288176133265261609034) (lf 1144026467081486380) (lf 8120623145)))) (node (node (node (lf 92919001391241) (lf 4094124085) (lf 62129856929895) (lf 126455917625396)) (node (lf 118209782210711) (lf 44535388921925) (lf 3178765) (lf 17047568490)) (node (lf 1318945) (lf 8120901719) (lf 3309935) (lf 5903624713299868942348)) (node (lf 12819226795) (lf 7181492323) (lf 98967321215016) (lf 12819226795))) (node (node (lf 112161729937549) (lf 1144019320927797406) (lf 13577312605488510795824) (lf 112162400469046)) (node (lf 119307817394325) (lf 7449862223) (lf 3162407) (lf 1144042961903632460)) (node (lf 56628540153895) (lf 52232909840411) (lf 11274616843) (lf 6494001588452941152268)) (node (lf 1466419) (lf 131407143526567) (lf 8265096200508301541416) (lf 1466419))) (node (node (lf 5436088337) (lf 14295867589) (lf 958517) (lf 1144034164334084150)) (node (lf 1286173) (lf 1080987069898670224) (lf 3309887) (lf 1008926171352268890)) (node (lf 11879653543) (lf 6510321693) (lf 131951596797976) (lf 7674701303260138422298)) (node (lf 34638307581975) (lf 843817) (lf 8633895976193365557292) (lf 34638307581975))) (node (node (lf 99516339658901) (lf 663621) (lf 14020074998952721350716) (lf 119861129461846)) (node (lf 4228128799) (lf 118761551708308) (lf 3211615) (lf 139653412749414)) (node (lf 11068532865973856059404) (lf 9371954918371161194654) (lf 100066027552796) (lf 8191327243009885143088)) (node (lf 8120606745) (lf 131407411765419) (lf 8634085127377715462188) (lf 8120606745))))) (node (node (node (node (lf 155659) (lf 34638576050203) (lf 7584194667) (lf 1080958476622889004)) (node (lf 116558702772373) (lf 663561) (lf 140204310388927) (lf 15033368672)) (node (lf 6375596055) (lf 122610110881943) (lf 3514795) (lf 5460866824533992112136)) (node (lf 4228259887) (lf 53332690018385) (lf 918820093944234012) (lf 8191327254005001420868))) (node (node (lf 221195) (lf 4094009373) (lf 140203907735759) (lf 7822338320538517733428)) (node (lf 18143619768341) (lf 936861435992506508) (lf 3293455) (lf 954875279242330188)) (node (lf 88521223381137) (lf 5973385241) (lf 3252619) (lf 7231790286609372577804)) (node (lf 8781505959783715651750) (lf 1892579) (lf 112161460944936) (lf 8781505959783715651750))) (node (node (lf 1695889) (lf 1663175) (lf 111830139851395718072385586) (lf 125356540198966)) (node (lf 972861642219094152) (lf 14966972619) (lf 3457325) (lf 8265123246295321624660)) (node (lf 127005875314855) (lf 122610245001371) (lf 983051) (lf 7674539170375017906196)) (node (lf 12550856883) (lf 1108012517094375590) (lf 8855473075661373751336) (lf 12550856883))) (node (node (lf 11879456905) (lf 5839118407) (lf 17114783959) (lf 981886981401952314)) (node (lf 85837127663781805736280084) (lf 6107619411) (lf 3375445) (lf 139652607443034)) (node (lf 58827831877675) (lf 53332690034775) (lf 981868289704280088) (lf 8191237162221244547104)) (node (lf 1107989974220161174) (lf 8120999977) (lf 131952938975276) (lf 1107989974220161174)))) (node (node (node (lf 1409392645) (lf 105015911276699) (lf 7584194661) (lf 837768494790950964)) (node (lf 84022336846697872777953286) (lf 58829979623499) (lf 2089185) (lf 15301804132)) (node (lf 14966595743) (lf 9076798002144061571222) (lf 3359083) (lf 7674728314962298044424)) (node (lf 4228243495) (lf 12986944728738600517712) (lf 8265123215508996046876) (lf 4228243495))) (node (node (lf 42334217805837) (lf 11732412989545260630046) (lf 140203773485231) (lf 8265096207105371308084)) (node (lf 18143619751945) (lf 5436465227) (lf 3293463) (lf 981896877006602316)) (node (lf 15369412777) (lf 119311441764505) (lf 3375485) (lf 7969660049559096819724)) (node (lf 11216124826914795094032) (lf 13134604257418382426180) (lf 123156577386536) (lf 11216124826914795094032))) (node (node (lf 113261375897744) (lf 1859787) (lf 1859795) (lf 17047142454)) (node (lf 50031738724379) (lf 6510223439) (lf 3309873) (lf 1035944470581657684)) (node (lf 126456052433063) (lf 999919527894007962) (lf 112160387203096) (lf 7305703369191469744150)) (node (lf 11363716799950764785684) (lf 8121016421) (lf 98967589650476) (lf 11363716799950764785684))) (node (node (lf 14027202705) (lf 126458200178887) (lf 16577650871) (lf 13691191372)) (node (lf 720662262378037388) (lf 14698602707) (lf 3490133) (lf 8855473108646722584676)) (node (lf 102266259734699) (lf 140202699612375) (lf 92369446043676) (lf 7674755353052736733222)) (node (lf 3691421721) (lf 925737) (lf 8633995055385167888428) (lf 3691421721)))) (node (node (node (lf 581639) (lf 104466155454618) (lf 7315693613) (lf 119858847760436)) (node (lf 100615985504407) (lf 15772262603) (lf 3178761) (lf 17047535718)) (node (lf 12819095703) (lf 53332287348821) (lf 3506539) (lf 7969930263337716285448)) (node (lf 11879702695) (lf 1013431976446263456) (lf 6862963506918730334248) (lf 11879702695))) (node (node (lf 112711552966797) (lf 140200551866527) (lf 1974385) (lf 1008905280631341108)) (node (lf 84122774184073) (lf 7449731147) (lf 3178785) (lf 1026932873280389196)) (node (lf 15302295720) (lf 123159866687640) (lf 3473789) (lf 7674539165976971395084)) (node (lf 1080961229026328744) (lf 7449927719) (lf 131952670539816) (lf 1080961229026328744))) (node (node (lf 3288473609) (lf 6778626117) (lf 991349) (lf 8265096208204882935862)) (node (lf 102265185861787) (lf 7584096337) (lf 3359035) (lf 1008923972329013334)) (node (lf 335911) (lf 6241869853) (lf 125354526933016) (lf 7305631313796454940698)) (node (lf 4228309031) (lf 7584145449) (lf 7527091331768779194412) (lf 4228309031))) (node (node (lf 1220629) (lf 5436399625) (lf 1007707) (lf 123159530176596)) (node (lf 87971467526284) (lf 102762974726248130400632852) (lf 3440987) (lf 139653278531684)) (node (lf 1417261) (lf 140202699579551) (lf 98966515908636) (lf 7969885249331675054128)) (node (lf 8120623129) (lf 109412288176133265261609002) (lf 954857687056285740) (lf 8120623129)))) (node (node (node (lf 10201727113) (lf 4094124077) (lf 13503521126143398363182) (lf 128654940913716)) (node (lf 100066162573463) (lf 100344827939109294114947140) (lf 3195149) (lf 16107110512)) (node (lf 10625473221738958618640) (lf 6510288981) (lf 3408241) (lf 6124985642184786214924)) (node (lf 16040452267) (lf 15504023779) (lf 1144013272673321000) (lf 16040452267))) (node (node (lf 112161730035853) (lf 1630405) (lf 132507124760752) (lf 116560447045686)) (node (lf 119307280490633) (lf 14027448523) (lf 3227943) (lf 1080976068808933452)) (node (lf 88858040197222780681601030) (lf 104576584825608357357961290) (lf 12080021515) (lf 7305703363693911605260)) (node (lf 3691421747) (lf 131407143297191) (lf 981877085797302312) (lf 3691421747))) (node (node (lf 9731940489) (lf 15369609413) (lf 7986798679) (lf 1080963974181027894)) (node (lf 18143888236565) (lf 1080987069898653840) (lf 3547567) (lf 1144037465284935770)) (node (lf 11342766217) (lf 6241820749) (lf 10201530392) (lf 7969930273233320935450)) (node (lf 105015642841255) (lf 8121098341) (lf 102266124582956) (lf 105015642841255))) (node (node (lf 117108525703317) (lf 5436383241) (lf 17114783935) (lf 14362280022)) (node (lf 6375612447) (lf 972894631594852500) (lf 3318163) (lf 1080992561483350122)) (node (lf 11879686315) (lf 9371954918371161129118) (lf 102265050841116) (lf 7969930293024530235454)) (node (lf 8120508441) (lf 130857656139978) (lf 1008900882584829996) (lf 8120508441))))) (node (node (node (node (lf 286731) (lf 94905178124558541550665754) (lf 7315742821) (lf 139649520435244)) (node (lf 116560313385109) (lf 729097) (lf 140203773386943) (lf 17047486560)) (node (lf 10805829787) (lf 119311441649815) (lf 3375461) (lf 7674539163777948139528)) (node (lf 7449485359) (lf 53332690018337) (lf 8043735265026314502172) (lf 7674755370644922777670))) (node (node (lf 352267) (lf 34638576148527) (lf 140203907735727) (lf 8043699249423435006004)) (node (lf 18143619768329) (lf 114362968260748) (lf 3162391) (lf 8043744298613848326220)) (node (lf 1008894837821472912) (lf 8120967257) (lf 3449251) (lf 7305577262904345001996)) (node (lf 1450033) (lf 1925347) (lf 116559507521576) (lf 1450033))) (node (node (lf 1433759) (lf 1728711) (lf 2023651) (lf 126456051843126)) (node (lf 972865490711134344) (lf 16040714443) (lf 3178801) (lf 981901275053113428)) (node (lf 127005875364007) (lf 122060489244874) (lf 92369177608216) (lf 7305631310497920057364)) (node (lf 102266796671155) (lf 1108016365720617126) (lf 1035920281325846568) (lf 102266796671155))) (node (node (lf 14026940553) (lf 14430101703) (lf 17114783927) (lf 1144042960695672890)) (node (lf 85837127663780156267462668) (lf 14430150867) (lf 3391829) (lf 1053965466160939104)) (node (lf 102816082665643) (lf 53332690001999) (lf 1008889887468552216) (lf 7674737335355692335136)) (node (lf 1107986125593821334) (lf 827433) (lf 11543707692) (lf 1107986125593821334)))) (node (node (node (lf 73735) (lf 105015911211163) (lf 7584194637) (lf 112162266251316)) (node (lf 84023517438318590189256710) (lf 13893214411) (lf 1974497) (lf 17047519332)) (node (lf 10671579287) (lf 9076770979996205891734) (lf 3391851) (lf 7969876220142187741192)) (node (lf 7449468967) (lf 12986944728738600452128) (lf 1008892086491807772) (lf 7449468967))) (node (node (lf 80999653353768227677749252) (lf 105015911309471) (lf 140203773452495) (lf 8634031088580233429044)) (node (lf 2214797321) (lf 5436465223) (lf 3473693) (lf 8634085144969901506636)) (node (lf 15369412781) (lf 123709622509721) (lf 3391869) (lf 8191020978444014092300)) (node (lf 97318524526761) (lf 15369781444) (lf 125355600674856) (lf 97318524526761))) (node (node (lf 1187857) (lf 1017928978064261316) (lf 1859763) (lf 8265060179407863906358)) (node (lf 102815008792731) (lf 6510223437) (lf 3424565) (lf 1053958869091172436)) (node (lf 1384489) (lf 6510321755) (lf 116558433779736) (lf 7674638250666331865110)) (node (lf 12148170901) (lf 843877) (lf 7527082324569524437036) (lf 12148170901))) (node (node (lf 7674638256168252833928) (lf 581701) (lf 1144050110474928310) (lf 17047322700)) (node (lf 87971467575444) (lf 1761491) (lf 3539285) (lf 1035953266674679908)) (node (lf 128654538801323) (lf 140202699612367) (lf 7822176177757792567324) (lf 7969930279830390702118)) (node (lf 8120623157) (lf 991273) (lf 8855355984270085161004) (lf 8120623157)))) (node (node (node (lf 2751668233) (lf 104466155389082) (lf 7315497005) (lf 123157382692916)) (node (lf 118208171548823) (lf 129207314784459) (lf 3227913) (lf 131957099724906)) (node (lf 14966579351) (lf 5973401685) (lf 3162479) (lf 5534689831825006821388)) (node (lf 16040468655) (lf 6913040483) (lf 94569274638376) (lf 16040468655))) (node (node (lf 94568470151309) (lf 140200551833759) (lf 7584210993) (lf 1026919679140855860)) (node (lf 119307280507029) (lf 6375989319) (lf 3244321) (lf 8855491109851092566092)) (node (lf 15302295724) (lf 123159866671256) (lf 3506557) (lf 7305631306099873546252)) (node (lf 1080961229026295952) (lf 6912794663) (lf 11275272232) (lf 1080961229026295952))) (node (node (lf 5435957257) (lf 6778691653) (lf 958565) (lf 1144030865799151670)) (node (lf 119857371906203) (lf 1080987069898670284) (lf 3244351) (lf 1080981566367072342)) (node (lf 401449) (lf 6510321749) (lf 126454038577176) (lf 7674566195271317061658)) (node (lf 4228309015) (lf 991335) (lf 8043600165833586163756) (lf 4228309015))) (node (node (lf 46732801187861) (lf 729159) (lf 1007675) (lf 14228062292)) (node (lf 1302559) (lf 102762974726248130400518164) (lf 3473755) (lf 1080990362460094566)) (node (lf 26941055131661) (lf 9371954918371161194702) (lf 7822230220953321111580) (lf 7969903263730184568880)) (node (lf 3557105689) (lf 109412288167125515646877738) (lf 963864886311043116) (lf 3557105689)))) (node (node (node (lf 11275468937) (lf 4094124061) (lf 132507192090855) (lf 131953475846196)) (node (lf 117658348617879) (lf 100344827939109294114947084) (lf 3162383) (lf 2080888)) (node (lf 10625756950164884652048) (lf 66526963769429) (lf 3482023) (lf 6272559594774731063308)) (node (lf 12819226791) (lf 15772459235) (lf 100066832859176) (lf 12819226791))) (node (node (lf 81605370723245044590002182) (lf 1663173) (lf 958563) (lf 117659958689846)) (node (lf 119307817394313) (lf 14027448519) (lf 3260711) (lf 139651667918924)) (node (lf 88859811084653856798556166) (lf 104576584825608357357961242) (lf 12214255627) (lf 7674638245168773726220)) (node (lf 3959857203) (lf 1108016365720846534) (lf 8486529186987256873000) (lf 3959857203))) (node (node (lf 10805715085) (lf 15369674949) (lf 7986798647) (lf 139650191523894)) (node (lf 18143888236557) (lf 1728595) (lf 3440973) (lf 1053962167626055770)) (node (lf 97318121824393) (lf 6241820701) (lf 17046896664) (lf 7305703374689027883040)) (node (lf 100617327796375) (lf 925797) (lf 112161729380396) (lf 100617327796375))) (node (node (lf 117110136316053) (lf 729157) (lf 17114718431) (lf 17047404630)) (node (lf 2080595991) (lf 117112082825364) (lf 3375457) (lf 139653681184874)) (node (lf 96768634470540) (lf 9371954918370892693662) (lf 837755300651417628) (lf 7674737355146901635140)) (node (lf 1405152774043533336) (lf 130857656139946) (lf 8855491092258906521644) (lf 1405152774043533336))))))
set_option maxRecDepth 524288 in
private def p13192 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8942e9481987be0f4c1f486ee8f3b0e741df47338f3a09e4399481787da0fa42e144ab8956024240ac2e90691204e08980d48feb06340ea803e81d30e9c14a83fc807303a401c47c586a20b8c17943798fea0e4219cc33906f10d161a280d68eff0a04142877e889b09cc226478184ee09fc385476385020a1c3c0475583121f1239bc46d0ec51cce14282870f111136137870c878f1134223830e87870f1c22383c285570aac3aa80e10e6d0aae07180dd0e6503fe01a82aa811f03fc047481185c20bca049c1430956024a407c39d078908a607d82288983060c2604307860e02e404f42fd85d60bf2082c011020a1292126c24d08a5144e28984f6901b105c14e480b88da114a404c23f075d201e29084e1054120161ac81e90a35200e01a817e90030b4c29147ff851a0eb23fec28d06791fee23b87ee8fb7103c23d473581c6037439a47bf8fb6136a3c2c7ef05e51d963df808c832b06540ad814a8ec7026417382f9071708f4187408f80e6023a1c2c763070a0e2c3b247638f0a0e243b1406980d21fe6086804c82fb064c0be816c8fef1eec1758084827b0e6409e47f58a0611ea0cdc19b009901c603880730e31023e008808e8f770e9423584528f3f043c05044af81f21eec048420f841e1e7a0dcc4af01cd06d60dc804303690c56170831505e91fce03d81d08fe30bb41a447ef89da11ea3f6c09908da0c423f5c1c10fc11fa623681e48fcf0b9c17e47e58a42144c1fa4241889a09041d747e385ce0bea3f0c46d013207923efc39f07f91f7614b83468fb713a417a47d985a6103c14f47d785d20d1a3c8c3510f21109e213804c8fab05a41ff42098a5a06fc26a82088fa3138427b47c38386084a3dec1bf04111e461718342895f138425744a788ca122209fc007027d126e02f804c814b043403587ce801b003400880510f220294253849a8f23038c0114229830a08a23c6c3a307f914e617683468a6f075c0464249874204da08ec0fb0239032604e80a1060a0322123c249048e114a29ac2e705f114ce28b84f5067914c6171833c84570e7c1d74205840a08aa25ec115097914be08a809c8a53068c24082388a4f017400f424384860904229452580321efc25a452388f6140c1c6451f84020f4428f41e989c611ea0f0c1e1089607a20dbc2bb036d054602c81508983004c260403f802600fa28fc18503590fde0c687c2814b03e40524019801e00621fac47307ed0fce23983f4875b11cc1f9434188ea0d0219ec475067904f622b83ac805f004c09e4023804600ba0a1c013028504fe009813e8283004c0a040938022024a048c01101210236008808c8a370b4c3c641cd88b6073217bc45905ed0bd622c82f4868711d41a1433f88ea0cfa28cc4750f21082623b8208840f11dc10342f388b20bca28bc5270a45142629385088a0b14c429744d18a4a134224fc529093d137629485168967137425945038a0a140a27cc50509f113b628284ec89c7141427144b18a0a12c2289c51f0a25138628f84e0888b14e4222450d8a72143227ec4fd0a35134e27e84d28973146425c447b8a6e11ea297c52f08f514b6296847a8a4314d423d44db8a6611ea222c52108890476029800f023912d603980110969135e23a87d0897b068c3e5411d823a0062059c10901660272116c39f080504060ea8100840b13f426d4101831a004c08082050f7a08b425e852509ad029603880a501190b2616483c88f9f0b0402646a786061a9a25dc7cf024100fe25d803e899b01b40c9804c811f00fc266808e8fa7065402647c38202009403981db0f8d127e24f803e8a5700fc24f85290a551306260813e836f0104023841d086a06da24cc00f093212b43e144bb8976050226cc51909b11f0601f87c10241125e182809e823b125c08e47d1869e0b941b2833e8f9f12a425b47cd832a0522279c53109e51296252803e8f970b0c026437d85960df23e4c5250979125e25b8525092d1f1e008803f099a024a295c4c70359135629c84d4893b14ac24e44bb897612f23e2c0130f891286250803e8f8b04a409f47c38032000c04647bb899a00fa251c4a3007d12a629284a88f7301643dd44cd895212ee29284a08947128c3cd808c8927124c26644a78a52129a24ac019007e1ee424a44b581fe02320a8c01302a204f408e84bb0a5212d23e0c7b9096912ae2558519097d1efe25385290929143e298850e8983130401f849309491ef6094813c8f7706ac01f84c70f7314a424f47b7833e05223dac19f02951ece04c81e68f6300cc15547af80f61ea60e081d0871f11ec1c787a90a5d1eb603d87ab83860742273c38d09ce1ea629885008f4f01f407747a585ce0cb403e82fa8a47148c22244e98a4e13a2272c4e509e314e427847a3888a13d42938522899f149c26747a1833a05ba3cfc19b02d90b760cc816e85af0b5c02282dc8ed7085410c819b02dd1da605980828ecf1d9c3b482730ed51d9e14182770ecd1e763ce871504e61c4a3cec28304ee1c423cdc5190955073e12082430112073c229437b80c602fc00e406580ca058400f437786f601241bb479980ce007a3cbc06700391e5619e847b09e214e429644c588f6131428f85348f2711d41a9828d06851e461a7833e829b06640a6478f869e11d41b282e506791e36207835905391e2e16882d50d61) (q (ReplayFast.packedGroup 6 0x92437082e30bde1aec1a084eb06760b72124c6830bda07a42f7824885eb0bcc17a444183861daa1fac4f1067d0d06129831d09ca0a3434d42f380ea074216ec253059e0c7427387c484931464337422185a610ea0e5c1cb01a621444048241069507a622f85fa8397072c12485ed0c2e18c40f486150c4e0fd430782e305e60a3430e41e9839617b430841cb85ba09242f681cb0882117c0f4834108f2088427985f90c0217c428cc2e3051a13ae18e82f384a60b3c27582f289e708842eb831f044211e422f85cf03de0b8c2ed8253059e0a3443784eb853a138427543418bda072c22081e908be0d04340886d0baa19b21a0c45f0c1621142e6831f0ba107a627986a10bd60d0435886e704a6122c0f443418d4217ac1a044418bda19020e5c5ed0cae117c22085190442181c11085d7063e088423c82e30bb2180c12982cf051a072a2ecc2210b9d1466357845b0a3221b423d84ed0bb21ab418e8253059e0bdc1bc880700ea046c01580f48bb31afc2eac31d0ba3094c37e45198a3217360f785cd082e10242ed45cd8ca2102c2ea451983de196c18f81ef0dfa094c32944418bda195c2f5844109e708842ec85fc88831bac35783418caa117c22d847b09da07bc327865904a61f1216ec24905ba17b4318851910c6214c065848b08820d8c1a086170c2a215417184f30a020e3416a861e86831894315862f068218b228cc2dd0c450fd62e686290ba10b7612482dd0bda0fd42f9886110da116c2fa886310a6032c42f847b09f2140c31a844106c6146435682cf063a0e3228cc2e30a3111063d084408c6b1ac431a86db0f261b9a2fac5ed07ea2184436845b038a217c2fa876a8d4703bc079805f007517d62f9847b09f2032c37287910d7e0a3437f43f58be6218443686c70d9e17d43528221051a1b4c43183f510a517a6171879285bb071416e85e88d4311d423986d88bf717ec1ac834f0d4117ee35183530d8917a6124886b04a221cc2f4845f0bde17ec341831f0df91abe23988648bf7117c36e86b306461bf22f5c5fb0812102c2f545fb8d5e105c2fd48738bda19e2359c2530d651906320867690e3217c3104325864a158a406c80d0c4121be3e282f306ae196232bc6570da519560f7831f0ca9092612e82488ceb0c9c33a46358db60b8c364463190de18d418e863090df0c9c191862c8cab0c8c32a480d8d86192c0f585b68d8707e40f7859e8acf07e42a345638ace0c742b1424984920eba360c1f90b4d13fe360831d064e13fa272c35109c91b0636083230d851b06360831b0d911ec612e886a8dab01ac3d846c3862e1b5227fc3190d850d0614682cf069e0e3427f8340866b0be419a82fe8c730fa41e986388c53105c31444f389e6187430787930c29189e1ac834f0c4d200611f834a8dbf0b9c41e41e983d21b6a0f6c85d03da192a2f9c47508e61b7a0f6c1ed0ab90b461ac880083d3116c43086e90d6217f4146822105a207a440645ef8bde102420585f28bdf180c20b86ba8bd308842f445ed84be21aa202c5ed0812102c20285ee8bff17fc20584050c0921b64368409081617c2436c601082e1ae2435c3a1075d21a616182da87eb032c0b183f490cf1a140f7864290cb11d43704863838a08c410a4853838a08c410946fd88ea214a35bc1c505bb08c423382dc853f0b4c016829e8bff1bf420886008bdb17b435b84170bfd17b620784110bd921864308353069e1ac2430c6db06b21ab219ac07d06690b7616e821290bf08842f3485d83de07ec2a545898b121a1242dc39d075d1a561eb869490b311a4229485783ea18222c4c35b0b0516162c4858506b2163a2c4c36106b61ac22c3c31305f515d62ba834f06aa16222bac6c506b6161a262c4c50ae9213e111884e8b1b0d7c2c6485586a20d74313458d86a20d5c2c6485385c61e120e5c1cb09be0a722ecc1ef0bb1175e0f785d68d571a3c1f1869e88bf0d441ae83570d5511160de845f08892146227876a8f0b11643c2484f844215ca16ec2dd0239195e0f78656849b092c12645cf83de17522e6c40b0812173a262c2250b9905ee262817a909b19dc3208610909707e42d648498812101c35a484783de1932422c1ef0c75210e30481f30b35206e0fc85a48a13142440d47ef8fde0bda420c1c50f7520fe10c82130222035a41ec46508a520ee1f783d70b7d20e611f82f8906f115422b8636906b086c330482583f216aa3f2c1f90b7119060f7863c8c1707bc320450b891a1a7a07fc23f01fd133e091804c888308c42204443904a182a0e6c4db099e0732220c467091110fe276850a87eb110c21f844107ea144c1a144438a5a1f9427884429067088c2c141cb89d2072c17a44e585c61e4427282f289ff13c427f47bd84361ef2418c45508b218c2257c011095d1f9623987e4905f06740b9460b8c16087c2ba482d833a10f2415c68d105307bc3224827833205ca104c21b08ee0822412c21b044615f2064c11701911cde19687369037101c40d444d84f211323b1c2790ec514de0818536868b044c1a2413d880e04f218ac3570629208e0cc816c8887110c1a1482185a60e3240fc45b08ee086c29047cd81a6205208ec1c503c502b622881e6801702b4005811c8867056c3e643fb858e06741fd8432903b1194176836d06151fc61b687f09037096409e45d38446) (ReplayFast.packedGroup 6 0x134c28f44cd886e06b2250c11b01161c8c06081d70a95127e039802501ee075c213422f831606440c3871f0e461c840bec433045e05f21bdc2790e090c5e0ef8242840b018c00f414382860dec396827702c308f439341438e4a0dec13f872c82070584390409380ca1c82008c23d0e4900261028498800f040c00881db000e12843e387c90012050a003c005000e024a15ac2b9056a0c5a24bc01d0e09024625f879b03b20242195c0fb030a127a0c4c18303121c84266871e86370cac0d18730862f0c9c39342fd847a0bf418d8316883b03dc07c87170172125a1dcc15d02950cae15b832b0e5d098e004802e8337009c014871f0e520af40cd413982a6063c1dc82b9083204e413180670786150413b801d0e5a0dec05c871b0e2e016407c81d9007d0cae15786270e550c9e1228728864b131c26e841c86470c94191832b064e1582350c6770b0601dc310469b88a6082c201456f86ae0d6c2b7469784f61e222ebc80904c10c861ac8320867b0b4c1c842f5851a102417a833c8987112c22783be82f305e40b285d7098519fe01682a08cf709e43bf43d985ca0cfa155c2ab07b1195623183a30ca90eb6204847308b60b9414684050a220eb22c5c58b06ae163a33ac3c9048a0ff2337c1d9097519a61d183fe8ccf05a4099465b874610a41ff4659846e027a32bc2e90696204c1a34179843a05e232ac429077d01a616580688ca7118c21483c08ca30b943fe464f83aa05022dfc19d084905060c6814087cb11a431743dd88b20d7c28243d98e4e1d1c06f8742879b172c1ec83cd0b820f442df43cd879a0f742e243d987b20f941f586ec8b97193c2e183df0b95193e1f683e70de5190625c84ca8c7712e40904635838e090a25dc0f909760232318c3af026906660cc81488c1f18ec0f7860e8c5f0e9413483c4810302043d4462b88a2112c186462985320d1a29cc36d0a71104e37884130d7105ae0b58167002d189e03381190f9d176e0cc804c8ac7019c1c985628b1b0e7c1ff457587461f522afc40f1009081e1ac8820837f06fc10d82068abb0d7c17b4377877a0dda28cc8330c41133e2c68574898b213c26244a388b620da0dbc191036d109e00884a282a3060c0a8408f804a023a212c06b0f950ca6212842680d3065c03441e987fe208c1e440d18abe04b4068415b8ec6176c38740d190d609742af812b0bda034202ec05d007503462af82410aba216c1ce860b10121764247823d002e071c28c81e906960d1c068832906fe056c21083c283d307a42674317862e19da312c3a10c4708f41d7451790ce185a0f6c51703d918561a886fc8c170e740a2823d084508e608c8238887b044c026442388d60f1220fc17f083e108c0b94341820e036216cc17d02e6010c025819d05b210f20fdc46d068107de0fd81f68abf1a7c2af85b28b3f07f418fc59f03ea151a0fec1fd063d157e2dc81fd03e6157c3d7864c862f0c5c33e46079036183a301c8250c2918060e087ba82f305940bc431b86460c6a2fec47708e6199a2fdc25f0bf30bac17f45f585da202a04ec10f013917be04082ff08a207422f5c1e703c6045404f459b85de17aa1c0c0410701152622d883089eb026427a87b50fd107ee0fd854903fa166a2f5c1c11015178e20585c88bb709bc38945d9883e1f7a2ebc50d07e5175636086108b7b010c02082388ac70b0416c43778342052a194c377069603441bf82cb058210f2192c3250ac60ca436441238b7a185a077c0d1024603ba2d9c5b30c45174601a82a68b9f0cdc3f683308413116c10445678ace19dc18e86848acf0c8c33a455d8d2a1a7a267c5670d0d07de31085b703ee15720f8c64b0b6e07c42ae4127808a01240934125824a133a2b3c67f0cde1a0c33c836505b907ee0fd85668b9b07e42da45bd90961a122d5c2cf0b5516ce3f2869e8b5b159440645ab84a60c743c145a5852a100a2b2c6c31085096e12d82f886370c6c338451790ba145a11dc043008208ea2acc3cf0ded155617182e10cf510fe21f87c487eb0fd42964381808a0e02278c235019e0852275c48d002f005c27884eb0d1d154e41486188aa30e94229454f81a608522a6c25b05fd146623482428a2f215c2a441ed83da1882278c3e309e1144e423862289eb11b43d944f385de0e9442c44f18d3e13ae275801709ca13c430c81ef0d6e1912278c0170d6e070c32281f50fe61552275c4e5002e1a32273c60b0c2913961f183df08f3122c34e443f887e04f2220c7d1053910160de84610a2d0c86169837885eb144c1d64249851a0a720e5c1a10291005e0e5801701a6110200bc7b10492122c0e5812d002e0bd40e185ad03fa1fcc2a942f5802e0bd40e18321025a16ca190c1fd0fe6156217ac01705ea070c09685ab03fa1fcc2a842f5802e0bd40e185ed025a169c0fe87f30a9d0bd600b82f5025a16940f9863b0f5e07f42a6431f83e6152a17ac017063e0b8c0e185ed03d21dac06582f4802f1a1400b81c30bda04b43f985650d5a1b1c371832105a615942de82d7066e008423c4017880a1eb40968697002e0b4c33440178ab206d42f185b3035216cc16b8021002e1c2223cc0170e29101620285ed0ced10162f681e9080a1464336445f85de20f217ac5e905ea13d21a0c2ef08a509263d8824885eb13a417a42498d0e17b433c85ed03d2))) (q (ReplayFast.packedGroup 6 0x1c60b287bc80db05543b7406b8ae608742be406188b21fba02bc81900ae0f8c1eb86ec80af206437983a910321562029c16d02e206740744049874a09a41df403f858a1fe201bc1c501b100be224845103c900a61a98409051a110432840278916034200ec32d0fc500661128417005a0d840bd401582d2100a009c58b06be0d6c364401185d61532007c6d500d608fc153400985460aa40308036800f113c22381e2800b104420d839b02f1000e19d86a680030014000808d0006019c395823d04f61c92000c72b00021e62001c01f0003040c0a7800100a60064395806700060afc0268181000e1cc40ae871d00260ed4038800f00121cbc264849305761f2409f84a4800f050c38d80190e56019c0008003057e01340d1872301f6068438e819d0e3e04a40c0814f003a028c0ea8101005e054438c84bf01b6136403680d480070064395806700a6053c0a1871b00021c9c003800300221cc4161804d034206740d1871d0e3e1c8c01381290eaa03ec26084bf05660adc25c87290e5e047c06d834502021c62008c72700321cac0ae8010800700643958727000e0e0c00180a30f2d001e0338001076e0ecc38e873103421f2a001c727000e1c5c00c872b00ce053c0008003002a009c01485410e3e1ca415e804d0bb606741e14003856e000c397401582861c6c01f8723030a005403380530656131c0478009086a21a4398403f80ce12f439883b3086e061c15c8325011d001e029803f02ba1c8c0eb81430e3603e4045814f0e3a07841db853f0fea0994003403f82861c6c07c80190e56019c029814f0002066c02b871d00920edc0ec8139063600fa02bc00100ce066c0a781430e36067c313804d0e5e0b0c08287308033015c00080190e2e09cc393830705061cb2047c0530359006600c808d84e61c9a00cc1430e3603e40c180130872014c0a780190a560ab4193407182861c6c07e872f083a000c058872c80db080c114402580da009202dc4870701015e0ae871c8093063c398800105860622012c1970f95000e160806700921cb41c982db001e1c9c000804d00061cc41d980250e421f4c0d8871d078605542d84025801e000c0d3802480070b040338001009a0124396839305b6050c38d841d001e1c9c0d0819d06521c7438f837f00060edc3aa8301060a024438b4049801e09dc393402580ce007c0ae87270e621c84008c1390e39003e11e8725001e09ec395400f848a08f4007872d00221c5c18482fc802308f4122800f00ce00740a1808b0185003e1548562800f076c25581408007054c049400181ee000438e80030e56003c008870502861c6c003872f022e046408987170e461c64038818d03b600940248427059a12ea024c0110e0a010402d400780221c14020805b00061cac008870502861c6c1c482b1001e000438e801301ee001c38b8115021e1c8c38c818d004a1f02003c0030e560ac4008870502861c6c00780070e4e000438e8049011a0444391818d03b6015c1d8826d048a0c043948029095d0236000871d00221c1404681830125023638c802500e2000c39582b1001e000438e80f703b2109a008c0030e56001c393827d0021016e051801c80af000438e80030e56003c02b80f7031a076c1bd803e80af001c393801980520c9a007c05700b60062003c0030e56001c13a8704800f001c38b808d0172003a046c0030e5609c4396400780061cac15780010e3a03dc046871b00b6001c181872f0232044c391871900e206340ed8025084e028c0538705001f010400e400780061cac046871b00b60abc003872302221c6400780a9011d003e000871d03061c84001872b04ea003a003c0030e56023438d82af00b6000438e818d076e001a046c0030e560abc000871d0286041c086810b0e0a1c64397872300ae0c0c1fb400f80ca1c12001c0030e0a024c001870502861c6c02c80010e3a054c07b80490082023416d83830156028c00780af02121c8c09084b709a2075432783d104010426051838302861c6c02c80010e3a0454088871700e219ba057c0a302861c6c02c80f70c7612fa055c0410006125a046c435001f000438e80030e0a054c0a1871b00b2000438e818301ee010400e80a3035a132426584a90f9212e4090800f0e5e0e1c39680b90e2e0764131808c801f0464007872280ab012402082da80a7016402a80198e36050c382400f822e044c38b80710a6d00260c384cc80030004002c70500070a0413c81610e4900060ae8001036e1c12000c00102121c6c0578047029200040ac80950a8d00060db87170e0a02ac000871b02161c8c086872f020e1c64023814b029208bc1d881d30e6212d415d8191095a127c27e805502bd0006000822f0e61000638280a700a603dc15a8195000a00040018427030e062c004872102fa1c7a002c0a702b2065402980f7001e00640028764801f02ac007815901ee014c0ca8525092a1c640c881110e4505660ac837b829e06da1bbc047029505660ac8704845f0ddc393837b036f010400f40ab815e1c6c08480ab0e2d057e0db8720820b0aec0af8721030e10dc02c8105092606b20cac1d3008e0522004c0090e621c140ca82790e4d0026382822f02b21c8c0eb872300a603dc00441958942074c38280530236022c39180f7077a0ddc0ca814f0e42030424c85570926) (q (ReplayFast.packedGroup 6 0x8942cb404f808e060424580d1022a04b40b0835f10b609441ce804f03861eac3b5807502aa032c3cf82f70662021427784b301ca046c0c580c70186007c11d87c2809f011c0c0848b01a20454096816106be0fbc42d82510bfa013c0c182e10f0a178c2cc404f8302122c2fe804701a20454096816106be0fbc42d8251009e03140a285a10816164a08ac48b008e029a062c181091617f4234885b04a203441ce8047018a013c0bc84cf0b9204540c28145081616620c2c21f043a15a20a2c2f300c104562ca856b0b46102c1128614818b07bc2ce404f84d2013a023c0c5022a011a062c047030a06042338145009203120c2c19307d20612089c1130aee0d6c316408d889e02320c9c48b008d04562458114830b0fbc2da404787d2011a074c66b082e1792024c23d101d011e0248185008e03a40c04189828a203c1ce8622830b0f5c37c411587d20f5c348404787de01241f485b4800f111c227808d013e011c08a800682df0fbc0a3c3e907ae1712062c85b030101262478048818705bc0c9882c800f052c003409b889e111c04640938742166a024c0490d2901a6062820501850126024818101a2216c03480e9048218040fb40698bda11ac198823d101e000c0e78317018901260c080490bda026a024c1810bda02640c28181032211ac1ce818910b603442eb82410bb20f94024826910820b640a380030126173c11c87eb011204c4060810d093601a40bf419184ba216a04dc46b04820cdc1f2804904d2026c185418f87ae1a220c6c22300ee03da035c06b043e08942ee418b8f32031a0c4c42104d60efa0c3c2eb08a5025604a81e081370ef41dd80930136077c2fa837c830b0514235862e830305cc0bac48b07c61a3a089c35f022505ce1f1815682bf10c4217804c82bb103c1904159848e108a0abc3e90d1503fe07f85d082ab0bbc42c415385d6096a0a8c29907f9050e01a80f08283118c2a84139835e06cc026412188c610a4244411986e60132051c0a301e503ee1b2838e81db0e9c22f40e1838a08c43f040df874e1f5206ec3a303d103361d38036817b0bc431440838386020a054c4290ae9028e1a080f480e711d43ca406788121ffa032c365043e033202dc6670f85016602c83db07ce1bba02cc5c3079e171a027c44f08960f140e584c2806f0ff4201819d02d9000600080e101be1d22000c00101ba1ce2017c48b0b6500362e583e3102e0fbc2e0400382ba007c09c80430772000c11e846b02be0704123400382ba04e400f8043077211ac01080a303a6019c0208065040a149c05483bb031200340e481c10f5e05e40fd80d7005e060402d80370f56090c0ac80bd054a000c3b3804f04de1a5a027c7530f060e1402c4037803e060402085288007000c3a8402f82ba04e40068151004100360ae8139003e010c1dc813502be097c235800d038a090a006c15d0a4e019400f806700860ee4054813102be107c09c846b062e0624102802f001a05d40e9803701f6050201bc0fb0ec1003609881750042074c03282050a4e09cc0aa800d0e9900be0ae852700ca007c02183b9015204c40af841f0272008423583170312074c102802f019603b40278073017a00da039c15d00ca06240c6404f803e019c0278065040a008403980bd0ef203ee0a9815707d216da039c0a301861d043a4833100e60e0c25d40ed805e032c0ae852700ca007c0338043077202a4098815f083e04e4010846b062e08140c380bd01da00dc0c28748806f03b413982ab024100be0ae852700ca007c02183b9015204c40af841f0272008423583170312090c0ee802f02860cbc0bf81730caa1242017c52700ca04c40af841f047e00bc32a882f02fd00be00f85bd005e00840518067008a010403282050a4e062c07d838306fe0d1c01b818d0eb903ee0ba8767031a04643bc877d02ae03ea0c6c27302aa1dd20c5c0bd01ea03543a182730e8906260ae801f0152010c1dc83bb027211ac10280210626062409a815f062e061c2f684ff091a16ca0c4c31308d6019c0e0817903f6114c17584ff072a016c0c08151816a1ea2054c15d0272007c0218151077100363ba875f0e7a02f4006405980b202a40ab84b709a207fa001c7750ee61dec3bb87790eb20a6c001418788da0c3c1e3845103f506163a2800101be04860908582830718fc33e81f30b510606235817d838207920bdc2e50ce505e6178845282e3191434681f30b5d05862b6857b03e6160a0afc135073a18c20acc24b0c010036006874a82ab10e40a9c1570b69054623583a5077d05260f98648828700bc04941418e9e003439f413f82d205fa09cc01f0086052208fc11f0afd04a632681f30b7104862b683eb0b0102b6017819f0159047e03b866281f703ec02c81ab0c82048208cc77d030a1de208bc3dd0a02116412982cf063a01841c880e3100d044e1ab85788223183c336402986ca0b3c014404988d20122087c35b053d042e22d840482130d5c16e410786b21f6207cc3e31075017e27386808073017c01c40a981f202a409040ad889202b2082c07f0039040e1b6881d048a1f5a080c359067903de22c87be819b0d5406683f481d3182c42d40b180ee1572057c61f015719240f7869c814f144c34f409388d20c3a048c4290f19023e23381e30cb2079a046c1e50f6a079a045c2ed0fb9) (ReplayFast.packedGroup 6 0x162003c005038200240c08009000a119c0e080370006091c121815b000a001c3d4807f02f500de002846703820e940ac4009800a001c23381c101ea00243da800302fa090c12381e902b50026002800708ce07040f38009016e02d4123824302b5001e0038037000a00ee0e08180806f122c07a80cd000e001423381c101ea074c07340218042056a003c009010a001400481c10fee001423381c1030e001407a80068023070407a85eb015a052a004c7a9000b00140e180090fe605c2004c00500121194008836d05da070c01b87ab048e073a01bc1c3013a091c188400d865a1f9a004c00503860034004854f01a6120c0204009801a00140e182f10282122c07a83cd001a04bc01b829304ba002201bc48b006e013c097803d000a070c006816101ea04640da803a80af167c0f84037817a003600880f500ae00dc02d804f00ca003202dc005038603d405480df00b606c41d3824d002900de02b803680cb01ec0f84057891603d40028011025e0464032805709d50196008800d01ea01ec0634057873e194a008c48b01ea00140e1883f0332004423182430259004603287b1000a070c0088463048603d441f819902590046245806b091600140e180f5036a20fc01e8199002200ee2db85830cda1a4c34e864b0276179a008c0f5002205240f983d10c8d004607a8146801b1eac002c03b000a06740064005800a00ec0a8807b01de003407a848d00220cc4050400d80ae003401d800502a2122c1b6853905da1e94232848d025e091440e83110172075202bc00d007600140a8848b0a721e94246807b048a207405f82d701a21fcc2278808801b015c245800c80af123406e804f02da03d424581b5030a16dc27f869d05ae1e2c02b877881bb122c0b780dd00c906160b6817b891a0cc20b7c16f007505ce216842b0099054607a8185007602f605e847f02a105be1cf81728077122c01d416d82da001201dc03b01ea05bc34e416d81ea064a01dc04f01ea00ec231816c807703d41e6804f000a05c403d812f00761fca0bac849082505c607a81f103fa03d418f4005891605c4002869c82e3001407a816f87da16da02bc1a90bcd001602b800508ca03d402783a3085205ec21481990cd1015e02b869d00ae03d40d5413382c60a24116405781ea05ba002c48b0009003607a812f001900160028133025e03d402b869d07c216da002c005009e118c07a816d874610a41ff81990ce904ce245800502da04cc34e80f507da07620b6c0dd009d04ce06e8004819b04bc1e64005800a122c035c12f00cb03d41e6405781ea05c2002c005006f03d40994005806e122c02780f5000a16da01bc037089e07d201bc48b00ae0334032848d03a2122c07a816f00d600dc0ba81d8806f0e7c01b406b81ea01d40b7801300d605b4342867d0cc219dc22c87fb062900de14b8036819b074403280f500fe07740c24065891603d41e681df091a07ec066804f034201920fdc1df091a07ec0b6806483f7013c1cf81f5901205120efc1d101ea01fc063c0c703e1001634e85e70d261984002869883b7104420785de83b3013c2db41758d260f5434e406583b61a0433b85830cfa1984342817508b2019209dc1a9027600b439d416d82da17c42078604800b06a40024185809e07c2096c247049a061207ac1d901ea122c34e812d03bd07a605b81d083cb0bb441e41e386ae1a120e5c24d0551014e13084ff06620b5c029416d882e104435e40f5825a03d20a8c3a702a105161fe8403085a05b2063c0c707a205120b9c299006d037623184290f1a091406e40f583b2036624581728147028c20884150d15028e2f2840d0bc1014e0e581e10f05010617883488077028c02986a30076010406c40bf80ba02fc07a4185874a06120f0c1e103c61b2a066c2950199078e12982570d69078612a82570d49077e1ef868c83b304b435540538386014c0ec409d813a14bc10a41dd8532195a0edc47508ee19920ecc44f0b49075e123830e83ab0b5c06841d385ce06b20e7c1cf0621034613080d0839f02dc18541b78e6608f40db828704fe0a0c386415b82b61d8c3c041b7836e09ec140871483971e2c35e86d10b561ba20dbc783050a1c3a0d8c48508dd06b622983a1026506ae1f683d30b8d068e16786bc834304bc2ff419f85d220020cec2930a71066e1ab8642832f01f42fd4195865a14d2050c0a100d105861ce816083170b940c541758aaa05d20c9c13304be17ba08cc7b703321f0a07cc3750231016607c8058831f11cc30e400f8066003a0c6c35305e9062e22d844482ab0554349410f882e043a0c2c24f08920f120c0c3a508bd05ee13483c882f309a4188417582f619c20b0c46302f105260a485b482af0b8c3fe4145828a191a0aac64703de186a08ac68706ae19e2073c08503a1030e061856f0b75013e0738115025a0f5c1f7804f0b6105160fa8556822b0f8c027818e81cf0f5c027861b009e0f5c02381ef0c8d039606580e6818f19240fa855a809f013c1f180c702ad034633d844d0e1609ec38840c782ea013e2f680c7009e06041f783e9025a16d2063c04f008e0fa405740c586be0632027c181008e013c095812f0ac9013e0c0804f008e213409683ef0b4d013e238804e81870d7c1ab8570809f060408a812d09160344023816107de030c247804e8187)))) (q (q (ReplayFast.packedGroup 6 0x440504147802207820a0c0110b1104fe00886a08277004443841318022174a097c0110a8504b600886d682530044330412380221a1208fc0110d39047600886a882330044336411780221ac208ac0110b1d044e00886208223004432541098022179a082c0110d3d040e008865c81f700442c140f5802217da077c0110d3103b6174805e8117022c02f40e9868e017a070c81500bd029e0e4848d014d037e0e480a6817311d417283d908ba1e8a00ac0150de902de3f8805e802b001400a4097816e011a040c29900bd00460088080811f025c05c403b825600ea02fc08f00bd03660cf8334809f09143ce403380661b5407840118916013c00280d9047a195400840d9809e08ac06c4011802201a206ec125003d0356019806b011b084401b404981aa04fc0d9804901aa04fc0d9808c81ab00c4024808d819e0232061c0c30057001401540c3800a118c061801187a20042061c47908c6030a060c48d011102a601385a701ea012a049c005009501be03787b8801303040044027804e07cc0498621004e07cc05c4097800a0202013c097000a009a04bc09300021822049c14f005e07ac00081f90cbd023e0028682805f00140174083858210f203fc291011e0ff2037c545000201bc29f853d03e603d429d406f8a8a00040f7853e809305a410b8235011900ae2458068803b0a54151400d801a007400f807f014d007600e801e802b01240548636801b00040068015000a024a00ac01b002a0cb400f401585ce005441c8538802b00340b482e705f220fc2278014801b013c006801b8f4a007a006c005003e037c1968103001a006c0d9802e80370cb4173802b065a1194173801a801b007c19680df02061194173800d0056006e1868375003603e2015c465012e006c07c804d04ce0c2a00dc23302ce0352006c01f0056037c06e832d02a61234002800d026a122c00d82d700dd00361d0825f0dbe020c00640dd803e0cb4232800505ce007417c8769071500ae06e801f065a054c0ba80050a32040c2f9848d0b0a00ac00284a3091a0b9c24582f901420944403807a81bf007c000832d08ca0014173863505f1037600280d7825600ba06ac0d7042d031e23a818a816f03d405b40bf874a001a05ec35302ad02761b0809c81370d4c04d40b78002060a053c001014d02be00088668153000441540a586a214c2040c00101010026000800880bf000402f409f85de075a04ec4170cfd026e204824881330d643ed40958512157a033c39b00cd022600085168107070c228808904be0be419680828127071c076408d82e6037a042c2d70e0101ee000811080db041400f40278002193200fc027003d01a600080ae80c70454245809300d2018c0f780a880d30004034403f807e02942e84069833618f2031c61106ae185a02cc00102aa001437d405788b60212013c0f5004d012e000884c809300042a94047800201ec33e40418002122c053403b825e00be00085ac804f000402b401f800207b2008c00102a900260f880f503d9001e16582c88003011c05c8001091a012a000c09f0002009c0048011013e02f405f809900820ebc00087a508da048c0468491000e09741b1836d007604240314011813e00241ce83af017a11ac05f80010092000c12e8011036e00bc16b4011832e0cc2004c09f000202f4008802707a60022000c0010916012a000c0bf017a000404c801f0e6e0224034401f8002027c05f80bd065a048c00482d5003e00ec16b840f009603842218089008e19dc2c180c700b1010e1b18064803f1ec404f4001813e000405f80bd003e010c091819100760b5c03685ab011b175433b406d81120272031c6030d01012e05e85b280870cc400fc5ed013d004e22a80dc802300443494001817e027c05e85ed000211b404c84f5011a11440e280890886048c2a4801300120ebc03482d504ba0c4c01d82d7047a103c3f683630a461c0c1f483d3016e18e2000c0bd013e02fc2f6812309fe0cc431280430296002416a84910136025406a804b0a4e007c3cc808900c601b4000856c80971ccc0ad825d05ad0026004869c8087010c02582db003e1cca000c0010eae000439a8744817f02f40fb409d88d608f40348317101d004e04e8012813f02f404f80bf0d19031e23b80c7023e1c0a06ec45b0c4102d605a88350c1902f605e812b01b9039e23a80fa81bb027c023868c81a3076c07440bd808e142c05e40cd88ea0d9403240bf8b5e07e430c40bd808e1a7c245869d0262011c05e8467017e062406140c788ea11dc0c786330c1a0e7c0e281e481870f4c34940bf813e1a3205ec435092102e6002869e816f1b3403b8590816b086c31040ad85ca016a054c1e30ced027e04f83df008e1a7204dc467013502863c581a30dd1027e24580470d3d005611f8014813b030c0fc8112812b08dc04a409b84620472049c0050921023e14882c30545021623b821b0a09020609480f5014d01ee30981ef0c7d01ae1d385a480cb103c168405b88ea14ca02cc35d022d01061ce809a8077181c336402185ca0632008c5b103f2186a004c5cd0c3d001e279845102f1001600280090076123400280070f5e119c0e080110666090c12380f5004100460028081000d00260048005000e1ebc0978467038203d404981ad011e0ddc04f8010806f090c0e5400981ea) (q (ReplayFast.packedGroup 6 0x32405b80e901960a2400b807b011603bc23981cc802f00b40dc810e802b023c089400d801a01b409b801f04be0652007c52109c2043c0998018801701a4207807a8013094c0b84003820a000c24680170016034c0a580088017030c001848d002e122c00580a301a2003c24084830b1a006c3ef400f891a005c1cf800f09e20854109816b04ba01fc06a804c801f09742468017003a003c108806a801f123400b839f00fe122c018400b804a00bc001848b091a003c00b8029051200542278403006a0ff40918211085a10ac06184510d36053c005825d0065002e01c8475000a152403185050a02008424580db05ae028401b80f100ba0de41c6833b0e0e1d6c00580f7015100e618e8092806f018c08d812506460e4200ac003091a005c0148289002a00dc10a848100b2122c3ef80110796047a01bc48d0246000c002800f0a9212340318021006a00dc0618017041e11d423d84f901960cfc1b1848907f2135c22f8096806f00a41448003091a005c2008481042500d60018005027500a60018005027600a4001800f004211d42468063000a152400b847b09f20d0c06582170432113c24083fe8053000c002813b000200540a6800f0042123403180050a92122c039836300360094014886a80670a8c018c03305b500a602c825d047a0b5c0508787076e1db2012c003000a04da00dc0c3002a122c1fd802509110056246800f00c600142a480c30006005c245865b012204ec14480150146006c010807306c60484012c20b0499008617180928037000c246801709160054048800f01a6055405b8052802b000c246801708520244061804e801f000c24680170916001400a8463012210a402780030276128c089800301460a2400b800f015e11d41a7847b09f21e3c0b94015800604242468007000200540088197003d005602c8003002e003c002813b0916105400d8015069e02ba00ac39708b611d41e5852d0206031c096400f81a603b4004c08102b1001e0028112800700040828003000e00d423e8009041a00da004c003020a001c23e8483091a00d41198005028603cc0598009001e049c05d862b013d003e00d803501e600540a14009800e050c0828003046a08cc004800f0099005609280868013001c0a1803501e6000c0828483091a00ec0088049024e01f40bc828f055213fc128843f0151001e0108009000e1e9c00f40078042006c08280d9007600440248399000a044c22b80d3000e025a004c0210036036400a8105000601240028113007600440128399000a115c0048150804b041411980dc8043041400180d9002a08d4119803b00920014245802101a605440144015820a001408980a7020a0124002848b0076005401080d302f10086008807b051a047c09180a904b2146c28484de802b041401d801100920e64002811308ae006c00a8009808e001e08b8119051a0b940888123037a11841b2805a8007000c0b38105000e002423280250042003c07c4025806a02340a14009801204142468167004a008401f810d008a0ce2010c02101fd00960828035028608440618036804312340b38021019e16fc06184888043122c10a844b09120154212400982ce034c0a1800f007e05e2003c00302ce01240828005022600ec00880070012008401280d3042a114402f815102a600a6026803101ba03c2012c48b004a1224231816d00b100960088363014e0e6422b81170222046404b81bd051a118405640218916006c24684a706c6032408c80a904b20292004c00302c600ec00880490732101c082800502260fcc28a84f90042129c1b180090191008601d80110092101c1cc800302c60fcc288847307e2041400281130222046404b810b091a0b840918029015100260888119075a02f40ba40078076004402484070732000c0b1841907e614542718105000a044c245848d08fe001c10a845100be048c08f811102320b4c1d6809b012e096400d80a8800f0414246803b00220124203839907e6145427c80cb01a6048c08c84d70bd205d2001c03b002201241cc810508ae085c10980cb019e034c0dd844b000e200c0bf8031007203ac00184890832057c02c800904a217e40a34009827a141c28680670231000e246811709160d8c23f8003034a013407c80bf00b202e4010811c8007000c004400788660414245848d034e084c227844b0376085c06980cf007600440248399080e001422b8149026a04e40d980070912057c163802500b217440b78118800f032c245800506c6020c162800701f2174402c811702de02e408e4135800a04d2024c10501de012401741798296017a0bac0a902e7006c04b4171863a1852052c28d023e02a405284f70246138428d416f82de019c287851d023e0884091416f883601a2010c36301f200840b6c41b023d00861cd8021012d05a614680ee82c303b417d4117869e0d4c08b415b81da0d8c103831310260be411f815880bf0d2402f41598696017a0abc34d00bd055614b805e82a70dc402f415186de017a069c0d300bd052e178805e81cf0bb402f406f869e039a013c02700dd05260d7802e8283050406cc48d020903261b6805e801303240044041811e0102014c0ef04aa00a402f82e901a6036200ac7cd00bd004600880148013004400440598022016205ac0110169014e00880528143) (ReplayFast.packedGroup 4 0x140898003000a15240058203016a00941c180630056122c050800f01de01ec02584770a5a135426d84e90a421384004831d04a6057403280610162157c15088110f0a03f4028836300f20a24145836b05be13ec0ab849d019601c4011400f800a01ec0028549004a00ac0018203016a11dc00d839f0096035c12980950289001e1ef801080070014246808900560084003848d0252002c002801d000613140a0801308f613b427184b1003e005c2458109008e03ec016810f05120064076800f01ca056200cc04b027e0c52007c14108f6140c03a8018800f001c07d80030251001e0008005003a04c409480170042002c0128013000e00ac014810906aa11ec27184db0232025c088809d001e0b9408583ab002100a61698118802700140094025800a0302007c00f02d2043a010c129091a0014044800301f60074084801f005a1234001801d091600f408f82d30109006600c814108f6138c03a80ed02c20bfc18982510142201c14e80e30512045402180e880330b4c080806f0031007e002807a803b00bc095801b89ca0042005c48b000a002a00cc0ed0b0d005e0018015002e122c06f4017823e00040828111021200540de80fb001a024c208848d0392131400b84750042159c062401783921044044800d012601dc22d814101ce))) (q (ReplayFast.packedGroup 2 0xe741df83c1048a1f7c07788270026035c146878f0ee2059407a4013801a09141c180ed01d208f419a815a801f002c0028003040602d40128477003e0d6422d852d09aa207c2708009001a00ac0008047063203340ae806501da0d8c1b48367025e044407480e10512032c08381bf041205dc11380268013) (q (ReplayFast.packedGroup 1 0x1408980250706122c16b802b003e0b4c1ac8009001a00140018203016a11dc005845b00ae0264280851d09f2003c21d83d307be106402c801108c6) (ReplayFast.packedGroup 0 0x2041400a80410156000c3d880068007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13192 : (runProg 6 (evenMask 217) (s13192,get4 s13192 0) p13192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h32 h36 h52 h63 h64 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s13192 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u28 Z1419 28) u32 32),(R (R Z2769 u118 118) u125 125),(R Z5308 u124 124)⟩,⟨Z485,(R u52 (R u36 Z1834 36) 52),(R u128 Z3246 128),(R (R (R Z5630 u32 32) u96 96) u124 124)⟩,⟨(R u7 Z719 7),Z2189,Z3759,Z6083⟩,⟨Z1129,Z2453,(R (R Z4988 u32 32) u96 96),Z7799⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u62 Z1518 62),Z2857,(R (R (R Z5350 u32 32) u96 96) u124 124)⟩,⟨(R (R Z545 u67 67) u73 73),Z1950,Z3385,Z5709⟩,⟨(R Z783 u32 32),Z2255,Z3833,Z6890⟩,⟨(R u71 Z1174 71),(R u121 (R u97 Z2541 97) 121),Z5098,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u97 (R u65 Z1694 65) 97),(R u57 Z2936 57),(R (R Z5435 u32 32) u96 96)⟩,⟨(R Z593 u92 92),(R u71 Z2012 71),Z3505,Z5754⟩,⟨Z942,Z2319,(R (R Z4451 u32 32) u96 96),Z7048⟩,⟨(R u121 Z1265 121),(R Z2661 u116 116),Z5180,(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1764 u66 66) u100 100),(R u57 Z3034 57),(R (R (R Z5519 u32 32) u96 96) u124 124)⟩,⟨Z657,(R u57 Z2086 57),Z3675,(R Z5834 u63 63)⟩,⟨(R u82 Z1008 82),(R u62 Z2368 62),Z4861,Z7439⟩,⟨(R Z1388 u92 92),(R u52 Z2679 52),(R (R Z5241 u32 32) u96 96),(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1472,(R u62 Z2780 62),(R (R Z5314 u32 32) u96 96)⟩,⟨(R (R Z491 u66 66) u73 73),Z1871,(R Z3263 u125 125),(R (R Z5638 u32 32) u96 96)⟩,⟨(R u71 Z736 71),Z2233,Z3778,Z6834⟩,⟨(R u7 Z1141 7),Z2463,Z5014,Z7823⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1574 u32 32),Z2862,Z5369⟩,⟨(R u28 Z552 28),(R (R Z1975 u110 110) u118 118),Z3425,(R Z5723 u124 124)⟩,⟨(R u1 Z823 1),(R u36 Z2260 36),Z3866,Z6895⟩,⟨Z1195,Z2560,(R (R Z5118 u32 32) u96 96),Z1195⟩⟩,⟨⟨(R u71 Z331 71),(R u97 (R u65 Z1701 65) 97),(R u121 Z2956 121),(R (R Z5440 u32 32) u96 96)⟩,⟨(R Z598 u92 92),(R u71 Z2021 71),Z3547,(R Z5772 u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2344 u110 110) u125 125),(R (R Z4786 u32 32) u96 96),Z7077⟩,⟨Z1288,Z2665,(R Z5189 u63 63),Z1288⟩⟩,⟨⟨(R u71 Z368 71),(R u97 Z1805 97),(R u121 Z3058 121),(R (R Z5604 u32 32) u96 96)⟩,⟨Z680,(R u121 Z2115 121),Z3710,(R Z5850 u124 124)⟩,⟨Z1058,Z2408,Z4904,Z7470⟩,⟨(R Z1392 u92 92),(R u52 (R u36 Z2683 36) 52),(R (R (R Z5246 u32 32) u63 63) u96 96),(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1490,(R u62 Z2787 62),(R (R Z5342 u32 32) u96 96)⟩,⟨Z518,Z1900,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R Z5644 u32 32) u96 96)⟩,⟨(R u71 Z745 71),Z2241,Z3805,Z6864⟩,⟨(R u7 Z1149 7),(R Z2480 u64 64),(R Z5049 u124 124),(R u7 Z1149 7)⟩⟩,⟨⟨Z287,Z1592,Z2869,(R Z5380 u124 124)⟩,⟨(R u28 Z565 28),(R u7 Z1986 7),Z3456,(R Z5736 u124 124)⟩,⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R (R Z2289 u100 100) u124 124),Z3875,Z6900⟩,⟨Z1215,Z2613,(R (R Z5122 u32 32) u96 96),Z1215⟩⟩,⟨⟨(R u7 Z336 7),Z1712,(R u121 Z2963 121),Z5460⟩,⟨Z629,(R u36 Z2042 36),Z3583,(R Z5786 u124 124)⟩,⟨(R u28 Z975 28),(R u62 Z2354 62),(R (R Z4830 u32 32) u96 96),Z7244⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R u52 Z2671 52),Z5204,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R u36 Z1823 36),(R u52 (R u28 Z3091 28) 52),(R (R Z5608 u32 32) u96 96)⟩,⟨(R (R Z702 u94 94) u110 110),(R u121 (R u97 Z2126 97) 121),Z3733,(R Z5858 u124 124)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2443,Z4914,Z7673⟩,⟨(R u28 Z1402 28),Z2719,(R Z5266 u124 124),(R u28 Z1402 28)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z1498 u94 94) u125 125),Z2825,(R (R Z5346 u32 32) u96 96)⟩,⟨Z529,(R u97 Z1914 97),Z3357,(R (R (R Z5648 u32 32) u96 96) u124 124)⟩,⟨(R u71 Z751 71),(R u36 Z2247 36),Z3823,Z6885⟩,⟨(R u71 Z1167 71),(R u57 Z2512 57),(R Z5072 u63 63),(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1603 u96 96),(R u52 Z2897 52),(R Z5410 u124 124)⟩,⟨Z581,(R u7 Z1996 7),Z3472,(R Z5748 u124 124)⟩,⟨Z917,Z2295,Z3881,Z6941⟩,⟨(R Z1234 u96 96),Z2632,(R (R (R Z5126 u32 32) u63 63) u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u7 Z342 7),Z1729,(R u62 (R u57 Z2971 57) 62),Z5481⟩,⟨(R (R Z651 u69 69) u73 73),(R Z2078 u100 100),Z3610,Z5819⟩,⟨(R u52 (R u28 Z990 28) 52),(R u62 Z2362 62),(R (R Z4834 u32 32) u96 96),Z7349⟩,⟨(R u28 Z1349 28),(R u52 Z2675 52),Z5215,(R u28 Z1349 28)⟩⟩,⟨⟨Z460,(R u52 (R u36 Z1828 36) 52),(R u62 Z3192 62),(R (R (R Z5616 u32 32) u63 63) u96 96)⟩,⟨(R u7 Z710 7),(R (R Z2183 u110 110) u122 122),Z3739,(R Z5867 u63 63)⟩,⟨(R Z1098 u18 18),Z2449,Z4945,Z7723⟩,⟨(R u28 Z1409 28),Z2758,(R Z5290 u124 124),(R u28 Z1409 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1447,(R (R Z2770 u118 118) u125 125),(R Z5309 u63 63)⟩,⟨(R (R Z487 u66 66) u73 73),(R u52 (R u36 Z1835 36) 52),(R u128 Z3247 128),(R (R (R Z5631 u32 32) u63 63) u96 96)⟩,⟨(R u7 Z722 7),Z2207,Z3762,Z6151⟩,⟨(R u7 Z1135 7),Z2454,(R (R (R Z4989 u32 32) u96 96) u124 124),Z7808⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 Z1519 62),Z2858,(R (R (R Z5351 u32 32) u63 63) u96 96)⟩,⟨Z546,(R (R Z1971 u110 110) u118 118),Z3386,Z5710⟩,⟨Z785,(R u36 Z2256 36),Z3837,Z6892⟩,⟨(R u71 Z1175 71),(R u121 Z2544 121),Z5107,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u97 (R u65 Z1695 65) 97),(R u57 Z2945 57),(R (R Z5436 u32 32) u96 96)⟩,⟨(R Z595 u92 92),(R u71 Z2013 71),Z3527,(R Z5759 u124 124)⟩,⟨Z943,Z2320,(R (R (R Z4461 u32 32) u96 96) u124 124),Z7061⟩,⟨(R u121 Z1268 121),(R Z2662 u116 116),(R Z5181 u124 124),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1765,(R u121 Z3055 121),(R Z5549 u124 124)⟩,⟨Z663,(R u57 Z2089 57),Z3677,(R Z5835 u124 124)⟩,⟨Z1023,Z2401,(R Z4866 u124 124),Z7464⟩,⟨(R Z1389 u92 92),(R u52 (R u36 Z2680 36) 52),(R (R Z5243 u32 32) u96 96),(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1484,(R u62 Z2781 62),(R (R Z5327 u32 32) u96 96)⟩,⟨Z493,Z1874,(R u128 (R u126 Z3292 126) 128),(R (R Z5640 u32 32) u96 96)⟩,⟨(R u71 Z739 71),Z2236,Z3782,Z6856⟩,⟨(R u7 Z1145 7),Z2472,(R Z5019 u124 124),(R u7 Z1145 7)⟩⟩,⟨⟨Z247,(R (R Z1578 u32 32) u63 63),Z2865,Z5374⟩,⟨(R u28 Z554 28),(R (R Z1976 u110 110) u118 118),Z3427,Z5725⟩,⟨(R u82 Z903 82),(R u36 Z2262 36),Z3868,Z6896⟩,⟨(R Z1203 u32 32),(R u52 Z2563 52),(R (R Z5119 u32 32) u96 96),(R Z1203 u32 32)⟩⟩,⟨⟨(R u71 Z332 71),(R u97 (R u65 Z1703 65) 97),(R u121 Z2957 121),(R (R (R Z5441 u32 32) u96 96) u124 124)⟩,⟨Z599,(R u71 Z2023 71),Z3548,(R Z5777 u124 124)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2346 u110 110) u125 125),(R (R Z4800 u32 32) u96 96),Z7121⟩,⟨(R u28 Z1300 28),(R u52 Z2667 52),(R Z5190 u124 124),(R u28 Z1300 28)⟩⟩,⟨⟨(R u71 Z369 71),Z1808,(R u121 Z3059 121),(R (R Z5605 u32 32) u96 96)⟩,⟨Z683,(R u121 (R u97 Z2117 97) 121),Z3712,(R (R Z5852 u63 63) u124 124)⟩,⟨Z1064,(R Z2427 u63 63),Z4907,Z7479⟩,⟨(R u28 Z1396 28),(R u52 Z2684 52),Z5261,(R u28 Z1396 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1495 u94 94) u125 125),(R u62 Z2789 62),(R (R Z5343 u32 32) u96 96)⟩,⟨Z519,(R u97 Z1902 97),Z3326,(R (R (R Z5645 u32 32) u96 96) u124 124)⟩,⟨(R u71 Z746 71),Z2242,Z3806,Z6865⟩,⟨(R u71 Z1158 71),Z2485,Z5058,(R u71 Z1158 71)⟩⟩,⟨⟨Z288,Z1594,Z2874,(R Z5395 u124 124)⟩,⟨Z573,(R u7 Z1990 7),Z3458,(R Z5737 u63 63)⟩,⟨(R u82 (R (R Z913 u66 66) u81 81) 82),(R Z2291 u124 124),Z3876,Z6925⟩,⟨Z1220,(R u52 Z2619 52),(R (R Z5123 u32 32) u96 96),Z1220⟩⟩,⟨⟨(R u7 Z339 7),(R u36 Z1723 36),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5463 u63 63)⟩,⟨Z635,Z2044,Z3586,(R (R Z5788 u63 63) u124 124)⟩,⟨(R u52 Z977 52),(R u62 Z2356 62),(R (R Z4831 u32 32) u96 96),Z7268⟩,⟨Z1341,(R u52 (R u36 Z2672 36) 52),(R Z5206 u124 124),Z1341⟩⟩,⟨⟨(R u1 Z398 1),(R u52 (R u36 Z1824 36) 52),(R u62 (R u57 Z3129 57) 62),(R (R Z5609 u32 32) u96 96)⟩,⟨(R (R Z703 u94 94) u110 110),Z2157,Z3735,(R Z5860 u124 124)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2444,(R (R Z4924 u32 32) u96 96),Z7708⟩,⟨(R u28 Z1403 28),Z2740,(R Z5267 u63 63),(R u28 Z1403 28)⟩⟩⟩,⟨⟨⟨Z184,(R u62 Z1507 62),Z2826,(R (R Z5347 u32 32) u96 96)⟩,⟨Z538,Z1925,Z3372,(R (R (R Z5649 u32 32) u63 63) u96 96)⟩,⟨Z758,(R u36 Z2250 36),Z3824,Z6886⟩,⟨(R u71 Z1169 71),(R u57 Z2518 57),(R (R Z5075 u32 32) u96 96),(R u71 Z1169 71)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1604 u96 96),(R Z2902 u64 64),(R (R Z5432 u32 32) u96 96)⟩,⟨Z585,(R u7 Z1997 7),Z3498,(R Z5749 u63 63)⟩,⟨Z926,Z2310,(R (R Z4139 u32 32) u96 96),Z6960⟩,⟨Z1235,Z2652,Z5150,Z1235⟩⟩,⟨⟨(R u7 Z343 7),(R u97 Z1743 97),(R u62 (R u57 Z2972 57) 62),(R Z5487 u63 63)⟩,⟨Z652,(R Z2081 u100 100),Z3611,(R Z5821 u124 124)⟩,⟨(R u82 Z997 82),(R u62 Z2364 62),(R (R Z4835 u32 32) u96 96),Z7365⟩,⟨Z1358,(R u52 (R u36 Z2676 36) 52),Z5218,Z1358⟩⟩,⟨⟨Z478,(R u52 (R u36 Z1830 36) 52),(R (R u62 Z3194 62) u64 64),(R (R Z5617 u32 32) u96 96)⟩,⟨(R u7 Z713 7),(R (R Z2185 u110 110) u122 122),Z3752,(R (R Z5868 u63 63) u124 124)⟩,⟨(R Z1101 u18 18),Z2450,(R (R Z4953 u32 32) u96 96),Z7727⟩,⟨(R u28 Z1410 28),Z2761,Z5294,(R u28 Z1410 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1461,(R u62 Z2774 62),(R Z5310 u124 124)⟩,⟨(R (R Z488 u66 66) u73 73),(R u52 (R u36 Z1837 36) 52),Z3255,(R (R (R Z5636 u32 32) u96 96) u124 124)⟩,⟨(R u7 Z723 7),Z2222,Z3763,Z6713⟩,⟨(R u7 Z1137 7),Z2459,(R Z5010 u124 124),Z7812⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u62 Z1520 62),Z2859,Z5363⟩,⟨Z547,(R Z1973 u118 118),Z3388,(R Z5715 u124 124)⟩,⟨Z795,(R u36 Z2257 36),Z3854,Z6893⟩,⟨Z1177,(R u121 (R u97 Z2547 97) 121),(R (R Z5116 u32 32) u96 96),Z1177⟩⟩,⟨⟨(R u71 Z322 71),(R u97 (R u65 Z1698 65) 97),(R u57 Z2948 57),(R (R Z5437 u32 32) u96 96)⟩,⟨(R Z596 u92 92),(R u71 Z2018 71),Z3531,Z5761⟩,⟨Z952,Z2336,(R (R (R Z4463 u32 32) u96 96) u124 124),Z7063⟩,⟨(R u121 Z1274 121),(R Z2663 u116 116),Z5184,(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z366 71),(R u36 Z1770 36),(R u121 Z3056 121),(R Z5564 u124 124)⟩,⟨Z675,(R u57 Z2095 57),Z3707,(R (R Z5837 u63 63) u124 124)⟩,⟨Z1032,Z2402,(R Z4881 u124 124),Z7465⟩,⟨(R Z1390 u92 92),(R u52 Z2681 52),(R (R Z5244 u32 32) u96 96),(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1485,(R u62 Z2783 62),(R Z5338 u124 124)⟩,⟨Z514,Z1879,(R u128 (R u126 Z3293 126) 128),(R (R (R Z5641 u32 32) u96 96) u124 124)⟩,⟨(R u71 Z740 71),Z2238,Z3801,Z6858⟩,⟨(R u7 Z1146 7),(R Z2475 u64 64),Z5029,(R u7 Z1146 7)⟩⟩,⟨⟨Z267,(R Z1579 u63 63),Z2866,Z5375⟩,⟨Z557,(R u7 Z1981 7),Z3428,(R Z5730 u124 124)⟩,⟨(R u82 Z905 82),Z2272,Z3873,Z6897⟩,⟨(R Z1207 u32 32),(R Z2585 u18 18),(R (R Z5120 u32 32) u96 96),(R Z1207 u32 32)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u97 (R u65 Z1704 65) 97),(R u121 Z2961 121),(R (R (R Z5442 u32 32) u63 63) u96 96)⟩,⟨Z609,(R u36 Z2035 36),Z3550,(R Z5781 u124 124)⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2347 u125 125),(R (R Z4827 u32 32) u96 96),Z7241⟩,⟨(R Z1313 u18 18),(R u52 Z2668 52),(R (R Z5195 u32 32) u96 96),(R Z1313 u18 18)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1816 u67 67) u100 100),(R u121 Z3060 121),(R (R (R Z5606 u32 32) u96 96) u124 124)⟩,⟨(R Z699 u94 94),(R u121 Z2121 121),Z3713,Z5854⟩,⟨(R (R Z1070 u69 69) u81 81),Z2439,(R (R Z4908 u32 32) u96 96),Z7618⟩,⟨(R u28 Z1397 28),(R u52 (R u36 Z2685 36) 52),Z5264,(R u28 Z1397 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1496 u94 94) u125 125),(R u62 Z2790 62),(R (R Z5344 u32 32) u96 96)⟩,⟨Z525,(R u97 Z1903 97),Z3351,(R (R (R Z5646 u32 32) u63 63) u96 96)⟩,⟨(R u71 Z748 71),Z2243,Z3808,Z6874⟩,⟨(R u71 Z1161 71),(R Z2502 u110 110),Z5059,(R u71 Z1161 71)⟩⟩,⟨⟨Z293,Z1595,Z2878,(R Z5401 u124 124)⟩,⟨Z574,(R u7 Z1993 7),Z3469,(R Z5741 u124 124)⟩,⟨(R u82 (R (R Z914 u66 66) u81 81) 82),(R (R Z2293 u100 100) u124 124),Z3877,Z6927⟩,⟨(R Z1230 u96 96),(R u52 Z2620 52),(R (R Z5124 u32 32) u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u7 Z340 7),(R u36 Z1724 36),(R u62 (R u57 Z2966 57) 62),Z5466⟩,⟨(R (R Z646 u69 69) u73 73),(R u36 Z2047 36),Z3589,(R Z5800 u124 124)⟩,⟨(R u52 (R u28 Z979 28) 52),(R u62 Z2358 62),(R (R Z4832 u32 32) u96 96),Z7300⟩,⟨(R u28 Z1346 28),(R u52 Z2673 52),Z5211,(R u28 Z1346 28)⟩⟩,⟨⟨Z440,(R u36 Z1825 36),(R u62 (R u57 Z3130 57) 62),(R (R Z5610 u32 32) u96 96)⟩,⟨(R (R Z704 u94 94) u110 110),Z2159,Z3737,(R (R Z5862 u63 63) u124 124)⟩,⟨Z1076,Z2446,(R (R Z4939 u32 32) u96 96),Z7714⟩,⟨(R u28 Z1404 28),Z2741,(R Z5275 u124 124),(R u28 Z1404 28)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u62 Z1509 62),(R Z2850 u63 63),(R (R Z5348 u32 32) u96 96)⟩,⟨(R (R Z540 u67 67) u73 73),Z1945,Z3373,(R (R (R Z5650 u32 32) u96 96) u124 124)⟩,⟨(R Z779 u32 32),(R u36 Z2253 36),Z3827,Z6888⟩,⟨(R u71 Z1171 71),(R u121 Z2535 121),(R Z5087 u63 63),(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u97 (R u65 Z1689 65) 97),(R (R Z2927 u116 116) u118 118),(R (R Z5433 u32 32) u96 96)⟩,⟨Z587,(R u71 Z2007 71),Z3501,(R Z5750 u124 124)⟩,⟨Z938,Z2316,(R (R Z4263 u32 32) u96 96),Z6985⟩,⟨(R u57 Z1239 57),Z2658,(R Z5170 u124 124),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z361 71),(R u97 Z1744 97),(R u57 Z3032 57),(R Z5506 u124 124)⟩,⟨Z653,(R Z2082 u100 100),Z3620,(R Z5822 u63 63)⟩,⟨(R u82 Z999 82),(R u62 Z2365 62),(R (R (R Z4836 u32 32) u96 96) u124 124),Z7388⟩,⟨Z1378,(R u52 Z2677 52),(R (R Z5222 u32 32) u96 96),Z1378⟩⟩,⟨⟨Z479,(R u36 Z1831 36),(R u128 Z3244 128),(R (R (R Z5623 u32 32) u96 96) u124 124)⟩,⟨(R u7 Z714 7),(R Z2186 u122 122),Z3756,(R Z5869 u124 124)⟩,⟨(R u82 Z1103 82),Z2451,(R (R Z4966 u32 32) u96 96),Z7787⟩,⟨(R u28 Z1414 28),(R (R Z2766 u118 118) u125 125),(R Z5296 u124 124),(R u28 Z1414 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z1470,(R u62 Z2777 62),(R (R Z5312 u63 63) u124 124)⟩,⟨(R (R Z490 u66 66) u73 73),(R u52 (R u36 Z1838 36) 52),Z3257,(R (R (R Z5637 u32 32) u63 63) u96 96)⟩,⟨(R u71 Z733 71),Z2224,Z3775,Z6774⟩,⟨(R u7 Z1139 7),Z2461,Z5013,Z7818⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1564,Z2860,Z5365⟩,⟨Z551,(R (R Z1974 u110 110) u118 118),Z3422,Z5717⟩,⟨(R Z809 u96 96),(R u36 Z2259 36),Z3861,Z6894⟩,⟨Z1182,(R u121 (R u97 Z2550 97) 121),(R (R Z5117 u32 32) u96 96),Z1182⟩⟩,⟨⟨(R u71 Z330 71),(R u97 (R u65 Z1700 65) 97),(R u121 Z2955 121),(R (R Z5438 u32 32) u96 96)⟩,⟨(R Z597 u92 92),(R u71 Z2019 71),Z3545,(R Z5766 u124 124)⟩,⟨Z961,(R (R Z2342 u110 110) u125 125),(R (R Z4755 u32 32) u96 96),Z7075⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z2664 u116 116),(R Z5185 u124 124),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u71 Z367 71),(R u97 Z1802 97),(R u121 Z3057 121),(R Z5583 u63 63)⟩,⟨Z677,(R u121 Z2112 121),Z3708,(R Z5848 u124 124)⟩,⟨Z1051,Z2406,(R Z4887 u124 124),Z7469⟩,⟨(R Z1391 u92 92),(R u52 (R u36 Z2682 36) 52),(R (R (R Z5245 u32 32) u96 96) u124 124),(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1487,(R u62 Z2786 62),(R (R Z5341 u32 32) u96 96)⟩,⟨Z515,(R u97 Z1898 97),(R u128 (R u126 Z3304 126) 128),(R (R (R Z5642 u32 32) u63 63) u96 96)⟩,⟨(R u71 Z742 71),Z2239,Z3803,Z6859⟩,⟨(R u7 Z1148 7),(R Z2478 u64 64),(R Z5040 u124 124),(R u7 Z1148 7)⟩⟩,⟨⟨Z268,Z1591,Z2868,Z5378⟩,⟨(R u28 Z563 28),(R u7 Z1984 7),Z3455,Z5734⟩,⟨(R u82 Z908 82),Z2275,Z3874,Z6898⟩,⟨Z1209,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z5121 u32 32) u96 96),Z1209⟩⟩,⟨⟨Z334,(R u97 Z1706 97),(R u121 Z2962 121),Z5457⟩,⟨Z628,(R u36 Z2041 36),Z3566,(R Z5784 u124 124)⟩,⟨Z970,(R u62 Z2351 62),(R (R Z4828 u32 32) u96 96),Z7243⟩,⟨(R u82 Z1322 82),(R u52 (R u36 Z2669 36) 52),Z5197,(R u82 Z1322 82)⟩⟩,⟨⟨Z386,(R u52 (R u36 Z1821 36) 52),(R Z3069 u124 124),(R (R (R Z5607 u32 32) u63 63) u96 96)⟩,⟨(R (R Z701 u94 94) u110 110),(R u121 (R u97 Z2123 97) 121),Z3715,(R Z5855 u124 124)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2441,Z4911,Z7623⟩,⟨(R u28 Z1398 28),(R u52 (R u36 Z2686 36) 52),Z5265,(R u28 Z1398 28)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z1497 u94 94) u125 125),(R u62 Z2792 62),(R (R Z5345 u32 32) u96 96)⟩,⟨Z526,Z1905,Z3353,(R (R Z5647 u32 32) u96 96)⟩,⟨(R u71 Z749 71),(R u36 Z2244 36),Z3818,Z6884⟩,⟨(R u71 Z1165 71),(R u57 Z2509 57),(R (R Z5060 u32 32) u96 96),(R u71 Z1165 71)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1598,(R u52 Z2885 52),(R Z5406 u124 124)⟩,⟨Z576,(R u7 Z1995 7),Z3471,Z5747⟩,⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R (R Z2294 u100 100) u124 124),Z3878,Z6939⟩,⟨(R Z1233 u96 96),(R u52 Z2623 52),(R (R (R Z5125 u32 32) u96 96) u124 124),(R Z1233 u96 96)⟩⟩,⟨⟨(R u7 Z341 7),(R u36 Z1726 36),(R u62 (R u57 Z2970 57) 62),(R Z5472 u63 63)⟩,⟨(R (R Z647 u69 69) u73 73),(R Z2077 u100 100),Z3609,(R Z5814 u124 124)⟩,⟨(R u52 (R u28 Z988 28) 52),(R u62 Z2360 62),(R (R Z4833 u32 32) u96 96),Z7302⟩,⟨(R u28 Z1347 28),(R u52 (R u36 Z2674 36) 52),Z5214,(R u28 Z1347 28)⟩⟩,⟨⟨Z459,(R u52 (R u36 Z1826 36) 52),(R u62 (R u57 Z3131 57) 62),(R (R (R Z5615 u32 32) u96 96) u124 124)⟩,⟨Z705,Z2162,Z3738,(R Z5866 u124 124)⟩,⟨Z1079,Z2448,Z4942,Z7719⟩,⟨(R u28 Z1408 28),Z2744,(R Z5283 u124 124),(R u28 Z1408 28)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u62 Z1510 62),Z2852,(R (R Z5349 u32 32) u96 96)⟩,⟨(R (R Z541 u67 67) u73 73),Z1948,Z3382,(R (R (R (R Z5652 u32 32) u63 63) u96 96) u124 124)⟩,⟨(R Z782 u32 32),Z2254,Z3830,Z6889⟩,⟨(R u71 Z1172 71),(R u121 Z2538 121),(R (R Z5089 u32 32) u96 96),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z317 7),(R u97 (R u65 Z1692 65) 97),(R u57 Z2935 57),(R (R Z5434 u32 32) u96 96)⟩,⟨Z590,(R u71 Z2010 71),Z3503,(R (R Z5752 u63 63) u124 124)⟩,⟨Z940,Z2318,(R (R Z4319 u32 32) u96 96),Z6987⟩,⟨(R u57 Z1242 57),(R Z2660 u116 116),Z5178,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z362 71),(R u97 Z1746 97),(R u57 Z3033 57),(R (R Z5508 u63 63) u124 124)⟩,⟨Z654,Z2083,Z3674,(R Z5833 u124 124)⟩,⟨Z1002,(R u62 Z2367 62),(R (R (R Z4837 u32 32) u63 63) u96 96),Z7437⟩,⟨Z1381,(R u52 (R u36 Z2678 36) 52),(R (R Z5236 u32 32) u96 96),Z1381⟩⟩,⟨⟨Z482,(R u52 (R u36 Z1832 36) 52),(R u128 Z3245 128),(R (R (R Z5624 u32 32) u63 63) u96 96)⟩,⟨(R u7 Z716 7),(R (R Z2187 u110 110) u122 122),Z3758,(R (R Z5871 u63 63) u124 124)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2452,(R Z4977 u124 124),Z7798⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z2767 u118 118) u125 125),Z5307,(R (R u28 Z1415 28) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13192 ok13192)
