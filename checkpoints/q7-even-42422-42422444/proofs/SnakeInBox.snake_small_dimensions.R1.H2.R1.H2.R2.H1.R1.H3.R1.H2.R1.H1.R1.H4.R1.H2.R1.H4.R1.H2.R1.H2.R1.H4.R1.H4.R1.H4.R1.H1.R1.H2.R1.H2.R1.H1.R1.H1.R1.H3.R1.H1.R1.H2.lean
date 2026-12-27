import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37248 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244383) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 94568469331996) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705583) (lf 131956025983066) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457315920) (lf 107762474844186) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1400971) (lf 819738704393715736) (lf 1400971) (lf 1400971)) (node (lf 99517145063557) (lf 8265096200508301541416) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973270537) (lf 8855473100950141190230) (lf 5973270537) (lf 5973270537)) (node (lf 62129856929895) (lf 891809489148756016) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 1080966174479351866) (lf 10403094675) (lf 10403094675)) (node (lf 6862972516324592599178) (lf 7822338320538517733428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223437) (lf 7231979435594699227144) (lf 6510223437) (lf 6510223437)) (lf 7986667575)) (node (node (lf 2214797333) (lf 6346436649659320827928) (lf 2214797333) (lf 2214797333)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 999917328870719638) (lf 7231817312605183361044) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 53328528777233) (lf 119857237147676) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 139654083887216) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7305793446681575456800) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980775231620) (lf 1053925885017407512) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 9371999957110039068772) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485287) (lf 7674737355146901635140) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801187861) (lf 15301959780) (lf 46732801187861) (lf 46732801187861)) (node (lf 95119232770189) (lf 8634058110177997701172) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 9127526408) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17114579134)) (node (node (lf 87971199090824) (lf 7822239225953552613400) (lf 87971199090824) (lf 87971199090824)) (node (lf 12148170901) (lf 8634031091878768312378) (lf 12148170901) (lf 12148170901)) (node (lf 52232909905995) (lf 855765298966937620) (lf 52232909905995) (lf 52232909905995)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 1008894837687255184) (lf 9371981903129110954012) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6778691653) (lf 8265105231896812109908) (lf 6778691653) (lf 6778691653)) (node (lf 125909249589412) (lf 855774095059959844) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695879) (lf 1053928084040663068) (lf 1695879) (lf 1695879)) (node (lf 2751782949) (lf 126455380754476) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104516) (lf 13959651408) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317723713584) (lf 999910174259609674) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7822230220957885309074) (lf 1035944471856726100) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 7305604284502109274124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178765)) (node (node (lf 120409073868947) (lf 128653061865496) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617260679318) (lf 9371981919621785370682) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332690034775) (lf 738672808166719510) (lf 53332690034775) (lf 53332690034775)) (lf 3162431))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351717) (lf 8486322021404397453352) (lf 1351717) (lf 1351717)) (node (lf 5839052867) (lf 8634112170965712289876) (lf 5839052867) (lf 5839052867)) (node (lf 130857387475110) (lf 11140792358) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 9731940489) (lf 12080701492) (lf 9731940489) (lf 9731940489)) (node (lf 96768366002312) (lf 9371999926323713490988) (lf 96768366002312) (lf 96768366002312)) (node (lf 6375989323) (lf 5903651732698609958920) (lf 6375989323) (lf 6375989323)) (lf 811059)) (node (node (lf 118208171532435) (lf 1144037459983581280) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494582086001678942224) (lf 8855401025763917086774) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 96766418878476) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 88521223397517) (lf 8412679151501408124952) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325083) (lf 125358553464916) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099727) (lf 1071939182068957206) (lf 122610245099727) (lf 122610245099727)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 14966595743) (lf 8633886960198017777692) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 128657893703776) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101313232) (lf 999883785980543002) (lf 15101313232) (lf 15101313232))) (node (node (lf 80999653353768227677749252) (lf 10200743947) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436549) (lf 8412679160297501147176) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973352457) (lf 9372026971011221946454) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574767) (lf 11811881008) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 8633913991695749628042) (lf 8486421107193269551156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223377) (lf 7305793433487435923464) (lf 6510223377) (lf 6510223377)) (lf 1007723)) (node (node (lf 48930482233353) (lf 94568200896536) (lf 48930482233353) (lf 48930482233353)) (node (lf 12148170899) (lf 7822338323837052616762) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 6125039689778361270292) (lf 48934106603545) (lf 48934106603545)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 88521357631641) (lf 128653330300956) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624713411) (lf 9371900864724097204300) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 891800693055733792) (lf 15772442819) (lf 15772442819))) (node (node (lf 647215) (lf 810733703893778460) (lf 647215) (lf 647215)) (node (lf 127005338443943) (lf 8412535047308448284716) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 76974069055500) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773485231) (lf 114362363281476) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235091) (lf 15704612970) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686285) (lf 9371972909123995729972) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 32437539397651) (lf 102264782405656) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 8265105217603160948794) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 8191246162823429537812) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 3422871587) (lf 6715389554328785485864) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 8855401042256591503444) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 936838888352776228) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7600842271574581133446) (lf 11275395112) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 2751782921) (lf 7896161321232462676012) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 5903588682303826657288) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175186096) (lf 13959364688) (lf 16175186096) (lf 16175186096))) (node (node (lf 1237015) (lf 1008923973604081750) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 7822338321638029361206) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 6272613637970259607564) (lf 48933972254741) (lf 48933972254741)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 7896125281440327368728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 450601) (lf 116561923440716) (lf 450601) (lf 450601)) (node (lf 69825364451415) (lf 765694405930991638) (lf 69825364451415) (lf 69825364451415)) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528894275589) (lf 9371783751342576058408) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 9371999948313946046548) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355992209000575549514) (lf 855777393594843178) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10805715081) (lf 981883684142137396) (lf 10805715081) (lf 10805715081)) (node (lf 58827831861283) (lf 7822257255745224917044) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 7305631303900850290696) (lf 14027448523) (lf 14027448523)) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 1080990363735162982) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318390276241) (lf 9371954895824997842998) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151174) (lf 891789697939456012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293467)) (node (node (lf 88521223348365) (lf 9371909843336049639448) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911211163) (lf 139652204838996) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612319) (lf 7231844337501482516506) (lf 140202699612319) (lf 140202699612319)) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 12819095703) (lf 9371765730346996776988) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833775) (lf 128658162139236) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101198496) (lf 738678305724858400) (lf 15101198496) (lf 15101198496))) (node (node (lf 112710479126669) (lf 954846693215076376) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412526037914533249156) (lf 8412724196293774934056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 8855491117547673960538) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 8781532989073698357310) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741897609229) (lf 8265096207105371308084) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 7674737322161552801800) (lf 132506252353743) (lf 132506252353743)) (lf 2089087)) (node (node (lf 84122774184073) (lf 9371720692151699734552) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824099) (lf 8633995063081749282874) (lf 12550824099) (lf 12550824099)) (node (lf 5973401625) (lf 7305631310497920057364) (lf 5973401625) (lf 5973401625)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938201) (lf 8486457122796149047324) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161600707) (lf 8634085144969901506636) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 1071944679627096096) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1302673) (lf 10470121500) (lf 1302673) (lf 1302673)) (node (lf 127005875364007) (lf 8633913990591875072044) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456714) (lf 10738425888) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 9372026984762366017710) (lf 111063962566726) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516071190661) (lf 17046790270) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719403) (lf 8043618185729653817398) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 7231799293808627335180) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 8633913979596758794264) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 8265123232001670463546) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 9932832788) (lf 122610245066907) (lf 122610245066907)) (lf 3178809))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 12013838499) (lf 7895981175048344272936) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 9371927890719907987540) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563297027211302) (lf 792724799788285990) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 1035920282600914984) (lf 3288473613) (lf 3288473613)) (node (lf 3288670217) (lf 9371900847131911159852) (lf 3288670217) (lf 3288670217)) (node (lf 936861435992506508) (lf 5903624711100845686792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007735) (lf 15972810840) (lf 1007735) (lf 1007735))) (node (node (lf 84023517546404981246148614) (lf 1144031962425442390) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819226791) (lf 8265096208204882935862) (lf 12819226791) (lf 12819226791)) (node (lf 1531270608053633044) (lf 720652912099065868) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244303)) (node (node (lf 18143888236557) (lf 8265096191712208519192) (lf 18143888236557) (lf 18143888236557)) (node (lf 335897) (lf 125358016593996) (lf 335897) (lf 335897)) (node (lf 123710025195727) (lf 8191210135125922136086) (lf 123710025195727) (lf 123710025195727)) (lf 3195211))) (node (node (node (lf 756688309946753158) (lf 3473791) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 95119098552483) (lf 119858042454056) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035945575395639430) (lf 8412724221582542372950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407411962027) (lf 909820589123387434) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 963870385144250422) (lf 14027071633) (lf 14027071633)) (node (lf 90068884532267569981440010) (lf 117659824472116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 738665111585325064) (lf 13893198023) (lf 13893198023)) (lf 974951)) (node (node (lf 1253401) (lf 6862891440528599253016) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 9371999931821271629878) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122609976631495) (lf 9395961868) (lf 122609976631495) (lf 122609976631495)) (lf 3490077)) (node (node (lf 2214846491) (lf 8412724187497681911832) (lf 2214846491) (lf 2214846491)) (node (lf 1532061) (lf 126458199326806) (lf 1532061) (lf 1532061)) (node (lf 8265145767599913156766) (lf 747682206444732442) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 9371783744745506291740) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298398) (lf 131956831289446) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7181492323) (lf 96767761055776) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 981868290979348504) (lf 112711552966797) (lf 112711552966797)) (node (lf 88858040197222780681601030) (lf 9371972902526925963304) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 9371972933313251541088) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058063) (lf 936853182003937342) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004497941) (lf 14630871130) (lf 29139004497941) (lf 29139004497941)) (node (lf 1351106279510409228) (lf 9371900851529957670964) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132506252353681) (lf 909801897425715208) (lf 132506252353681) (lf 132506252353681)) (lf 14093884496544902398014)) (node (node (lf 720660063086346376) (lf 8264952076524132401176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187621) (lf 8043735281518988918842) (lf 3557187621) (lf 3557187621)) (node (lf 5973385241) (lf 738671708655091732) (lf 5973385241) (lf 5973385241)) (lf 3375405))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 8264866511433774596240) (lf 8634058096983858167836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8338874188302428700867) (lf 9371981929517390020684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195719848296484) (lf 93469494558756) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433739) (lf 981870490002604060) (lf 1433739) (lf 1433739)) (node (lf 8486322024707362447494) (lf 117659287601196) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921925) (lf 13154345028) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372022478413690945710) (lf 13288276038) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136348821) (lf 963886877818667092) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 6125012663782550487052) (lf 14430134467) (lf 14430134467)) (lf 3178761)) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617327796375) (lf 9371954898024021098554) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489179290) (lf 8191048005539336503318) (lf 122060489179290) (lf 122060489179290)) (lf 3440955))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 15235080355) (lf 6863008542915004121128) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 8855446078252865290324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 855775194571587622) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 11543863340) (lf 5435957257) (lf 5435957257)) (node (lf 97318121808009) (lf 8855401020266358947884) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465227) (lf 7010438362724686807048) (lf 5436465227) (lf 5436465227)) (lf 1007715)) (node (node (lf 100615582834835) (lf 1080983766665396314) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695688749) (lf 8855392018564662329398) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295908500) (lf 7453250294686092181516) (lf 14295908500) (lf 14295908500)) (lf 3162391)) (node (node (lf 1279039888305635340) (lf 8855392002071987912728) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104751532957909034) (lf 139651667968076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862871) (lf 7674755344256643710998) (lf 140202833862871) (lf 140202833862871)) (lf 3457357))) (node (node (node (lf 352267) (lf 756688309610414104) (lf 352267) (lf 352267)) (node (lf 125906229436579) (lf 128654135607336) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973270597) (lf 8486529212276024311894) (lf 5973270597) (lf 5973270597)) (node (lf 130857655943338) (lf 122057199960106) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 126455917625396) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714439) (lf 7010555456314998652936) (lf 16040714439) (lf 16040714439)) (lf 8523800663)) (node (node (lf 2214797335) (lf 8264843990133075312664) (lf 2214797335) (lf 2214797335)) (node (lf 1080961228892078224) (lf 117660227125306) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122060220809414) (lf 8191029990041315360788) (lf 122060220809414) (lf 122060220809414)) (lf 3244321)) (node (node (lf 4228112411) (lf 9371954879332323426328) (lf 4228112411) (lf 4228112411)) (node (lf 102266662387868) (lf 123159932829786) (lf 102266662387868) (lf 102266662387868)) (node (lf 9371950412022486253726) (lf 7231979445490303877146) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3473755))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (node (lf 10805829787) (lf 98966515908636) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 139652607492186) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457315872) (lf 891797394520850458) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1663115) (lf 837753102903230488) (lf 1663115) (lf 1663115)) (node (lf 125906229469349) (lf 8412670153098246389800) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973352517) (lf 9371981935014948159574) (lf 5973352517) (lf 5973352517)) (node (lf 69826572574827) (lf 909823887658270768) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013707411) (lf 1144016569262653498) (lf 12013707411) (lf 12013707411)) (node (lf 8633859947400709554314) (lf 7896125296833490157620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965261) (lf 855758701897170952) (lf 7583965261) (lf 7583965261)) (lf 974937)) (node (node (lf 1677893641) (lf 92369177608216) (lf 1677893641) (lf 1677893641)) (node (lf 12282405043) (lf 128655343566906) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 7305604288900155785236) (lf 53332287348821) (lf 53332287348821)) (lf 3227941))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 10625473221738958618640) (lf 123155772080156) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5033730115) (lf 7896161338824648720460) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 7674728328156437577760) (lf 15772475619) (lf 15772475619))) (node (node (lf 253969) (lf 1143997877296545816) (lf 253969) (lf 253969)) (node (lf 100616656707747) (lf 7527091331768779194412) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206375243971) (lf 8855491124144743727206) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 891820484265033796) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83417800140907063963435012) (lf 15436144742) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234445) (lf 8412724202890844700724) (lf 11611234445) (lf 11611234445)) (node (lf 1080987069898653840) (lf 1071931485487562760) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 140203706269886)) (node (node (lf 1269787) (lf 7896026202248525037592) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 8855392020763685584954) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 104463537258516) (lf 52232909840411) (lf 52232909840411)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 2617548835) (lf 8855491083462813499420) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8412679184486756958292) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369535652) (lf 891802892078989348) (lf 15369535652) (lf 15369535652))) (node (node (lf 1433759) (lf 1080949681804935196) (lf 1433759) (lf 1433759)) (node (lf 22542605918217) (lf 128654404042796) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104460) (lf 1007704) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723467824) (lf 13556711498) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7822230218758660702340) (lf 1080980468130512980) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 128655075131446) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 7674539165976971395084) (lf 1744981) (lf 1744981)) (lf 3195149)) (node (node (lf 6862900449933387776138) (lf 131951596797976) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104465886920854) (lf 8855491099955487916090) (lf 104465886920854) (lf 104465886920854)) (node (lf 69825498701915) (lf 6272640665065582018582) (lf 69825498701915) (lf 69825498701915)) (lf 3244351))) (node (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (node (lf 55528357437477) (lf 102265856147496) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912925767) (lf 8855473099850629562452) (lf 6912925767) (lf 6912925767)) (node (lf 1071983720075411622) (lf 792726998811541546) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10805715085) (lf 12080734260) (lf 10805715085) (lf 10805715085)) (node (lf 96768365985928) (lf 100067638165556) (lf 96768365985928) (lf 96768365985928)) (node (lf 7449731147) (lf 693629115311538184) (lf 7449731147) (lf 7449731147)) (lf 679987)) (node (node (lf 118209782145171) (lf 1053967666459263076) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318524526761) (lf 9371909859828724056118) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 7231979437793722482700) (lf 52232775721031) (lf 52232775721031)) (lf 3326231)) (node (node (lf 10805813403) (lf 8486466127796380549144) (lf 10805813403) (lf 10805813403)) (node (lf 12550824107) (lf 126458065109076) (lf 12550824107) (lf 12550824107)) (node (lf 140202699612375) (lf 6125039693076896153626) (lf 140202699612375) (lf 140202699612375)) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 10671579287) (lf 9371756723147742019612) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866551) (lf 131956428636256) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101313184) (lf 10335485978) (lf 15101313184) (lf 15101313184))) (node (node (lf 81000833945388945089052676) (lf 10201686040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6641602578041397330052) (lf 8855401018067335692328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1477229061658427460) (lf 8412724223781565628506) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 69826438324327) (lf 7305793463174249873470) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 14227767307) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 8633995059783214399540) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461298487312) (lf 7674728314962298044424) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1007707)) (node (node (lf 5972959257) (lf 7822194189957278826520) (lf 5972959257) (lf 5972959257)) (node (lf 12550856883) (lf 8043699252721969889338) (lf 12550856883) (lf 12550856883)) (node (lf 6510288983) (lf 6272613642368306118676) (lf 6510288983) (lf 6510288983)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3391851) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954589) (lf 139648446742556) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161584323) (lf 8412679180088710447180) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 909815091565248544) (lf 15772442787) (lf 15772442787))) (node (node (lf 81605370723245044590002182) (lf 810733704162213916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 127005875314855) (lf 9371765739143089799212) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314768067) (lf 9396248588) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203773452495) (lf 999906875724726340) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108525670547) (lf 16107233392) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611185293) (lf 8634112153373526245428) (lf 11611185293) (lf 11611185293)) (node (lf 6107619411) (lf 7305577262904345001996) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 50029725442067) (lf 7822257240352062128152) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228309031) (lf 8412679170193105797178) (lf 4228309031) (lf 4228309031)) (node (lf 12765696388194831515674) (lf 909808494495481876) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6644097059) (lf 6862963506918730334248) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 9371909876321398472788) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 999889283538681892) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187857) (lf 11274616843) (lf 1187857) (lf 1187857)) (node (lf 3288670245) (lf 8265096202707324796972) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 630578720528236552) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124760752) (lf 122059750096976) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 47832447000599) (lf 1035945571368353878) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 8486421108292781178934) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522516036) (lf 7010483400919983849484) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326221)) (node (node (lf 8043618172539877081226) (lf 8265060162915189489688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 450585) (lf 117661435084876) (lf 450585) (lf 450585)) (node (lf 69825364451407) (lf 792716003695263766) (lf 69825364451407) (lf 69825364451407)) (lf 3408201))) (node (node (node (lf 684626317392527492) (lf 3383707) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88253503491431971867082756) (lf 112161460944936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 9372026969911710318676) (lf 127008023109831) (lf 127008023109831)) (node (lf 13355992209000575549482) (lf 104465013653546) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 11879456905) (lf 1053941278180196404) (lf 11879456905) (lf 11879456905)) (node (lf 90067113590792198824411146) (lf 8043618184630142189620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 7674566185375712411656) (lf 14027448519) (lf 14027448519)) (lf 1728691)) (node (node (lf 7896026202252887867526) (lf 1080992562489983082) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030833321) (lf 8486529194683838267446) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 909804096448970764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375389)) (node (node (lf 10805813397) (lf 8265123213309972791320) (lf 10805813397) (lf 10805813397)) (node (lf 855786745484361882) (lf 119861129461846) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202699579599) (lf 7305631313796454940698) (lf 140202699579599) (lf 140202699579599)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 14966579351) (lf 102265050841116) (lf 14966579351) (lf 14966579351)) (node (lf 140200551833759) (lf 131956697071716) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 747685504979615776) (lf 1859683) (lf 1859683))) (node (node (lf 112711552868493) (lf 963853892201398296) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412526040113556504708) (lf 8855446054063609479208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 9371999951612480929882) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090831) (lf 891817185730150462) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 14362001419) (lf 1220629) (lf 1220629)) (node (lf 26941055082509) (lf 8412670159695316156468) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 891787498916200456) (lf 132506252353741) (lf 132506252353741)) (lf 69826438225983)) (node (node (lf 88520954929289) (lf 6862999526919656341528) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824083) (lf 8855355991966666555450) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 720657310145576980) (lf 6510288981) (lf 6510288981)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 123705863938193) (lf 8634031075386093895708) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 8855464088253328293964) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542276) (lf 747687704002871332) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1433745) (lf 954848891969896476) (lf 1433745) (lf 1433745)) (node (lf 6715398561535624495238) (lf 9371783753541599313964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8634058123378647646346) (lf 90168208588836) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 936857580050448454) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108257235077) (lf 1080976069815566412) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288719399) (lf 9371783759039157452854) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 7453160222693544607756) (lf 14295916739) (lf 14295916739)) (lf 3482023)) (node (node (lf 85232590957989897410068490) (lf 112160387203096) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 8412697184591615311930) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1071938082557329428) (lf 122610245001371) (lf 122610245001371)) (lf 3277113))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 15235063971) (lf 8043555127638289121320) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839618) (lf 8412724220483030745172) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407143526599) (lf 96768163708966) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 1053934681110429736) (lf 5435957261) (lf 5435957261)) (node (lf 97318121824421) (lf 8265105209906579554348) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260748) (lf 666607517547266056) (lf 114362968260748) (lf 114362968260748)) (node (lf 974947) (lf 130856782774366) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279848181766) (lf 1008926172627337306) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040452263) (lf 8412670160794827784246) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522401300) (lf 738667310608580620) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260687)) (node (node (lf 15944730714125) (lf 8412670144302153367576) (lf 15944730714125) (lf 15944730714125)) (node (lf 1405152774043533336) (lf 126457528238156) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 140202833862875) (lf 104463671476246) (lf 140202833862875) (lf 140202833862875)) (lf 3293515))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 99517145063587) (lf 123156577386536) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575865442438) (lf 8486511197877514797142) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411765419) (lf 999892582073565226) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 1026920779927552054) (lf 14027202705) (lf 14027202705)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 90169080578056) (lf 14966972619) (lf 14966972619)) (lf 974935)) (node (node (lf 18143619768341) (lf 85772107743256) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026328744) (lf 9372026953419035902006) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 122609976631447) (lf 1071933684510818316) (lf 122609976631447) (lf 122609976631447)) (lf 3522845)) (node (node (lf 2214846487) (lf 8486511163792654336024) (lf 2214846487) (lf 2214846487)) (node (lf 1482925) (lf 128657222615126) (lf 1482925) (lf 1482925)) (node (lf 9371954918371161194654) (lf 765696604954247194) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 18144022470681) (lf 112160655638556) (lf 18144022470681) (lf 18144022470681)) (node (lf 1144019321196232862) (lf 139653412798566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504023779) (lf 7231979448788838760480) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 1008889888743620632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 88859811084653856798556166) (lf 98967589650476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 9371981940512506298464) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058031) (lf 114361960628286) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292645) (lf 8265105214304626065460) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670284) (lf 936823495189987336) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 140203773386943)) (node (node (lf 87971199107220) (lf 8486313005409049673752) (lf 87971199107220) (lf 87971199107220)) (node (lf 3557072917) (lf 8265096210403906191418) (lf 3557072917) (lf 3557072917)) (node (lf 794713) (lf 747678907909849108) (lf 794713) (lf 794713)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 1008894837821505688) (lf 8412724189696705167388) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1613893) (lf 9371999943915899535436) (lf 1613893) (lf 1613893)) (node (lf 125909316706469) (lf 792723700276658212) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 1008892087766876188) (lf 1695883) (lf 1695883)) (node (lf 8486322024707295297670) (lf 119858310889516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 936857582399258694) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 8781650087062056714310) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 981901276328181844) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 14430134419) (lf 6272586616372495335436) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 120409073885339) (lf 123155503644696) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642742935) (lf 8634103149472806371386) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410617757850) (lf 7010483406417541988374) (lf 120410617757850) (lf 120410617757850)) (lf 3473723))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (node (lf 12013887651) (lf 100066832859176) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 9371954912317672259668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857387704518) (lf 104464745218086) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 3288604689) (lf 954857688331354156) (lf 3288604689) (lf 3288604689)) (node (lf 792726454291169416) (lf 8634058105779951190060) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465223) (lf 7305586267904576503816) (lf 5436465223) (lf 5436465223)) (lf 1007699)) (node (node (lf 118207768879251) (lf 1144034161180262490) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 9371900852629469298742) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112082825364) (lf 765688908372852748) (lf 117112082825364) (lf 117112082825364)) (lf 3211543)) (node (node (lf 1279038238836817932) (lf 9371900836136794882072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104751532957909018) (lf 117661971955796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025162911) (lf 909809594007109654) (lf 123710025162911) (lf 123710025162911)) (lf 3490125))) (node (node (node (lf 614411) (lf 774702708119928856) (lf 614411) (lf 614411)) (node (lf 99517413531813) (lf 131952670539816) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294601) (lf 8634103164865969160278) (lf 4765294601) (lf 4765294601)) (node (lf 129207784521898) (lf 855780692129726512) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812111379) (lf 1008908580441292858) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040845519) (lf 792708307113869320) (lf 16040845519) (lf 16040845519)) (lf 8523800631)) (node (node (lf 48930482233367) (lf 8486204919017992585240) (lf 48930482233367) (lf 48930482233367)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 122060220809366) (lf 6125012668180596998164) (lf 122060220809366) (lf 122060220809366)) (lf 3277089)) (node (node (lf 6375596059) (lf 9371981900930087698456) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 125358956118106) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 855768597501820954) (lf 1843297) (lf 1843297)) (lf 3490139))))) (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 10805829783) (lf 8043591149838238384156) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070564040734) (lf 125359358771296) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401054597152) (lf 909811793030365210) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155085) (lf 10200743943) (lf 1155085) (lf 1155085)) (node (lf 125905424130181) (lf 9371900844932887904296) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436383241) (lf 8855491115348650704982) (lf 5436383241) (lf 5436383241)) (node (lf 62129856929871) (lf 936845485422542896) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 13691347020) (lf 14161191059) (lf 14161191059)) (node (lf 8633913991695816810634) (lf 8043699249423435006004) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192781) (lf 104462731952136) (lf 62128917192781) (lf 62128917192781)) (lf 25233899608)) (node (node (lf 5972893717) (lf 7895963151853741735960) (lf 5972893717) (lf 5972893717)) (node (lf 12550840499) (lf 131953878499386) (lf 12550840499) (lf 12550840499)) (node (lf 5973401685) (lf 693635712381304852) (lf 5973401685) (lf 5973401685)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046200935750735069642768) (lf 125354795368476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 8634031101774372962380) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 882793493800976416) (lf 15504007363) (lf 15504007363))) (node (node (lf 385041) (lf 1143997877564981272) (lf 385041) (lf 385041)) (node (lf 127004935774371) (lf 7822239236948668891180) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314784459) (lf 9372026982006338224234) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994799) (lf 108864805060676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86321931657363) (lf 15436177510) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 8634085131775761973300) (lf 11879686309) (lf 11879686309)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (lf 140203706269886)) (node (node (lf 32437673631771) (lf 8412535036313332006936) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148056213) (lf 9371900854828492554298) (lf 12148056213) (lf 12148056213)) (node (lf 12765696389844703002698) (lf 882786896731209748) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260721))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 2885984291) (lf 9371999917527620468764) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 8486466160781729382484) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 108862657576996) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 774711504212951080) (lf 1695903) (lf 1695903)) (node (lf 3288670247) (lf 139649520484396) (lf 3288670247) (lf 3288670247)) (node (lf 1495237412451287052) (lf 5460866824533992112136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507191877809) (lf 1071967769371279434) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957683957892) (lf 981902375571374166) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 131953610063926) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369477) (lf 693631314334793740) (lf 48933972369477) (lf 48933972369477)) (lf 3244301)) (node (node (lf 8043492070650799079562) (lf 139648178307096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855784546461073558) (lf 9371999934020294885434) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701911) (lf 747680007421476886) (lf 69825498701911) (lf 69825498701911)) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 3506557) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528894308389) (lf 8043618178033072422952) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 9371981933915436531796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 96768432144426) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 954862086109429812) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 7896026217641687826484) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7010483398720960593928) (lf 7449731143) (lf 7449731143)) (lf 13651140118577370775602)) (node (node (lf 118209782210711) (lf 1080989264223535204) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849709) (lf 9371927874227233570870) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 855760900920426508) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 86322065875085) (lf 8634040080386325397528) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550758555) (lf 128657088397396) (lf 12550758555) (lf 12550758555)) (node (lf 122610245099679) (lf 6272613645666841002010) (lf 122610245099679) (lf 122610245099679)) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 12819095707) (lf 100066027552796) (lf 12819095707) (lf 12819095707)) (node (lf 140200551866543) (lf 139653010145376) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709957996704) (lf 1071941381092212762) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 81000834017446539126980612) (lf 918817896196046872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8412526040113757855906) (lf 8412697174696010661928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1477229060987322376) (lf 8855473103149164445786) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 110620845065368920025317422) (lf 882809986475393086) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 14228217940) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131685) (lf 9371864822732938641460) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573325) (lf 882780299661443080) (lf 123709085573325) (lf 123709085573325)) (lf 1007675)) (node (node (lf 5972893705) (lf 7895981166252251250712) (lf 5972893705) (lf 5972893705)) (node (lf 12282388643) (lf 8265060181606887161914) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 7010483405318030360596) (lf 6510288983) (lf 6510288983)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954585) (lf 8043735265026314502172) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 8634058123372137234508) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 999887084515426336) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187979) (lf 819740903148535836) (lf 1187979) (lf 1187979)) (node (lf 100617059360931) (lf 102266124582956) (lf 100617059360931) (lf 100617059360931)) (node (lf 8043708269824413548682) (lf 720658412006014998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773452463) (lf 13154058308) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283283) (lf 16107266160) (lf 117110136283283) (lf 117110136283283)) (node (lf 792728653582860428) (lf 9371999930721760002100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 666609716570521612) (lf 6107586627) (lf 6107586627)) (lf 3260675)) (node (node (lf 50031738724379) (lf 7896044216647034552344) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309015) (lf 8855401027962940342330) (lf 4228309015) (lf 4228309015)) (node (lf 104576584825607806998102042) (lf 936830092259754004) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3506485))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (node (lf 11208532131) (lf 94569274638376) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 8265123246295321624660) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 11006574628) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1140957193) (lf 11275427880) (lf 1140957193) (lf 1140957193)) (node (lf 26940786647049) (lf 8486457131592242069548) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 5534689829625983565832) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124760752) (lf 14898937944) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84022336846697872777953286) (lf 1053959969877868630) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 9371864823832450269238) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522515988) (lf 7231844329804901122060) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162383)) (node (node (lf 1286173) (lf 8855355973274968883224) (lf 1286173) (lf 1286173)) (node (lf 434217) (lf 119860458373196) (lf 434217) (lf 434217)) (node (lf 105784551419033653416149022) (lf 7305766419586253045782) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457353))) (node (node (node (lf 756683911430455428) (lf 3408255) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 8412697199984778100822) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355992207350703931434) (lf 107763548586026) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14026940553) (lf 12214919222) (lf 14026940553) (lf 14026940553)) (node (lf 90068884478223274941366282) (lf 112162266251316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 720650713075810312) (lf 14966989007) (lf 14966989007)) (lf 15168323762)) (node (node (lf 7896026205551489900678) (lf 1080992562758418538) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833297) (lf 9371972910223507357750) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511405016791359471638) (lf 936825694213242892) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391773)) (node (node (lf 10805813389) (lf 8634058094784834912280) (lf 10805813389) (lf 10805813389)) (node (lf 1532085) (lf 123159664394326) (lf 1532085) (lf 1532085)) (node (lf 140202699579551) (lf 720660608680460314) (lf 140202699579551) (lf 140202699579551)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 14966841503) (lf 7822257242551085383708) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 139653278580836) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6913040483) (lf 765699903489130528) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479093893) (lf 963853892469833752) (lf 112710479093893) (lf 112710479093893)) (node (lf 8412526040113757855876) (lf 8486529186987256873000) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 58829979639883) (lf 9372026973210245202010) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 108864402407486) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 15944596496403) (lf 14362435670) (lf 15944596496403) (lf 15944596496403)) (node (lf 1351106279510458404) (lf 8486457135990288580660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 123709085556881) (lf 8191246156226359771144) (lf 123709085556881) (lf 123709085556881)) (lf 14093884496544902529118)) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (node (lf 6863008549520194945170) (lf 9371864826031473524794) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288981) (lf 7231862348601457147924) (lf 6510288981) (lf 6510288981)) (lf 3260715))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 8412679153700431380508) (lf 123705863905425) (lf 123705863905425)) (node (lf 14161633475) (lf 8634112166567665778764) (lf 14161633475) (lf 14161633475)) (node (lf 195719848542244) (lf 91270471270436) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1695889) (lf 954848892238331932) (lf 1695889) (lf 1695889)) (node (lf 8486285992611741450374) (lf 112161729380396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 104461859749950) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9372026984762365821102) (lf 114362497499206) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136316053) (lf 1080976070084001868) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 112162400469046) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 7674521151578461880332) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 87421711769747) (lf 116558433779736) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841255) (lf 8634058113476532584506) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 7010456384819777716246) (lf 122060489244874) (lf 122060489244874)) (lf 3359035))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (node (lf 11476983971) (lf 8264916056523206393896) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 8486511196778003169364) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 7231979452087373643814) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 819749699509993516) (lf 2214731785) (lf 2214731785)) (node (lf 92919941079177) (lf 8412679162496524402732) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713499443340) (lf 5682272789415183171592) (lf 112713499443340) (lf 112713499443340)) (lf 974931)) (node (node (lf 84023517546408279781031942) (lf 1026940571136852058) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040583343) (lf 8486457137089800208438) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 90169349013516) (lf 117112149942421) (lf 117112149942421)) (lf 3293455)) (node (node (lf 18143888187405) (lf 8486457120597125791768) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 128656551526476) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 7453367393773962166294) (lf 123710025195679) (lf 123710025195679)) (lf 3391821))) (node (node (node (lf 106507) (lf 702645113813434392) (lf 106507) (lf 106507)) (node (lf 125905424130211) (lf 125355600674856) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857656139978) (lf 11409227818) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7674638256168252833928) (lf 12483354682) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102815948431523) (lf 123157382692916) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 747672310840082440) (lf 16040714443) (lf 16040714443)) (lf 974903)) (node (node (lf 1677910037) (lf 7822122132363240767512) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026328720) (lf 112162668904506) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 5903633724897170210836) (lf 118211661586583) (lf 118211661586583)) (lf 3178785)) (node (node (lf 6375612447) (lf 8634085116382599184408) (lf 6375612447) (lf 6375612447)) (node (lf 1482909) (lf 131955757547606) (lf 1482909) (lf 1482909)) (node (lf 9371954918371161129118) (lf 792718202718519322) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 53328528793629) (lf 116558702215196) (lf 53328528793629) (lf 53328528793629)) (node (lf 1144019320927797406) (lf 131957099724906) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772459235) (lf 855771896036704288) (lf 15772459235) (lf 15772459235))) (node (node (lf 7526974222789667537028) (lf 1026904287253135384) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 88859811120682653817520134) (lf 8412526040109193527340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 9371999954911015813216) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735759) (lf 999903577189843006) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 15033524320) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 9371909858729212428340) (lf 11879686315) (lf 11879686315)) (node (lf 1008921229322190992) (lf 114358336749576) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114710238)) (node (node (lf 84122707067016) (lf 8633886957998994522136) (lf 84122707067016) (lf 84122707067016)) (node (lf 1387137825643986964) (lf 8412670162993851039802) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510288921) (lf 765693306419363860) (lf 6510288921) (lf 6510288921)) (lf 3522861))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821505680) (lf 8634085118581622439964) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5704884293) (lf 9372026965513663807564) (lf 5704884293) (lf 5704884293)) (node (lf 15369781444) (lf 96768029491236) (lf 15369781444) (lf 15369781444))) (node (node (lf 1302663) (lf 1026906486276390940) (lf 1302663) (lf 1302663)) (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 108859906261062) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 130855172161606) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 1008922873824018516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 7010456379322219577356) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 120407194820755) (lf 125354526933016) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465887019174) (lf 9371972912422530613306) (lf 104465887019174) (lf 104465887019174)) (node (lf 999919527894007962) (lf 720658409657204758) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 7822239234749645635624) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 8855464092651374805076) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 130857387704486) (lf 107763280150566) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 5436088337) (lf 1080958477897957420) (lf 5436088337) (lf 5436088337)) (node (lf 96768366002340) (lf 8634085127377715462188) (lf 96768366002340) (lf 96768366002340)) (node (lf 7449747535) (lf 675614716802023432) (lf 7449747535) (lf 7449747535)) (lf 1007667)) (node (node (lf 100615985504407) (lf 1144034161448697946) (lf 100615985504407) (lf 100615985504407)) (node (lf 62125695672337) (lf 8412679167994082541622) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112082825364) (lf 93467883945996) (lf 117112082825364) (lf 117112082825364)) (lf 3227927)) (node (node (lf 1279039888305586188) (lf 8043744270026546003992) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11585104749883086422042) (lf 119860995244116) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 999881586957287446) (lf 140202833862863) (lf 140202833862863)) (lf 3342673))) (node (node (node (lf 1155211) (lf 810731504870522904) (lf 1155211) (lf 1155211)) (node (lf 95119098552453) (lf 139649252048936) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973352519) (lf 8855464093750886432854) (lf 5973352519) (lf 5973352519)) (node (lf 1071985919098699946) (lf 104465416306736) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812127763) (lf 1026922978950807610) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 131953475846196) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 96766150443016) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 1677910025) (lf 8633778871607937433624) (lf 1677910025) (lf 1677910025)) (node (lf 3691421747) (lf 123157785346106) (lf 3691421747) (lf 3691421747)) (node (lf 118211594469526) (lf 6272586620770541846548) (lf 118211594469526) (lf 118211594469526)) (lf 3293473)) (node (node (lf 4228112407) (lf 6346436651858344083484) (lf 4228112407) (lf 4228112407)) (node (lf 34638576148511) (lf 126458467762266) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690018337) (lf 8191210137324945391642) (lf 53332690018337) (lf 53332690018337)) (lf 3539291))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 8486313007608072929308) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 126458870415456) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025113761) (lf 936833390794637338) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 42334217805837) (lf 10201653272) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565637) (lf 8265105207707556298792) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973254153) (lf 9371999949413457674326) (lf 5973254153) (lf 5973254153)) (node (lf 69826572574823) (lf 999895880608448560) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 14227767303) (lf 10403111059) (lf 10403111059)) (node (lf 8633913990596238000266) (lf 8412634130898297126964) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096337) (lf 8781505937789120135176) (lf 7584096337) (lf 7584096337)) (lf 1040507)) (node (node (lf 2214797321) (lf 8264898033328603856920) (lf 2214797321) (lf 2214797321)) (node (lf 12148170915) (lf 139650460008506) (lf 12148170915) (lf 12148170915)) (node (lf 5973401685) (lf 84672327663636) (lf 5973401685) (lf 5973401685)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 10625756950164884619280) (lf 126454307012636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13356277955) (lf 8855392030659290234956) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7674737335355692335136) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 774704907143184412) (lf 385055) (lf 385055)) (node (lf 100617059377319) (lf 8264961094718503436332) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509461699) (lf 855760903269236748) (lf 129206509461699) (lf 129206509461699)) (node (lf 140203773485263) (lf 936856480538820676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516071190675) (lf 15704580202) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390243469) (lf 8634103146174271488052) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 6272559594774731063308) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 50029859676187) (lf 9371765728147973521432) (lf 50029859676187) (lf 50029859676187)) (node (lf 99517749035156) (lf 8043744288718243676218) (lf 99517749035156) (lf 99517749035156)) (node (lf 12765696389844703002650) (lf 891794095985967124) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309873))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 2886000675) (lf 9372026939125384740892) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 8634040113371674230868) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 909817290588504100) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 11274616839) (lf 1695919) (lf 1695919)) (node (lf 26940786663433) (lf 8633995055385167888428) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082885) (lf 5682227753418909384712) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175186128) (lf 122059347443786) (lf 16175186128) (lf 16175186128))) (node (node (lf 7822230220957885309060) (lf 1008923973335646294) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 139650191573046) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 6125039685380314759180) (lf 46734814781461) (lf 46734814781461)) (lf 3260685)) (node (node (lf 8043618172539944263818) (lf 7822338305145354944536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 450613) (lf 9372026955618059157562) (lf 450613) (lf 450613)) (node (lf 53332690001951) (lf 8191102048734865047574) (lf 53332690001951) (lf 53332690001951)) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528894341157) (lf 8633913988392851816488) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 8855491114249139077204) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076604459) (lf 7231979454286396899370) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14026940557) (lf 954862086377865268) (lf 14026940557) (lf 14026940557)) (node (lf 58827831877675) (lf 102266661453876) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 7231844327605877866504) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 6715326495144419672198) (lf 1080990363466727526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849705) (lf 8412724203990356328502) (lf 132503030849705) (lf 132503030849705)) (node (lf 47834326425623) (lf 104463000387596) (lf 47834326425623) (lf 47834326425623)) (lf 3277083)) (node (node (lf 10537361557) (lf 8855401009271242670104) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276699) (lf 131955623329876) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612367) (lf 7010483408616565243930) (lf 140202699612367) (lf 140202699612367)) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 14966579355) (lf 8412535038512355262492) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866527) (lf 126459138850916) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709957996704) (lf 130852219371546) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 112709673787525) (lf 954846692946640920) (lf 112709673787525) (lf 112709673787525)) (node (lf 8412490009117514285188) (lf 8855419032465845207080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1477229061658411016) (lf 9371981937213971415130) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 132507192090855) (lf 107764890763326) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161240211) (lf 14362001415) (lf 14161240211) (lf 14161240211)) (node (lf 26941055131661) (lf 8043735278220454035508) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 107761266884616) (lf 132505178595533) (lf 132505178595533)) (lf 3113082)) (node (node (lf 88520954929301) (lf 8264916047727113371672) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 8412634134196832010298) (lf 12282388627) (lf 12282388627)) (node (lf 729175) (lf 7231844334202947633172) (lf 729175) (lf 729175)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3457387) (lf 2483134469) (lf 2483134469)) (node (lf 88521223381137) (lf 8412670146501176623132) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624729795) (lf 8412724216084984234060) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 10738139168) (lf 1876069) (lf 1876069))) (node (node (lf 1187975) (lf 10470088732) (lf 1187975) (lf 1187975)) (node (lf 127005875298467) (lf 8043618180232095678508) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634004080183119200394) (lf 87969185333280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372026984762366017742) (lf 130855037943876) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525703317) (lf 17046757502) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 81373255860236) (lf 14430150867) (lf 14430150867)) (lf 3293443)) (node (node (lf 85231410240267290920763402) (lf 8043618169236979400728) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691307031) (lf 9371909862027747311674) (lf 3691307031) (lf 3691307031)) (node (lf 122610245066955) (lf 999880487445659668) (lf 122610245066955) (lf 122610245066955)) (lf 3522869))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 11476967587) (lf 7822194198753371848744) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 8412697198885266473044) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012120989734) (lf 122056797306916) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 2214731789) (lf 963862688562855976) (lf 2214731789) (lf 2214731789)) (node (lf 2751766537) (lf 8855392013067104190508) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260804) (lf 5682263782215928414216) (lf 114362968260804) (lf 114362968260804)) (node (lf 16174940336) (lf 1071978764487606360) (lf 16174940336) (lf 16174940336))) (node (node (lf 84023517438318590189256710) (lf 1144031962157006934) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 7896161326730020814902) (lf 16040452267) (lf 16040452267)) (node (lf 12544182333624451366932) (lf 7305631306099873546252) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211535)) (node (node (lf 18143888236565) (lf 8043735262827291246616) (lf 18143888236565) (lf 18143888236565)) (node (lf 434201) (lf 123158993305676) (lf 434201) (lf 434201)) (node (lf 123710025195735) (lf 855766398478565398) (lf 123710025195735) (lf 123710025195735)) (lf 3490121))) (node (node (node (lf 756688309476966532) (lf 3441023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 88255274414891845003001860) (lf 117659019165736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 9371927891819419615318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 108863060230186) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879587985) (lf 12214951990) (lf 11879587985) (lf 11879587985)) (node (lf 90068884532267570048622602) (lf 116560312827956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 8191075019440519381000) (lf 16040730831) (lf 16040730831)) (lf 1040503)) (node (node (lf 7896026205551422750854) (lf 1144046256076603504) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030800529) (lf 9371981917422762115126) (lf 132503030800529) (lf 132503030800529)) (node (lf 103367511432038939215052822) (lf 999876089399148556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3440925)) (node (node (lf 720662262378037388) (lf 9371927857734559154200) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1532077) (lf 125358687682646) (lf 1532077) (lf 1532077)) (node (lf 9371954918371161194702) (lf 738675007189975066) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104918) (lf 8633913981795782049820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019321196298414) (lf 128658296356966) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7181475939) (lf 792721501253402656) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552835717) (lf 981868290710913048) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368103) (lf 8634103139577201721384) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 8486529217773582450784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735783) (lf 909831584239665214) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004465171) (lf 14630838362) (lf 29139004465171) (lf 29139004465171)) (node (lf 1351104630041640972) (lf 8634031088580233429044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178579089) (lf 108860778528776) (lf 132505178579089) (lf 132505178579089)) (lf 14093884496544902529086)) (node (node (lf 720660063086346376) (lf 8043591147639215128600) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 7896161328929044070458) (lf 1482805) (lf 1482805)) (node (lf 729173) (lf 7305649324896429572116) (lf 729173) (lf 729173)) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 725166411895472272) (lf 8634040082585348653084) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235375299) (lf 8855473095452583051340) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 765702102512386084) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302667) (lf 963856091493089308) (lf 1302667) (lf 1302667)) (node (lf 8486322021408760414342) (lf 116559775957036) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 936856482887630916) (lf 1679437) (lf 1679437)) (node (lf 9372026984762097385646) (lf 999907975236354118) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525670533) (lf 963886877550231636) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (node (lf 14698602707) (lf 675616915825278988) (lf 14698602707) (lf 14698602707)) (lf 3383707)) (node (node (lf 120407194837147) (lf 117657945423896) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841239) (lf 9371927876426256826426) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489244826) (lf 693636811892932630) (lf 122060489244826) (lf 122060489244826)) (lf 3391803))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 12013854883) (lf 98967321215016) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 8634085149367948017748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127008828350631) (lf 7305766428382346068006) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 11543830572) (lf 3288473609) (lf 3288473609)) (node (lf 97318121824393) (lf 8634040091381441675308) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968211596) (lf 5903633718300100444168) (lf 114362968211596) (lf 114362968211596)) (lf 974899)) (node (node (lf 87421443301523) (lf 1080983766396960858) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 8634031089679745056822) (lf 1450033) (lf 1450033)) (node (lf 14295908548) (lf 747674509863337996) (lf 14295908548) (lf 14295908548)) (lf 3227925)) (node (node (lf 1279039888305635348) (lf 8634031073187070640152) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576050203) (lf 131955086458956) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 7674728322658879438870) (lf 123710025162959) (lf 123710025162959)) (lf 3440973))) (node (node (node (lf 221195) (lf 702645114081869848) (lf 221195) (lf 221195)) (node (lf 125905692565667) (lf 126455112319016) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436399685) (lf 9371954913417183887446) (lf 5436399685) (lf 5436399685)) (node (lf 130857656139946) (lf 1071950177185234986) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1204243) (lf 12483387450) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 91268592222216) (lf 14966972615) (lf 14966972615)) (lf 8523800679)) (node (node (lf 18143619768329) (lf 7895909108658213191704) (lf 18143619768329) (lf 18143619768329)) (node (lf 1080961229026295952) (lf 116560715481146) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122609976533143) (lf 675621313871790100) (lf 122609976533143) (lf 122609976533143)) (lf 3211553)) (node (node (lf 2080595991) (lf 8855446045267516456984) (lf 2080595991) (lf 2080595991)) (node (lf 1417373) (lf 139652339056726) (lf 1417373) (lf 1417373)) (node (lf 9371954918370892693662) (lf 96767358402586) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3440987)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 53328528777241) (lf 117658213859356) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371806279240076607646) (lf 139653681234026) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789635) (lf 104464342564896) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046280383705464964) (lf 1035911486507892760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88859811120685952419553286) (lf 8633886968994110799916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509478091) (lf 9371981942711529554020) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735727) (lf 12751405118) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004465157) (lf 15301927012) (lf 29139004465157) (lf 29139004465157)) (node (lf 11611234469) (lf 8412697181293080428596) (lf 11611234469) (lf 11611234469)) (node (lf 1080978823360118928) (lf 999873890375893000) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17114710206)) (node (node (lf 87971199107208) (lf 100065759117336) (lf 87971199107208) (lf 87971199107208)) (node (lf 12148170917) (lf 8486457139288823463994) (lf 12148170917) (lf 12148170917)) (node (lf 729113) (lf 792714904183635988) (lf 729113) (lf 729113)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837821472912) (lf 8855473069064303984668) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 6778626117) (lf 8043744303011894837332) (lf 6778626117) (lf 6778626117)) (node (lf 15369781412) (lf 7231979450987862016036) (lf 15369781412) (lf 15369781412))) (node (node (lf 1433735) (lf 1035913685531148316) (lf 1433735) (lf 1433735)) (node (lf 26940786663461) (lf 125355869110316) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 13288562758) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723713616) (lf 936859779073704010) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7822122132367603810436) (lf 1008922874092453972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 7231817308207136849932) (lf 14698569875) (lf 14698569875)) (lf 3293449)) (node (node (lf 120409073901723) (lf 126454038577176) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465887019158) (lf 8634112156672061128762) (lf 104465887019158) (lf 104465887019158)) (node (lf 1826911) (lf 8191075027137100775446) (lf 1826911) (lf 1826911)) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8338730055520019054755) (lf 8264961092519480180776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 9371972926716181774420) (lf 1630279) (lf 1630279)) (node (lf 127008761233574) (lf 999890383050309670) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 5436219409) (lf 819754097556504628) (lf 5436219409) (lf 5436219409)) (node (lf 92919873962120) (lf 8634103141776224976940) (lf 92919873962120) (lf 92919873962120)) (node (lf 5302214727) (lf 8191029983444245594120) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 118209782161559) (lf 1144037459715145824) (lf 118209782161559) (lf 118209782161559)) (node (lf 11215841098488869093392) (lf 8486466144289054965814) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295793812) (lf 792710506137124876) (lf 14295793812) (lf 14295793812)) (lf 3277079)) (node (node (lf 88521223397525) (lf 8265105198911463276568) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325099) (lf 123159530176596) (lf 12819325099) (lf 12819325099)) (node (lf 140202833862815) (lf 10067050518) (lf 140202833862815) (lf 140202833862815)) (lf 3375445))) (node (node (node (lf 1269899) (lf 810731505138958360) (lf 1269899) (lf 1269899)) (node (lf 125905692598437) (lf 7896161319033439420456) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436399625) (lf 8634112172065223917654) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 882802289893998640) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1053944576715079738) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (node (lf 7583965263) (lf 8781442887394336833544) (lf 7583965263) (lf 7583965263)) (lf 7986798647)) (node (node (lf 5972893719) (lf 9371648634557661675544) (lf 5972893719) (lf 5972893719)) (node (lf 3959857203) (lf 125356808634426) (lf 3959857203) (lf 3959857203)) (node (lf 122060220711062) (lf 7010456383720266088468) (lf 122060220711062) (lf 122060220711062)) (lf 3178789)) (node (node (lf 6375596055) (lf 92369446043676) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 128657491050586) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 882790195266093082) (lf 53332689952801) (lf 53332689952801)) (lf 3211615))))))
set_option maxRecDepth 524288 in
private def p37248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100a3b3c07903f20f5c3b381ae8f233efc3c84fcd9f9a088a23ac05b08e93e6e10485f88ecf1d9c17847c38bea17dc3cac5370b751e3e34887228ecf1e543b3478b81e2147a201c33d00a207e42018f9b0f1621243e1472f800e1cbc3c7501d8042116a80dc07f041e4042036c05500d9406608080249e2700ec7895017840a032280ac1590221404e126828e9deb020477a4f05807a3c123a9c0e900d502ae3a980aa9dfb14ac77e501181e613b40644fc99f920232807cfcd044d403619c8f9a8fa321643e8500b81020d0c06444b1810612c21b6c36d01913ee60558fb9029d107e1dd841e896b020c25a500980b20d14064500789da17e2802c02701193e867d080aaa00701340bb814e9fdf05dc7f7474d8e9a02aa420c85f10821b927e1c04d058600ac02f440387ae100a7d8c73b0f453eb60bb80d5058e0ccc0268fb1100a1e3c14c800500063eb27d8c04d0e7e1d847e1474f81563ec41134729800e02ac3a787288f2f20143cb500184220ef27ffc3490d711f263e287c89f933f240554ffd849e0a2a7fdc3490d8d3f5e7eb82229ff302c41b84ff78e761d12175c3d705d53fd629585c10b4d3fce1a3841a9fe301e417547b790be1eda7f7c04d01aa07cc111814d1f9b1d743bc479590621e523a4c797100a1d2258bc12117c90c9e03e80e5064e3f32504c97d133a2c5c08d8a0892fb25f408c811d146525f64eb812112f91cbe402872e9fdb0d141594feb8e1e213442f885c80d302c405e80688e6b1cd43f347f590be1fd2427c851109d1d563aa80aa9fd31fc440888728fc3217c3f04fe7854e0ef27f2c2ab07793f8e10883c08e331be42e287189fc30e041ff83da9f2b038c7ca486990d621a47ba4fdf89de03227eec03900dd3f1e0708fc69fb703a411b4fd990921e2a7ebc7790e77212439d4fd5809e02ac7dc81548f6b21ac3da474390b21d0a77bc6e50e1e3bdc41f4fd39f9e1c627e8cf751f9f1c3c77b88688e6f1cdc4348f249f4f1b947d388149f9b010404d429b80f20144123829b05da1e247e5c8590f21022e0f881d10156022c7e4c74d10ae1d027e3c07d006e026a3a8c75101553f162fa85788537091c14d4f2f80723cba3d3c0fd0f4d3c2601d8f089f87017c000814c9f8302241af87431f7f21643d04069807201a27dec08309d203227ddcfb901551e9e3d380aa8ebb21243ae4fb98eba21243a847a78ea63cb40a647318e621e9a7cac07d03d23e523acc8570eb13e5e02f80ab1f2e1ce27d4c8310ecd1e1e7d487869f6f07dc0a6406b80aa01aa7dac8570f0d3ece02a80688ecb21643b2474f90b21d3a7d0cfa10ea93ec67cb8774838f01fc0e34faf81fe059a3afc75f10621e327d6c14d00be3eae3ac8fa990ae1ce27d3c86b107d0a560408294914f07444534f1f81063c7a7d2c2451f470e6c019826a9f430a647cfc7310f1d3e761a883c0905721b442f882a852b0d34182428d851a003c14a4f9b848e0a627ccc35f01561e7c7cbc8570e993e5601f809a80df0154037483b80b20d4412682b48e671ccc41d4f938b7e18327c8c6ef0e2e3b9677287049f1f00447c6c02305153e2e01e8f089f1313f426741cb80fe072a7c3c4f70bf1106627b8608882f106406184169f0b1a5c38f4f438b36141c7a14f8384ae09643764f818a0e180239ac73510a93dfe10f86029efb057c1e04f7b8122135a7bcc6f10e093dde0d681d69eeb1bbc79247a990be1ea27b9c0f104793dc637e84630ad13dbe10a841b018e17da7b6cf2300493dae09c85589ed318043f0885f10153d9e2978f65825e1562792c7070e311eae3878f250f553d8e27e86c69087210c3724f618a2e1b327afc76f0fc721443f14f5d8fbe1fce43587f29eb71fcc435884a9eb303bc1b84f578b4e1b943fb885110853d562b487df0fd721ac3f54f539e9e1bb27a8c8510f553d3e00f80210c593d3612e834f06053d2e1a683009e930d2c1814f478896133a7a2c4a5099d3d0e38285238c02213c428880c8a37146c05a85229e83161479fc5270a953cf6006802108a93cee040824f069a0c0a79cc24f063e0c02787c42f1e1d3cde04184f1085e12d279ac18f1e6703fc09e47c190ae1f0211cc0b5018a08e2798c47d1a2d3cbe02a80e9032a01aa796c8310ebd3cae05d80c100493ca631c8f278e1e2064792c85110c13c8e12882530dd93c8602d84f108d93c7e27984b49e3b03a41028193046d3c6e36386cf06923c6627d80c89e2f04142a04da98dce15ea6bccdaf1af215946d44241831e03fc09f423b848202c411d4f15818608f2789c05501d60b640364f1181de0dd2787c08309e212b2786c2830c853c0e04184291e053c2e27585f380b6109c23745ef8be603142f74f0980aa03b40364f078412181c27685f49e0b0154076806a9e07131c27484ac9e0313ac2364eff851209e40124efd8e16124c77dc5a51df31c3c3f98ef790d6216a77ac34f06093bce12a83009de3213440bc85f102d3bbe38583151ddb1c3c3cd883d10c53bae3758ee985560f022d6c70b0b9616b427187149dcf1c2c24985aa9dcb212c63ac86b10d131667728c590b0e31d2772c58d0b2a3122771c5330a6a0092770c25506960aea76fc70b0b8214ac2d24edd8b16140476a4edb8b1e166c5f64ed79dae0f2476ccb390b1a2cf276bca6f0b1a29ca76ac4630915) (ReplayFast.packedGroup 6 0x439625285baa1c7112c32050e18a26184286fc15f077d43762a690db8fce218286cc61d0ce9435e25285b4a1ab1dc443050d38fc21714868c80b0c01433e21d8556a19b057c2bd50cb8c420092864c77303b5431e29490c58fee1f8c2a650c3869a106a860c43b0c6504de09b855ca17f188430f8024a17b14c42da436d86ca0db285dd0b50c1942e634f869d019242d428c860ca16f1a7c06450b5846608ac06450b386aa1aca17cc2f90ced42c630e863ea15f216c1bf87b507b942b67f587048ff31f643fc50ab86fe0f72854c84f1059429e27685190191429627a86b28b5714a42d5506980f6138c3a64dfd80fa038c0644dd1801a0a2a41fc827107d36e6021809c9b6b12c425a8cff8852135a0ffc1ff03ee33fa0ffcdb91b6a07fc6fe4db983fa07e41008db89a0f03c48344cff83f607e46e84cf99a0e33e41a08cfea147188c33a4d07866e0cd468350a1806e027284fc3490d8a427627786b28bc3178484dc5370b69426610581070385425e1d6814c8eef02243bb8224a12b04341c281c2a12714dc2e785b4a12306840b34fa18202080c0ef81c28063034c01884bf01190ce60e181c7021e16d2028c07700a20cf40fc8fa085e30ce412383d707660bc2811c62b2045194e32986eca11f18b4376508d868e0dd2845c5d90c1142260778236a10f10cc21886eca10b0ecc07c900d0ebe0532841cfd308a94206275846ea0ff14bc2ab48679e361822178c86705e141f634e871c9f87090c7e18787053141ee27c846ea0f313dc23a50778c0e08fa83ac5d90e4141ce1098166a0e31a9c38e506f8c3a18f2836c6910cf141ae1f8841aa02f015c80b50698c0e08f2833c2150829419616f8370a0c70f5c0fc81aea0c31dec111505f868e08548084f19842a3c6282ec6b70d6a416e311867a9fc303ac03547678d260322135c245067603ec01987671fc209aa82cc0ff02dd4096108805720491dde3a18776a0af00ec03650559fa61162829d04107b140e627d9038a08b13dc8225051876e1bb278cc3551e31412e27b904a8eaf187433d41238112048c3ab8744a09f0ebc7db904d8ebe0a7a825c57708e541162139044a09313dc236478d8f1a403281cc71b2071411e1bf83d8a08b15dc23650439e5a001a820c7b510b540fe2138454a07b008c22b503b9e460a3a81cc3550d6d40de791829290cf219c3c95035882e40ce20a83550e391ece07f81668f1b1e343d983d2a06307b404d502f8cf22f9220ec71b06aa1072816c3af205740343af8fb68dcb1fc4372502981c201b2810c42708ad401607384cd013d400e21384589fc30c2c0e68fc69fb3060c02f475380761d4a7e9c42d08561bb27e8c05f1f563eda176c5d90e3909ae122839b05da09ac3c187929f9321847e0c80f0c013eb6078851c9f2313043ed88609e6314a421e854a90d700ec03548679fb24032432c04103da4082431c0751f81217e03a8fc890bb1c1c7e9408b819e022a42cc03900d51d9e19d876685d701e417548578e0e3f42428c1f3200521260f98fac908701d4802429b86720a6a41ec70d1fc120ce3838f9090631224798405f809a017a336c7090cd919ae384866a8cd31c2433445a98e1616a22d2c70b0b4906be03b81ae8533014414c408d80ea0232176c07905d906c603b81b0836701dc0d9408980ea022224cc07b093111960298464853b014414e42a180a20a8214fc051053d05560278154829f013c0a74151809e05420a9c04f02a50536027814c892f01ec24b482f8a0a1302178c07905e11c56383871487b31c341ec45ab8e1616aa2d3c70b0b4d0f7638683dc87b71c341ed47178e0e1c5a177c07905dd209642888429033214441247ed90a21fb2408c85110311f5642f885c8f8f217c3ea476d90be1db2395c8490e551e0e42487828eaf21243ab474d90ae1d32393c8570e4d1efe3e387be8f5f1f1c3d7479d8f8e1e723b9c7c70ee5203e408880e8ff720443fd47f190221fc23f3c8110fcd1f6e40887da8f9f20443e7477190221dc2414c83d105d209e41e88268fb320f43ec47cd907a1f3240dc83d10351cb6435872c904321ac414480790d620823e2c7c5100d1f763e287dc900b20144194785900a1e12401c83110051ece41887b28ef720c43bd478190b21e02387c8670e1d2186432870e90bb2174387485b90b61c3a423c8630e1d2116430870e8dcb211c372483f908a1b92396c83f0dc9001e39680068e571cac00347278e4e001a7ebc0d5009a3f5a806c05120193ede07e804f1f6d3fb602c8fec9feb1c2c7fa47198e0e1c627a6c0811e993d260408f489e9702047a54f3981023ce2780c05b1e0112b604184ac814301f4050409f80fa027a159c059056512be04184ae8967020c25942bb80b20aea15bc059056d0ad602c82b48573016415c430981020c22180c08106010c0e0408302860b02041824ef381023bca183c081060d11be02d846e82cf015c0b3416d80ae05b20b7c05702dd01c602a8070813b01f404e409b80fa026a0b5c05702d505a602b8168838b01fc0e241c380fe070a0e4c07f039111c602d847088e7016c239446d80b611b2790c42f1e413b8602c8ee0a04f00dc070806aa04b0d547ef4fd79fae017a7d7c20500ae063c7d750238c5200923cdc83d0f354086071807d0656026a80fc3351f7f036c1af44038756)) (q (ReplayFast.packedGroup 6 0x24ce22880450c8122ce4998b8511661bd483a840b168924ce459907505da0d542ec86f11266250c4b4896719461a9c4ac8935147d256645990750de2250c8c98c8d07f61b5c3688958928722cc83a82ed1266464c1fd86d70da21a846488943148625660d6904107b5250e83a82ed06aa1aac350896b12da176449ad0b50c1524ce37a8b4511660bb42ec893309de1822499c8b3076e41d436b86d107f6414c332919305da0d5433f85d90daa1acc8e4893300fa23744ac8943238624d426a843b0b2e152c1fb87df11861ed48c44933916641d42ec82ed06aa464c20991cb0c1222cc83a82ed06aa19fc49980c90bb2255e078860a926724cc8e18956a397182428a892b0191472625a8f370c4a14e48288580a3270f5445982ed0bb245dc29b9119212613d48c951c789ea19bc21b84aea32741d417683550bb2459c2bd9133216a42621dbc5d905da41d48749167232618247d783b70a5e15e42ab91c58ca63c2a8e1c6d10da6124c472c847105219a23dec7bd0ff6169a459c6f317e9223e6da84d290fb144c22b487590ea223c090887c91532394454811d1165239608d811911c9470602c82b5003603228dfc84d102e18ca7abc70b070206b47ab51bd8d2e1c728ddc52f0dd946e622091b78c2e18ca8dac15f236714dc2da910d0b0146c621f8632a253081c89451af8dde1c128d6c5932357110487d45478dbe151c31b510f8c3a1d5c8878674a353129426a51a78c2a18cc26087db1039440e31f863d0092440a8d2c61d05e619da885c6830c2e442c33451a3804a3b8c2ac812b025208da8d0c5c30b49467e40a88210cd1467634086190cd14076006901ca0b7010c0504dd78106020482d4d35819a009c42f4d318e0e1c244818d8d11fd25863f5856a92bb140c35f44bd810601fc2dc44b9897a34d425c8d30897b12ec25e8dd692a725844a985c512b925862e085c912c1466e2128728a33314147e451978b7e16e28cad12b0c05464e29785d90af5464663a8716a30f020c040875700fa00740059186a31f1f9c2a5518d8b7e215a8c5cda90cf523ae34786c891a7020c040867b12c6234c47582830c7d46260d683daa30f116426a50c9a1921c3a6c5c08300fa144c2694d7d8c2e18d26a4c08300fe174c2dc4d27810235f469381d103a6362a693cd7d00fa020469381cf1a91461624985a4915714a42a64891810601fc8c0487f9156461443f81211121461608d811911cd22ae43b88ab023a22d28c1c7af0fd1460629885baa2ff009c02f517589fa45c642387330d7d1eee41487ba9bcb211c40d86329afb01f4040807f1a7637940ea8d7ca0d323bc1ff89309f9f186c3764de79f9e1c5a2dec08300fe14dc2f185bc9b1b020c040906c9a971c348294d3d80fa01fc1fec3fd1a7901ce05b801902de45dc03989189a5336840e98d6487fb34a46c681d31a9501ce05b801902de45c4874917511ee02e420a88ef00e6165c48640739162006405b816702e2020403f81ad22fe37cc6fd8f1d06760ff40394d3d9a7a379a039c0b9010601f4039801b00fe36147028d4519c60f241d5802d009a033402f8df10e720aec834874d1c1a137c32c8e02a2ff01f403f8d851bda07546a25171816e02e420a80b7003245c40b3517d8a42134a8b8d171026a45ca8b8c0b7003205bc8bb89191f5e044c47b88ef0e1a2434294917d22e243728bed0750c1624c42df83ff10ad45ee2e185a6a2f337ec70e81d11ac945de041807f0f2945d61fa917391de0f1c4715171923a1654486516f8e6a15328b6c08300fa134a8b5c0bb015a14828b4d0db0a95459e2ec860aa2cb1a4436651638e0a21346bfc8170faa1b6431a4d3d9afe075469e4d29839e0744694516183a635428afc5c311f145761a582550569456e0af852f0aae15ec2be85f389ee17ca829c2e720a5456612d825d0dd9455e76f858d0b8245563fa880b0c051d5603c83310ea9454e88383f70139454607e8fb8a29f386c0e88df8a29b1bdc38b514b840e03228a4c0ef228f0824064514589f211ca18dc3430636450e1278300a28300848918ee3027d44fe89f8cfd0592394a89fc2c505a233da434c869109544f67688e610c8e3ae289dc53908661bb2899c05722653dae2978f6aa273185c31b51378e66214a89ac7e3105944ce02d857ea26313e438e4749861e02243a48ff0a25f196415d512d9fee0222895c80f10c1036606c84d91f7144a6040834d01913ee60278fb8a24f012401251258bb2105a891c6250dd91e46198835f0f223fc2890c20b020e05ba88fc4f708e54436278910c9f7707cc7dd815286f308341f4834d08290dce1bc80b306e537161d68dc4a23b185431a511b8a4e160c2a6486f8a4e160c38c854d0fc621ba88cc5370b6d051e08081c28283051c0068140a22f1a0c38b51158eda202a889c6e70c7944462988556a21f0d3c79c510d885e11ba885c63308bb2044416445388a6004422e5109908e1ccc361510781ce027a882c0430996440e2148454a203170c30150ff8a62156287ec4a5212543ee3f088170c661b7c2a550f98a621572878c6ef0c3a12942da90f10ce943de298844b0ab943d60af8580a1e70e0c86f50f18cfe16fc38a43179dda0c5a877c847105219b2876c6e70c7e18f4024842b08a943ae13a8024a1d314bc2ac50e787060e9a3ccc8210f31) (q (ReplayFast.packedGroup 6 0x1564214901898db171463652c7838a031425a4137889a04da7d0cfa10c154b162cd9232a5872384960c3c711d94afe25a80c502cd4af604984d6a577083420d50d18fea434295cc3cd14e14ade1e68a7ca56b0f3c4da52b3878e2cda958c3cf13714abe1e38b3aa55b0f3c4e052a3802e4a8a955c5390049151e2a9854b0736151a954c22901914a9e1558660a54b1b4c38252a3818212d2950c43709694a7e2058724a53b0db4366529b8aa24a663f3881ca52713d41a79292a52f10dc214863ca52b0974127863ea5270c2401184b4a5230f1c5f989c116864a3e0af857ea51b1b9c2bc528b8d0e20ca944c20b020e0712943c6e30a994a1621d8640a26b44d42a6528392b212d2940c6151bc9431e2c990c724d949fe13f8642a4fb141c7f8527b9df249b275dc5c91d7549e637b86870e2949ce9398c66a4ef03cc1bb527588120efa75dc4631d7549ce3438c60a4e31a0c3458c62a4df170c2e28c3ea4db14a48d0526b8a5246842ca8f5b9eb646ba934c54b0ad211dc30052679e2e1bb2932c0250726498e29d86ec88bb185c22e91b8a4c314a42d58f5d0a95497e22090fb10994976090811d12e5496e0248458a4b30f2453c52578a2636d292ac4f50d99494e2ca85528cdb41640cf445d88ba19b2928c68118c9493e18e86cca49b118c324524b88823d02924c7e710aa46ba923c46d0cc5491627e86cca48705242b55241878e2832438c82910e21c5a91fc44f247b0a1c320523b904a20b28a6c687229948e61018236a46f080c0645235889e135a7ddc04f1f7543be38490eea4671c1c918c7d5245f21348d7522d8da21f52915c3cd14e948a61e68a78a44f21343825225843e26f2911c507221148861e38b3ea43f0d3c364521d84aa0d2c184521b9b2636b42ff8daea4331c2430b90eea15f1c3485752178242432290ac3c71685484e3838709165902262718088800b0cd40024777819e1dda848c2132121218e0688862a3ab1bdc8ea51a7887e469a842c1fd2109476e07688588f0f1ba43c351d1805e476a8e7d1cf23a106ce0fd81b285d70cec175441f8422107a897c353225d107610a841ca2a7039c8a94d078412341a421c0cd1085126610784989a631c346985029806e40a27a6c6711e993bce1a58ef2a423012422b520f88ae155a906c1bb0b71482e27d9209869e0322903c5050c0148160dd91eca0630e2c1de4fd984c644723c3c3eb07de3d3239ec0e32061029e12682b681471ba432f4029875e05f416480f900521cf40a680a701460a7c3c3805e8e7b00a416487611e5a3e7c39e829f014a3f62901c6eb078141660b690590341480627a834f0ce61aca14cc24305820a628ffc5370bc615e28fec5e3223147ee0228144a3f3110c89c4d299a5237ea8eec59712e945868ee91611bd933f667e8cdd02ea334a8e6ccfd02fe33360c28ccc9dfb172477e48318c36196a125c24b1a3a20c4690424ba39a092a8fbc577078147d621f8c38a25b009c8964f878ae23e1a24cc10f093147ce3af81529f9b05e407e81d1019e3f32850c243067a0a62070c0e1214147c601c80ff032204fa8f7c24f051d47b629885b6a3d7083c0a344dd81a6137442f51e98dda3f4c8f3c62700493b963778ee50e29479611890b50bae05a27a4c2551e9144b6066912d00bd425e0c380d500bd3f360f98fcd212d478e38e841a9c4718a425186748d63093415d46af8d5e031c35849478086026a49eccd302fa35da49bc2cb1f46388c1af47838f0624f42c689368f0716542c3894684db1d143c1826ca3c314a42a5512b909a14a48f04ff1a25618123cbc1f301b63ee23aacff10f2e1d528f0c7e10a95477e2a086eca3bb07540e78d4499d718f4674c6e70ab9339e6738ceb08ee33a2424c3b31091476e189808ca3b3186c31e51d78b9a1f143b151d58d0e192239ac7350e09474e1f881c49f2f3e5c24551d19d4a121c75c51cf88f6120475651cd890211fc76451cb802600241f983f702793f0e1618fc29c471e043d04d179a2e11e46874e219c4211fc711424b9d6a122475c42498496092439651c98c3618fa045c4e5067e01dc017808aa3871b9c2be4ca3994633da8a8c48f1f2f1f3c42a4deb8c3619026a7c6150c6535060138f9699c333846f581d31a9d33860ea81cf1a8133462d984cb03dd333e37787149993129433a4cc783ee4542662ccc719a233140e88cce998f331c66481d319c1331e0ea81cf198d464e1338638a313044c10c8196a0a7149c7b84fc1857e0b0c67d4d75818202f402d80570bee35d42fa4fab80b6015c68ac52f0af9159602d805700aa347c66f85651a2935d629b857c99af05fc66b4cfd830e060c0be8d7490e73c947e0887299470afc67e48a980b6016434b866090eb22a443a4c8d80b2015c205838b07892e1602c805707060f02521c61b0cbd28fe14883f3051d1b9637e86e51ee128ee7d58152946b1b9c375825e92d70c241f7830292d328d42c68a3a92cf00f403748058022005c00e80230fa73b8c2ad47699e5611ba3a4c6230cf91d1e35186230cb5107e1a8841e8d1b10a425645b181f6074c0d844998b62072a044c4990d1a20143e9400587ae0c3c04481af000200143a440898ed23ea43cb874705d6000c04441b38b4606ca3a4c3310e9105560fb80fd02a9256629c8943886e1bb249ac04708ad) (ReplayFast.packedGroup 6 0x4c4c25a8b1f24ad2c8e9898b22992f143c3634825839a3fb41f7882503ba12443ce91350cfe13d425a8011086a4a5c60a8c970a26495c30680e30135325e09087092442211442d87e310423d8c33486df25d215342ca8c96a26b0774412879d105a44d23cec7090f3944d638484910d8e13a491084b5182a10d442d88211ec64ba46074fed83ba2a72594d26925c92c8e25a92570a26183458fc0110e792a7698984b0904b1c243ce870903ba1244412885b0fe620b458f8b2924da2c2c591482da52e4c4c25a48258e12124425983ef252e2a7240cc81122391c06909930e8dff4bf440e43e1801e3fb21bec5c50e2907760ee871d0cfe0df41f08be525da46f4248881917c62f6c30c86ff0e0120662488b55169e186437e870188c619a441688190c911946207872086fb07741be83b1a4762bea1bec3e10e3a19fc1f892ed237a124438483b10ca2287c5138a0d0a4e1c0430c837c8ca30f8438e867f25da46f409083c716822ce430c85270b0e44d21d8c3e10e3a19fc97691bd09221c2457c8ae315e2186437f852708c61614334882d0fda2064412856d0762194298bc853104e19221f0d1fd07c21c8291dd2ed24290df61be923b0cd144d689a8668a50f239491050eb86de1b3a865c70915ea2be4484c5950f331f544268f788dbb1864345924c83bb07743cc86dd01064bc42508aef12120f3453690eb0faf190c31f844f21951e6636e81dd07de4a1c5778ab717c2099c5f285130922185c3cc87d70d8d4a1e1f786dd17d24a1c55b923317ca2aa4981c59b18a54a1e57786dd83ba2c2c36e52699ff61b3a36ec1dd0dba0fc404192f1250e12842488a23145228ac45787090b26218442387f11052287c7b185372606289a7ffcfff0d9d1fc640787f10fce1be429385c524d14a1e0ee8b0b250d4c161c583c0a607186c8e4863d1e46113c01252878dba4c0c09092870b2e1c1c38788610f5e1f9c2a685530dc610ec982839ca50f307c606870910c20f1c3f38b4722360e2c9438bf6a1d70a14875530395fe2bd42ca9232a50f14dc2bc8fcf221944e606182368f2f03e43cb46dd8dba44e41f88a28a27344e436e83ef07e24a1c5548a00a50f0fc451251398dba4a1a3ccc617227210ec26b86c70d9e021433f83570cd21e6418c528787e22c4c505521781ca1b2a36ec6dd1626307a8fcd2870739467e29b90cc964f11042a94b0d8a26183236ec709161a1b743ce92208dbb1c243ce838b092207745868b0b0e12048460a8c05108a211c1e683cf0fc620a453a89bd22363d8c5f786dd181d2c365868b2d1627165c9194b0da4261e7457b4b0b8a261822583c6eb07d52c0628986c695bf0dbc1b380c895af4c0c57f479d908a20448dc46dd82be3ba20eec1dd263e1b743ce8aa3a5da4aca3ced31f15de1b761f886dd0f3a28a23ebc67f233d1e7624883f1144a2c1c50d46dd83ba0fbc3ce87d7024212445ea8ac31822021c36e47d787de07743ce92ed09221f5a54fc67f0d8d1f5e1e38aa3155248823ced1bd09221e745858a9f164e2cac22180870c2a131458687d68f3b2bb498d8af683bb0fc40ee8a1d03ba2f9498f81dd07de1e72563c04101411e762488ac7156e1c2443087db0e1e1e745e48087098613f45f0826711ca0c6433f83570d952b1e3848b011626185c3d6d317108907761f881dd14520fc40ee92e70f5a4a5c25784f510621c242488847105228ac7b18a268f5b0fbc0ee849107e22b1c3848a1b0f5a2892563c3f114011eb62218861108a48643ed8811098a0c448fc41dda63e0fbc0ee921725ce124456346dd84ce110c3d684c5073a1f6436e8846928710d44a14ac7958e2f540438c1f0e0e21843ed84c508863042563c121158e2b7c57084430e0e21843f385530aa2161c292857915ad485e248921316164c7454f41dda63e0772584c84710523d8a0eecb0907de124499081210e121c3c43087e715521f6c3b9849117a2021c90b84c303ba068c27e82190b6e446430685250a9a4c8e2c3859518e12aa613392e095472aa45838aa2a6432ad455f8b0788862c1a584cb09263f4a5c98984ae9ec718643458668960f1c2443088e50fb619fc7b184c0953b2c1c54e931d810e21843ed843d09892c2657b8b092637110c98cc6170e123792586c8110c652c2657b849125ce020c5868b0911ca19fc36386610d9213a407984af201210d40df85b6a62f20448d8531589ea0322989c4e9262313d4363530f953e2c9c5858443261b021c43087db09894c2e22a8640a6134acc5775301a6020e72920d24114054c1e1e68a72a60b098432153038d162be2980c6e30aa14bfe3198ef1235d4bf63f38552a5f71bcc5fb522fa1f648ba584cb0716121a2c47252f9886e18b297bc3c914ad4bd61e68a6aa5e713a492a52f18a7e07042db52ef84c23ca23d6c7ad0f5e1f9c38786db0aa14bb62058720a1b7436c2a952eb88863cfa974c38b22454b9e21784f1095d4b9627a86b8a5c71c645f552e18e12185c96fcf270c694b761aa86cc91cb1c2430b88e4a5b7131c27485570a6614c425a52d9909a1fd476f52d789d2182296ac3cf13754b4e0418ee30aae1564214812b00493aee3458ebaa15346748548f78a5a31c148d786f30dea2d8a967c6f3143d4b3625a84e909ad4b2e10f8ff0a59304a480a5225a44a289280cc0830aae)))) (q (q (ReplayFast.packedGroup 6 0x1f8c8f05351887a45a28cec49323394d3e27984aea69b1bcc39a8f40a69710f47a053498a6e2c929a3c7090fa94d1659691371ef14d0e27e85bf0c014d0633f871c8fb314a42498593087a14042a584c10fb21f927d4cfa9000d4cfe29485a6a67b057c1e24ee78a523b9a99dc00f00461152616c7e10faa1c2c36d8709185a152a99cc43d179930e621e8c38a66f1b548b44b1f8e122c7a8bdc52922f54bde1428642985b10f46165235a5ee2b8a5aac6f50de22d5204ac09524694cd6283835b22114cce2cd8c5aa6633ebc2bd532f8b362f7a588c59b0b2e2c425a8c59716a14cb61e683c714b547368e68cfca6570f344c1532995522652993c4ed093a133a992c3cd14d945f603e8083015a02ec8be53218b36165c2c78c4096df1bbc37a86f116dd4c7e30c86810cd52b9637a86f315c94c7637a90aca63744840cb53138b3e163c4ef5311816a17c2987c067032d17fe70e8e990bfe3a721c9c3910726009206cc07b01b14c06310825ea5fb1bd43798b389393279424989c897ff1c2c3848bfea59b4b3426a52e586860c0a971c6eb08160efa96dc429095d4a461c886210dd943462e090d11dbd1e9e02787a6a4770aac30d865ca40b17145f54a39892628e2650c6210c361da2649c4ef0a4130c62e48cce965b1a1c35f4b2b878e2cf2592c65f0cba13e42364b218b8a16347724b1f8e0e1c2c6494add8e163282261c505010e130a51ec025072247a2415c2671e51131630a911d102a206c63a880710a649e48ea85631ef112c637786f516e10ec601f809a83bb077458f81dd09620ec45908b250e161f54426859b1ef248cc59591bd16590ec6258923b0962307c9628c0883bb07741d885310b6e2c2c41543b189622bec258923b07de12440ee84b10a6248142db81a3076213149738a3d0b1a16749484a3d896248cc60f44c5993a30c451e8add0e0e131296bc4e921934a5c25743b189620ec425881dd240a249c25092f101063024864844d004a0e4496b92c516594b5e49385310106307c91990ff027a05c48f4910d0b1a4a42864c1dd0962481429885b725ae14c42ae84d7010a044c0d18c1f0e0e432451452d98d721b2a96bd2db03b94b1e1b382daa54f0ab420383c2a547188431e4c6d8b8631b2943ca2b043e271293dc06d033d3ffe7ff86c6992f0d143644a9d8dc20e72505c6270dd924d626386c6905b00fc072809a896324d42588a9c8e031b9c64b44b1896224d4248882d15ee239433f81dd25b61b1a258c935141612c483e870095530f1c1e7899e948b14043004a0b926a282c5228701941624d455483f10e01495e77887048e030fbc30b81dd163e1c242489219108a216c1728c750fe6288c5158a211402495c8d082670dc61c0290bc12f19d543be1c591ba992f0abc3314aa9926a2a7449a8b1f03ba282c49a8aa9148b1244472867f192e2912554c3ef0922239433f87090faa21b443087fb108a204430b90ef05ca073493d8aa925b6495c860921709ad495e24885250a5e495c8d083fb25c5485e2ae803f242e026a554caa9157949ee5548ac4a4af1bac2998535258e0faa505c93507de282a7b1c5c918e1282e50592ed105a4882505ca0b1e6e12444168c150e12211c4148f630faa21b492b8ccf180a170c5fd52578cfe303c1e69221254e29d2505c8250c1a4b5c50547019ea220441ce87010c6d432e31082750c7d24d649a81dd2196112c888521397b2021c562518f87de2ad261cc6ef0de230e2865d31f126940661e789bc926b077480c8934a18f0a94313825ea03340642988709108a20442ab843b236d406638490191616301280cc845109e166c7bc8c0f237a2a8e9198c14926b07743b8c5310aae43fc2148934898b218404387710fb6131254fc3cb15c520ae96b84af0046005c0089018898b13140ed87018876044c2ae46698a620124022855c83bb1c045f28701218e2a8c0ee882d0cd2077441290cb09222a7a334c701218e077424890cb0c2e2f745f48bdf0b8628e45f186690cfe463a291c523235d19a6334882b199d463e38081dd1e6e0f1c1e68b37254e29b289ac38b07d5432e3808be0a18f1c045774a399ec620ac37b47018e020ec40ee8b1f14713fb622091b91647463c40e4a3994720774416426584ce09945264a39947207743808fed16464bb42488a450cfe4a1a522c4b508524a8c0418723081a103c06485170d9a039426b4a398e0246f48654715a5b21c12380c1dd163e077438a8701092229141f88707147a49ec51c4a4587e229126cbc44322d136562c984410a952c8e2879310953f2a7c472471583ba1c5458fc82507de2c8a412c4e91049282e25a8b1f1b691c560ee882d14151bde34586f70e293286294916895c3110c87d4adb855640c2505c3ef0e0207742488a0b15b61e74384927b18092b6e3ce8bfa9417282c5628aa91829282e1f88a0a8e0307744168700904b144c2584701839a209424881dd07de1c040908ae1262612d42588023004200442148293028a32842898c1115b6099c2208d9499434c4c25a84290e0e048479b84911646304456d8267108a365c6ca8f510fc60e7437184790a992b6e0908adb218e2b72591d313226a12c2570cc9319422b843858267108a3d443f1844126011c062488b2124262cb4380885b0fe649b45918b2496cf16545b351358c1a) (ReplayFast.packedGroup 6 0x2012a44c68f0ced4a5e94b84b2a8b71b5c1ed493da8b60c6c49e54878b7601fc01254659de61972a2cc08328c938de71b9297269e4bce87685b525e6432292ace891ae20c4c1878e4d28b239d271bd297096612d428792549aa7354c7318d5f062238ea6a9cd53061a0c4c6ad4d539aa60c3c71b5485a82a51eaa41caef23c22bca276c7950b7213b42fb5481981a49bc5ec547f815a02e41b84935926a190aa3ec1b927b90d0e1a18304a8f714dc3765469818e51a2a3cc343069219daa3bc61d07e2519ea33863ea8eb0d0c180547385ce0f62a38d1d91f1a47229b1c0b126c551bea0b941b0d91082e10581689ffb187431f8ffd009218f27fcc0c31ff13e360248f8d08a951b6a13946b868e0dc2a34c0b506e151661278306927b510c49e9458a6cf1ba41289366927b1a4c97990d8830724f40c1817519b9519e30e91032885374600f8dd0a8cb10a4012546388524bcc25654618b36165c5cd530b801e008c985545f818e0c02a2ec0f9029d516e30e86770cf61a4ca2cd2970959515e21a84aca8ab0f041de821102d1514e2ae812f28952d462cd8b50a75751049afd26326bd4a8e05893aa9ff70fd47fd92a30c8551460af8f7d289f0efca26c3510569512e995899507a2295a951c3f71ff60104951828aa8930d5435c544789ee11baa22c57f2641510e30e90d90cf6093ca12544187061bb2a1fc4ab21b150f659d85c316794ff69fe8fc29f8b030c063846f1f8950e629f81b9287250ee9a785baa87316d42db84af03723caa56bd1af1dca212c56b8c7524520f3437b8a768f2f01ec27187969ed34adc4af93e1285a0f345388a6b28723da2a0bc6cf282e1b22a1cca730b8629c2a1bd4150dd950d62138768a867109ca115411a822296a848d091032d4c4e2cd9312a86346bc42687e1285a152c293942f95e20f34537542da64a2bbaa15c3c12853042c3765427816602c420d4b1d96323d0458e4ffb87ee4014a1380e51ff60dc2a13c3f7200a1b3aa12c67b0d2a0c027fec61d0cf63ff431f5423870e0e240125415871a5052a10c059017e4f7aa0fd41b0d9940160219004a83b084c0cf541b816602d435c54199da23a7c3898ecca82f13bc28e5415871e0092a09c4ed0a3950461ff8a62a81f0d4c15a540d9cea3a7c1eb8e0aa81713b4365540986a60aea983c3c1260e0ef2937c5010c09277e93789dea80f30345fb85c118054c1e1a6821108352b5e56b8afa92bf4c1c57a495b82b20f0a4a7c95f12b617044a752b7a56e2bfa114c1b5024a08a40f754058a760e3c3764f718a5617247b854039dc600940958558a667165c999540182be43342bf853908dd4ffe2e19374a7fb2f6421e8be8a7f7057c1e153f98af24fde37583bca7eb27141e78afea65f165c99753f38b2e2fa2895cb6f0e093f0e60d8be9180631368958f7893d701ac16d49df9882172462649dd93ba27ac2e489de93df27bc2e089e886670ccc7e153f1808e11540a183831fa54fbe5bb83ff166d4fb65d78f4117494aa608181050dd908fe05a80c5047d08be11792a8a7d7081c20d4fe3877a3f8c20d53e9839607ba9f3cb35166e3da459d53e5847e07ba995c3cf26554f8e1e68a7aa65b140499653e195ea2bcc5768aef0b863da29efc057017a106c1e153dd8a7e16da9edc1650b014f6657985c915e14f5e3788c82a7ab2b8c1ff8ae6a65b10f42c98ea6a46b4cb491a53cda79a161c9e68599136d4f4e29e84aea7a3163c5fb53cf8b2227629e6cbdb0b2226d224dc4d31b6a126c78f53cb8b2e167c4c549d78b2e167c4eb53c98b1e167c4c64ac99592161c2cc898c95932b242c8898aa78f165c2c78ac8a78b165c2c78c46a787163c5ed4c3f8b2e163c61f53c18b2e2f729dfc52926a54ef62be90730af14dc69b88556a653185c8d84c89a35e4bec3824b738dde1bcc6444aa98dde1bd45b94a9f95522a7c99453bb8a2217e29dcc42708e14ede170886b05b9485690a8afaa76b1bcc85653b38e0e1c2463453b18a52149c5f553af8bb246f29d6c23122cd1cb6295872ca49b1a049265353a6a6216a9d5c0b50bf14ea620693a78d3e1c7a85cd0b90e39143628a850d01914e964f8859118e14e8e2c6859d13c14e862c68c42a73f488457b539d8dce14cc592539b8dda479e31291e6a733282c0124b1b8b1e2c6a9cbc4450ab94e56297855d1fd3012422b8023051d15ae7f4856a8dc71b8c2d353938d0620829c8c14907854e3e2c68595159125864b0884aa71b16fc9a0538b84e60a04012538995fe0f1c5a353878a72448a9c2d2af15e54dfe34b91bd0d92417c36348218faa216c970883710421b04186937e8eab0cc43aa4ef18e0a3bc46be51918fd6212a3fcc45f0cb513063fc84c0906b464441a53838156200c2e6538189fa134a3e7c7cf10393fc62828ff093bb170c2e289dca40b170c902487190e24dfe30b866aa6fb110456e537b8bce12742dc537989ea250c25a5377804615029bac7f7267d4dce133911ca30306ec8c053719fa6115a9b7c5931fd94db68438474a6d715ec2be84f70be94da628184c0a6cf18f4024828aa6cb02d42fb5363818a14729b0c4631d714d7e29c8efea6bb0f24550535b87a226ca9acc3c9133d4d5e27d85f09f1312447c453558a721bb29a9c7f30b4d434e2c990d31e813da621e85010b263da48f047f78fee)) (q (ReplayFast.packedGroup 6 0x79c04f88912805027e51e809f2196005ca5d81cb07e2079c49e8a9f27ea107c0db8a398c3608fa0dbc3f1036e2c741e78af315da2bec57c93d914712c764db89b913663bf44e0493d9ba201f4a01441f87e228f486581b7060e005ca5d81cb03ce3d9ca0180b7017241ac20f859f1115107e03f940d11ed06de30e893d0c7d027e51e8017039652ec86581b707e2079c04f88912935027e51e8017036e0fc40f390cb2976072c04f91c90c36098420f8a9f047e46eca0a94bd06ae24a447b88d912320b9c777441f87e2079c0978f67047e500c03994bd05b2067211fc2ab1649079ea1092c2813f28f400b81b721960fc4183809f28de0dbc1b38fe3296a52a20e5c61f089218f204fc017147a2a7c7b3812f100a06dc96194bb2196072ca37836f06ce0b6404f94a9263602ec06291a28397005c54f812f0c7e1b9c2ac41b7947a005ca5d90cb0c3a18fc0db83f12886508496941b7802e28f40db88910c3a18f422494bb21964b0ca0141b78c3a18fc1f8893c802f28f486590ed036e47648e4903f050a115400e80171e7a0fc41ca91e8836f28f411f841f03ce06dc0e594912785072e1f8942128ce30b41f8836f06ce027c7f18f3d0396406a0dbca3d083e0fc40f3942128ce08fc58e9107036e1b24367941b0a2252c49db41b787e243b48658367036e3f8c0f18f3d224351642dd5107883e2c7451e83f103ce5084a33823f046206dc88386c925e619fc2df8ee524aa2b120dbc3f121960dbc1b3809f1fc606dc79e9459292d2c760f38a3d083e0fc4a33823f163a30b688386c90d9e506c28886b92892030c15383c305c24edc0ac819303224fa258ec23f147a107c1f881e706ce3f8c79e836f013e508480d8a3d083e0fc40f3823f06de0d9c7f1809f0395079e20f8a9f163a079c6168e378b2e4c220f3c3f128ce38dc11890ed212616ec89081e7033530b658e841f0d920fc4a33867f153e08c493593fd2612333c616886c963b28f420f8a9f25860fc411f90c906ce0b6411894b300e6067a20fd477083e51ba002c0d10009219e5958af4883f107c9f093f4883f28f4876947707e20dbc1b3841f1fc608fc22a842710ce4c8421d90c905b209849f08bc50faa1c3c422880b0f5e1f8c9f68b1d06fe0e7408981a1043252029f0ca3d083e0d9ca3b83f121da0dbc7f1823f08aa109c43390c905a60b641b393211fc610ec12584fd0d8a434e89e8be3180e434c5f84867a8a615e220fca3d047e51dc1f890ed21964b0c997841f27c218f430f88672872521a9f0cf3d08aa4a5e1ca8fd2a193190c31f861f08a9219e864929728723caa20fd3fd27c22cac1e3943d27cd08fe51e90cb00120a1497b8043007a011c16f82e3068a0aec11f83f110cd08fe51e90cb050a4bdc01e82e305be0d1415d836f0c7e187437480470086004400690ed07e208fca56819d2642107ca5f86c52826529ca0c93fca97f1b1c83d824aa97b02b4a0b54bb88a24bdaa5cc59b0b3e226a98dd31b03dd3f8e321863d05a63f8aa5ac451089228f405d80c1282a52d4060844908a202eca0154a98d7252a2a5bc6e9077d52d63108275283f0a8c12f53f980d60b7a883c09f220e507a8f2c2a7083542d61de815d0835406ea4e8866802f002400b845490cf072c1b3836f203608ac20d91e50c7e1ba4841800b10ce42d28f2c22b1e7a0a14169845507860074213816923ca4fe20e5c36706de3cf4a1081cb08aa007430f94b305b218fa0dbc1ef00fe06dc0f741cb8462002c01e8047032e07bc0ae81b70395219e2888866a0371844305901b03dd52ce1188611033e182c10990a6836f06dc06485110ba21832a58c2a70d71519e30e9466a07f472430d82ab0cbe0a1481f54af842a106aa56c15f077e52ae9f58196847f52ac35c91c728a616d411f54aba952529c11f54a98a3a1b1aa53d4530d8e16d4274851ca94b109ca0a54a380ce03d251ec3f7147952867719436a93f188413b863e9fc71ba47f1423f818a08fc9f4549d808e050aa4dd4390049514ea0986c709f61ae2985c62126154f5e29c8438a2270e2c7be4ffb824a405256bc6f327ad28f61fa8a3d15ae112ca29844b22252b5e95b8a3d1ff62b5aa38c5c51f912b5e56b895f07e2512c6e8c12f0462182c0f784990ab12b5ea258f670b363ff48d7850110aa203c30085c5285d28f656b83f523924764024861b246a51c46e8936705160abc223801500360f041de865f0cba2c940b285750d3628f420d4ad787ea2b5a9accf6925eb296c936c3cb13053da61e8935895af2b5c2cb942c95af4adc7fd8f6924da144c26984d7087650b4289944b235e08c4426860d0fc216fc8f08ad7094a3e32936cf6928ee512c11892b715ae49ae2df860a9f2713f47c94ffda5ea2bb23fbc7f724d93da64af9235256e3da47fe944b24d63e3456b85bf0b8a46d4a17526ba56e257c2e18ad69ffb50b44af92b71ffa1244252926b1f1950c614592b9849a3df27c6d2b915e53da64af92b71ed23e34a25949d285a2b5ca1885c52935527695b9235236a16fc56b4f8d8c3a42c47c6863ca93710f45e554998706448aa4bc04703ce115421585baa92b1a54a3c86cca9271a5433b431585ce0c52a48c5cf291e078c30553c38b2e4f0aa47c5cf2231523629791e8a91704bc87f4bc58e1a1c245e24bb78e161c345db48058892) (q (ReplayFast.packedGroup 6 0x35e43238028800324bc06080bd0bee246c0098009000205140a189110b8a15943c180571bba016472f817100aa067c16483af03be07a47048d6f000703340138fd0800324440f28945018202f42fb88e10aca1be448d80bd00b6016402b80130012163475b8e5f1bba191c2b3856b0002073409e81c502e238247db87611f3e0f34827829d014a000c7e840018df2246c2c680591cbe015c6ee805b1d6e159c2b588e1017e02f40098009000204f445681c502e238240fb80fd1f6e1d6c3b281af07aa4f7a000c6f91236163402c8e5f00ae377402d8eb70ace15ac2b2812f00a205dc0f983cd1fde00047eb40518df2246c2c680591cbe015c6ee805b1d6e159c2b585651c5a077c0f48e091ade033402883cf112d01462c686f90e0e455c30184df101231d41248f25079a01420f2c0c1017a17dc961891111c2079448d5115817a02bc02b8055047a067a0f2c5650df214c42db81a30226016c02c805700aa004c004858d1d6e397c6ee85670ad607940e6813d033e08640eb91150c05079602c85310b6e02f402b801303ca3d940e193051159079602b8ddd0026002409e81df03ca38b46b7817703e6009c1e68fd6a587246c2e28910a55f221c949c3cf11c14a3624886749caf06b47fa4dc786fe0f6a323c6471dc915ae6e38f75075e15aa4a7c3ad1cad251648d894f0b8a170c4a25255914617144494dc780b2015c1d683ab1b8d486e4298704a42f016402b86e9078145be8b78704a3a31f8479f514199d219023c1c5610f0520964128db4a1431964a07472f84861cbc850409981321352883c6732525434e06891d0976f1c1c5db4bc58e0e2f1285bc023228141961a49064998f01dc663505980763db281fc5d90c19406e048849a9fc7011c79e813e9f8b1bcc2c887049f871ab438f4f6fa6fe3e127afc04708a93bf60788fde8d3b1a7485b4c57893a16d251ec529023615347af8f76926b0d248a448698ba61832135c5970b36315a0f3c869235d06de05980b50d69027e33b8ef30cc5005e1fa83f707e2079c51e8017013e144c6c586cf06de1824308822b1e35027e51e8017083e432c1f8809f0896072c31e86e70aba04ac0b081e70049058603e808309a9027e1f881e7013e28f400b83f1083e432c0db91d90c7a1b9c374861f04d6058449a8eef004a51f499385f704262a7c7b783be9ddf01fc04185ba926b45dc8e1802502c62a7a0b0c017036e476451e863d0c3e09ac30e809f083e4b34048902702c24c84276d1cf1a410586865863d0c3e1874966807d004a09ac37386431f8a4a3461691c31e3e1ac49db81612022133a135d10d2102133a0dbc09f147a005c20f90cb088e06dc27686e70c3a186c31d87f704d651f40dc94470b76127461685f701861ae449a4c2d82c6470a135c6e7036e30b499085ef04d64fd23fbc7f701660d9c650c06b05c530b67e287f712a7058c2be94470af51fde15d93f906de0b72276ca3d2196005c20f809f088e06dc00c863f09da14fca3e81b90b76131c24e8a9f282a52143fb85f708e202c4435824a89db28f48658017083e027c22381b700322a7ca0a9263264213b23fbc23f0bff0aac0b183c089db28f48658017013e107c22381b700322a7ca0a93f524c617bc135cecd13ba0f3c9ec41e3879e2be20f0d41524c506de012949d00fe01f405680b727c9027e00b809f0896485a04fc3f103ce28f400b841f219606dc31e86e70dd2187c04f826b004a3cac0dac07f010602dc3e184bc813f28f40db863d0c3e1ba437390cb013e005c20f92cd00fa009409281b503c204440ac815b271217bc43392051d990786092863d0c3e4b3408381e1033506de51e8017083e432c22381b70dce1ba40f1826b28b2521a135c12528fa06e408885bb02b6055c24e85f683c706dc30d8017088e0fc451e809f083e078c00c80b7017202ec650841b0d7217d49469321126202dc05d85f52831078e0db863b0c361ba43738017088e10ec1f88a3d2196027c18382bd0fae04940da81e3022205640ad8157082e3f0c2f78eef043241640f7930910ce4e1427684cd240a17fc90d87f712a6392c739866704d5254e43392051dc9078e374810703c6068c30d8fc309db4c2443393ff270906d609286e90dce4c840ad936b036a0442114c1590781078e1e083bf054e4aea0dbc017088e10ec1f88a3d013e18fc0db807f00fa020c05b80b9017634c4269841b09fa13b42fa932f03c6044c1148953163b0f1c47741e380fe01f40f78219017602dc2fa84fd0172106c21d81e312a7239c236823f0d721b241698ecd12a630b44a848e782be4334432c6eb077d08a686d88e683c72c7449841b7947a18fc00b84472196027c20f8025036e049421d81e30452219499082191df921960f781a1099a0b643674229824a056c11484cd10ca1b3c16c81969dfb3bbca0a8159033a0b541e04eef963a2c7c433940723292c769848867163a180c40587e1290647849574c2da642434a58ec5c3287a0f1c57941b78a7e06e42dd9105098e127493481b683c7049408381e3033508a60ad853b04524daa49ec3530d91027e00b861d013e112c31e441f889e4bda04fca3d002e0fc4865861d0c7a18fc2279443220a131c24f809f03ce06de041945904520324117836f2945027e1b386950d95005e1fb8a3d2196005ca5d81cb07e2) (ReplayFast.packedGroup 6 0x25ee4bd8a31023a281aa8dd51b1305431629490c50b49546e539821f13fd546608681c2aa2f099c562551594ae099453a5513a8f21a54364551188a6543e22c842909a55436881845283d7351c0f5550b8926021c6b54d478c361a5c6a3865a83d7186c34b91bd03d6196aa84c41b27f535666ac88d8aa0f02dc056823c91ff1c3438488fe927f24fc2c38595129124fe49c858d127d411e3739046a2c325b43738eee9a4f149c2c3854c91bb14a408d854c918701f403f81ef118623746934d59916224a448c890511ee34ee173808300fa020403f80871ab234ec24981ad11fd34b68b08d2caa0b112c0b048f98e161c3447c504591160f3c47141eb816e02b48ec91c90d924114789819f033a07ac11e519b8dce19ea0dac0bb0369351e05d801d0d2e0bb42364749810602043a4472985560b820d4c4df233506960d281a90e5134ae0e98d4699c333846955503817202dc20a5501810201fc205913492db020c040867a844b0744112490186ea0b8246ec8dd12da0b9c48054bf8c4652fa927c691249e0292a7fd10d2102134a674c44b19d2438aa7ec6f329f153ee010853d264f16ec99385b4a9f3495c8db510b89ae134c21d8491221553de22284a109a9174624e85d10b6953d604080830ead48f6228923ca9e7188413b90e2a9e3178c38e54ef8cc63c8433a54ed888646da7fbcff7108553ae10383be82a303e40a854e98736206640c88449f4f3e9c3194db9899a36e2a73c22d0bb6182aa72c5eb20f927be28c89eea607165c9814c5598aa16744ea49f38b2a16644f9469f8d3e1b22a71c367054e0b8249ac9350d8d538634d86c893df08d430849dd93ba27bc4fc54df8c4619daa6ec62329b71a8433b54d9842a17c2a6bc2631af953562098168a9a710d42d784b4a9a34aa401254cf877a0f04108942b237605a2a66c40b15b5532e2988559299316eca63d1eb0b69531687d9226a9871bcc92b54c18cfe45c2a5fc6a10cb540f6007903ca97b00fc05054b584fe18faa59c44b0aad07860f08024926b13ec49a54b1894a4832a56c5ed0e4148be21e922e9f631a8432e4f818a6e515a729c7210b7e3e02651cac1182e0b9c5c042c38586328c67942c39ca60b1c1618e3c9ca738d41668e5299b70134027805319b502ae02680d7066202aa66accd5059a3ec2964c5310716070496454a98a5e529e0af857ca947170c667549d87ae199c5c1549b8a5e4332a4bd1b90b2e495aa48d0e92913011c2ab4f559e7e149c7aa548787fe0e041ec51858a564612a41c15f033950f627d943ca903188ca445477820204142db546f8a26133aa33c68f2145514e1d5829ea1a702041a78efc9a7307540e78d38867b38bc0c08db0853f0cf414f4de998362e041ff8b409b131abc35984fb0e41360e1a783089af713ac2394d4d9a9a0b041658e529a9b38f41628e3492af255c3044d3f9a7e074c0e78d4c9a7f34fc0ea8de89a57360c6954d259af63492696cd2d1b0a07446c94d839b2207446c14d7b9af607446c4426d805e0c4c13690d299ab00ac66a543d86aa1ad23bdc77b0f4950e60bc818703163372a03c01d08ad053e07e814ea7ff1a9417d8676a7fb456418053f9841a0fa419c53ed89e61a329f4c30f06620d7a9f3c42d08ad4f968ac8f4a9f633ec41af41898312338c0bb8db699ab0b3402f4189831205ec66a53e18162031428f53df821605ba96dc4e925b54f6624885b4a5ef003497b536b87020f6a993c20f038505b6109816ca63718ec7eb4791848a0c343c852f78042115a94bc02300424a5a0a6c1f302f2403c0a64f9980f20cc41868f98929f0ebc4a7407181da01c2979c03b0c7a0a42969c0ed0a4240a428d84e909a90d2e12a834b0565082e075834506ed041e083820a9e6700e479952cb89e210bc23a52c3936e087c50f5287a50e303295cc5d30b6d495607f816aa2af0d4c15c50a9966a0f1c576509b82be067a823c6970cb53fbe7cb94151ef93f5e02482929fa30abc1454fb7850647227cbc62508d2197a7c4c5270b0e49242a64f2587064ae4a284eb7a2c61b4c36892de9cbf0a0c8658f0d0c7e0e9c2168047024e009221bc6e70b6e16ec21b934e9c5b13cc2564d798dd615ea4a2c4410b2e22b692b8638907f20fc32448a38c46197244bc4d70a42127c26a48938cfe20ca3c1cf892151180e2818b2c8ad73e5c3824567895616d22b2c35305b9132632587d510450f56024945885f3178c84d425d8e1a4b2a124c2030385001e2118035000d07a67c182b683cb020403e832d118906be14583ed1e95050e040834b01910306182830104ba19d204ec0e709d2132404e80110959014630e867680531a44364400180022384488891b00b2015c2c686f3078e23b464683c3242e0f0447a83fb0dd600a449587050a0e213442987b70fea1ccc6e3904703460b940608051124d030602d80590d7e19fc34086631245014633b867b0e36124476f80508053000447083c700b2015c47683c1191a23d41bd83c307f6485c05f801500520fdc46b8301014a352c49340a58d2219da014c00111c20f1c1e688ed191a00a446440518b6e245a014c05900aa0b841b583f880271f843e540098c460be2000c0c1017a17dc48d800100ae01540ce8009112616740c1400980ae01540ce805b00b216340c188a324aa159475b8e5f1bba))))) (q (q (q (ReplayFast.packedGroup 6 0x662523cc95035a291a914d22915f5350657e83c7168901d603a804d019a3502af4cbe9024228aa776c5e90b72083439243798192179c35385b90b6a0ce4373929f0e4a0de433e4319810e3bb418c55e78d42428aa6ac3bd29aa0f02af2c6230c4e0c22084c1090729554eaa9832cabc71294a64853f027e011c01f91a8abc319ec33a834f0d6d20d641a86be926b24d436755df816a02ccaad86b6abbb14c444890e90b9e523c8499491020244cc96d857b0c1e3ebc84c8579071647a48865331a662182aaedc57d01fe4ef2aecc2ff04bd575e1bf839cabab0efc1e083512ad550c61a882baa7570e0c9d5519f8bc6467a7c7c15f1f1e5634a0a943098ab0fec62a55d38bc646d22c9c5e30a6e435a2a3c5930882151a975d57b0dce43922c1c58325d55746811867a984f110421f8c2682f705dc0bd8ccaab9f046408e8a1cab9b28b43168f4f001e04f2ae5c58b0b823f22abcc531094a53242ae52238e12488a190c61d2af655a48d4824f00820c84abc55c98bba3dd6355871c8dc73dd443687b70fea1b8c1ed4dbf89e636faa19c05b286521266d08d9f1aee334c6c988491b35375625c8dd4a273421c2365067801e007c09f4b1586a2419a4eac0b32271266e023905492f725ec4ea811b0242266a4eac9d502322c52ae3c04320a9571638687d4a06740cc39055c384220d4420a506381b61e461eb87909f5301dc1228fa920c5570627484acaac313c488685750aee1bb43119560835301ec0d455bf9d0215dc743531f85ce4c7aadec8450db218ca955c105255556ee2eb860f09d615fa98bc58f08c64c5c7bc55b9826a156437585330a6a4e2c1d3466b8cd61eec1ec5399870652649cc55b7a82a52a4297955f1ef9531ea638794a1ab43547bb41c582020712adac10104060712ad9d08708e1455629f853d1dfd33ce1558f7d27f6057c88986eb0dd215ec2be942709ee085423480c9286e0d1c032958d05b528c62e191550b4d0b0651882c9058233caad8c02306020c1c1a78e22ab5f129483655ad8b2a42b2ad5c62b2af556a600f800d051d569e01d806eab4b141435f55a3a162012483755a18d221c7aacfc52f0a6608fa34fc3670d3d49d60ae838b24e91d9e34a8766ab3b110c319559b8dce0a242288640ab3311342ae5597870604c41d355958a5e43a4a548557026604a4234941523d1564e3568bf898ab0b941ec46ad98aa1ab437982ed17d5564636a86d121b9563e1c190df07da539c20d558d808a00ec0ce558b87da106aab7c3831ef91ab63568c54a62b0e0c30d93ab2391451e1f6942698ab1bbc60146ad98aa1ab45fc4e39865a0fbc88384d29b7f10a425a4d5d89fa183a356c6ab0d5a1bd46ae8b3b20ea17642098919122e255c0644d5d8de62faa62ac6f117f92c3e08d90dc945b0084008813c940b28145168119161d281608d811d140927ce041805906a64c524cec9f318a925f64be899c9aab020c279914699df38e46b08d55061a357266fccdf1b7e05f46774cdf830e05e466f4239847217daa1cc4630c9d344e68684851a25130624984c123094f9e86c93e70ce927bea9389ef01911e7e02c956e86c31d043cf88430a060d8266bd43919ad562621d94f8ab0f14bca594317810e0c5aac2c6810d7d521e1739486ab07161c9755581842a17daabfd1a9088a55f6012862b05fe55ee252867aaaf3026c05980e71e8a0c0aabbc0251dc64e5aabac4cf277f13548a5c0e70135333638593be831b1ba41de418384fe47220bfc18302fe06346664e6586aa452a71ec99f138a0ffc4d44e399c7239941888e3c9c730c4c1878e38aae70d243628374aae31abc35b84f50cf555be12691268f0b131c28f473f8f0a1cfaab6c05b01920074237556b9f060ad2ab4c61d0c813f7e0798fdeaacf19cc6c155658e364a8aab1c3530cb20aec23a83a90ac20552ab0c5b70969557e32b86ecaabb1964237555b8caa1bb28f9c3ef1e920faa380c38d0e02282a7efc3491fbd0a7e1d991f3053d55668ac8308a09b03140588520a02f13e423a47c181de405a3afc05907721bb47e9810b1dc61502202c7c10809054e82681528543421c2374247848e0ecc150875f02a9555e0849428aaab015407580c8aaa70fbc6c1475180f20cec3a851279fa6449aaa8c21302d1553e12682d5056955361268a3e87c30b5c1f0806ca9a713cca69554b82ba0efa96dc4c725b555261fb93fca817032434e940b20f9551e1b786cf1d4f03b41714d0daa8e343423f8ea6aa8f11dc23d8d1a976b1c245da49d18b2e167c2cd89d0aa5754ac32c835309f24434237802308660aec33d84130d7155164d983cf15d9550e5f48b87180628f451555418b321674629553f8702352aa95c659221a54aaa9ec2cd1c9954ee59f83ff16fd54d65508aad07fe2b122b8c5711f050ae6a9a82b899af335c676817d1b79335e0c68cd6aa734fbc2ca8b3d07fe2df2a9bc6150c9954d635882e2aa67165457a85950242288aa98cab70b2a2af2a97d415077d54b60b2857aaa5754ac32c9144976b1c2c3868bb4aa5719641a984f9295a1ae433d86e904b20aec0b283beaa533cb400350a189f2428432c802308e9549e2ee907caa4b1d6c7e582eaaa47012422d5521807e0512a8fc0470289547601e806c9c6b10a422c4cf78d1e228a518ce35059e33da503c22d0c15) (ReplayFast.packedGroup 6 0xcac1948db901ce03e4064832f02a20d4c33c81751b0a36846d98dab293a36720bac173039e38747158e151c620f5c3338ae9136105ce6f68db71c0a37d470681730f2d05460a881751bda36dc6fd8df31bde37d46f88173057e42120bac077039e03ec6de8e1d1c56384470b8e251c26013c211803307660afc39741519b2636146d08d991b3a367c6cd82bf20c503e60a0805500b221d4424400787e60fdc0a081892c9a34342b083ef24721824305964b018a08141038175048e01dc07c8dcf1a52013c07e814f013a0c8c1958db91e5a3a5c7348e411d1a091400340f987de062491c860907ee182cb2580c5040a081c1f98d0d2c9a05d41238da91af215fc0a087111c7a0ea41e293552aba03e47678daf03a635bc04e83231d8219d4739866712f903e6686856107ee1c4c6d98de103a603e40a88d730eb6027419187651d8a39dc1eb81b2848f36a46bc857f0e2238246fd87131c7a38341e293552ab905d6305964b040a05041238db702ea3612123c60b2c9608142bf82070c1205042b08247035a5914579424795d236841238b7a95d3046408d8ae8848f36bc6bb87130b4636cc6d591071e1e3cdc251809d1b3a53fc19d86450cb2091c6cd41899a1a0fdc1f781890c16592c10c8205040e52b44e296492a850626b27964d1a1a0fdc1f983ef0bb617640e396510c222e1cb2989c50232300c0d68d85028214bc2ab93931e0a04f407f8188aca72e1cb2883ef1a1a0fdc2ed81c70bb259346f681ad18052e1e1f785d9170d471626f84e31c52471471856519a1a0fbc2ec83f70bb6593cb2683f3046e03a4b288b8689b3136442f56518bb6176410c81c7180627140d681192a86338c6c293931e6a05f46db564f87e6593c2ec8afeac9f0fdc1f9860b2c96081ca568afeac9b0fdc1f9963aac97255c11b860aac9314bc2bd56478fc222aab22d63b0e0e0f3c4dc89b50a52589609090dca4730fdc4ab92390c1534361f78d0d07ee589aa63c5cf0a6e15ea8f2d5b521d134361f783f707e6531c686962d15fe2e1c3868be9266657a46bad59121593436a6383ef07ee58b41f993f507de0fcc1fb96250f2a14dc2db94c72c5a35d49c48d0d0aee43fc29b8557008e10a47779415290a1794b16812923ce4792a63d2c524660fcc1f783f72c4a4cbc29b87950aae10a443394c72c83167c4dd562587de0fdcb1291eb2c8243fcb21d32f246559061fb83ef2c5a2e1c1f783f72c4a1794a8c9099034658b41f9870d10b61ed457f8dc707f60f1c1df8b46ac7f430c196408d819e0232b12c53707ee0fbcb12563d9cb60a6c735483da08220f214fc1fd053d3d4ea8c8f5303852e365c48595171958ee50183cf12e558e65f1868b17c948ae9158af6ac6f144c3675635824226d250ac61d296925c61b686ce823b58d450a811d12e158d60908119135558ce1e38ae6ac63443c85856278b9e589ab17c5cf161558b629b85e32c4a47f2b15d55f07814876861921d0785531e29b90e92c5652a4a638f6d2219343687f8537295215f407f8d0ca3cb0f041df91e52ba958ae29b8eef2c5343a47d59536ac33586460456278a6e4464b12d0990af5588e77082bb06a60142b10d1c70b69460e2a991832bad46261e68a62891f10f4280848f24de494c02e91888493523c2e782490c19587e30e863f2206443ab02ca2502422f82ae1d01915ed54eea9d8c14ab6b523c2e78fa0a9e31a44a7855598dd65562898c5eb2261043608681c8aae714ac2e48568a3231bcc29585c10e0a46442b44b638dea1bbc5b15537825204cc012422583e20892a7dc0f12c091fc62c287f086fb1be41be5491894253ea9f4c0d127d102ae378953680f301e40555077841241da839c6e720e522a64548f84800b07e400246ad8bf61ab2a2ec3bb2b850f8607583e0a87b03ccab9542b8e3650f2105c2d704153cce0c88f329f63188c7d853ff8c4e4ffa98dc25326354fc61a393ea828701640a141df83be56d29c9c52f292136e60738db8a16f007485b535f87064d7a9bfcf3d27e1416602a9058a6930e3ca1548218e122082904c707272541ce29e9348915322a49bf4ad78dde2b5a328c5e90ca13db61c68a0a9d47475ca2e44f98cea19ec27c92089d4301147b64d13a0e61c92112c0cf044934461a291489a1b04f40a080472221053e0fb814e9a17010c21484cb08ad1e1627487849a1316cc78f44819a123434240847d08f2342a684cd131a12121c2418d109a133a842448d089a27344c751561d8dd256cab0dd1bd162a3e12b0cc9c1043e28a2a62c4430b2a5312b0bc13521d14a9642290ad10221b4c8d84637903621549528636ac2b4cdcad65613902e46c436c87d4a53319fc91d51ff8bc647fc97390bc8f9f1f3c76e45838c2a160c94c959c8c031f54283880b22e24e3430056118bce41f2b07d0ad0e0a1b648df52438a4a490c4324239841208e2b06c2af04bd25864b08704ac170a9c15586b2a5134a248f95353835a4d4aafac4772be958265168456ac0f046c8b74f318b2e3cc2b02c4ef1cc9580ea4d9601a1d214bc99855ff88e23ae23d6c6150f5957f6021873cabf707741fc55f988764762afbc0e5093557d630a8648abe7024c24d522f8b2e48baaf8c58f2159344e6898eb2abdf14c4334903aabdb255c28f8608a2431bac1c5838d03864482af5c6111f16)) (q (ReplayFast.packedGroup 6 0x34342b083f30afe36a40658ddb27124e1466385cb1d81032e7de842f1e6e0bcc33b86a5210100160e98004809f01dc2d184e12706331c0268cdc806b35bc89988e7246a4e249c282bd0e26168c6b98d6b21a627cc6ad84031aad00ce03d800702e217ec2b083f307de0c2c2ed85d90bae181c065803503e200cc0278d5f01b6089c3bc877d0eba1cc40a78d3702be105c91a8d65057a407a027c3f307de0c740798d5b1fe635941eb804f079a2b9a027c3d7080623dc0a84033800e01ec30380cb006a07c42eb85d90bb616fc0b885fb1a1a0fdc1f983ef061601f404e832306560ca46dc80e7022a0154064832f20520af402795210336057c20b81531b3e56fc73d8e631c7639fc07d8033039e014c2108fa8809f0cbc0f881710ac203dc0ad81531b96013c081415381b60d7c3bd8226806b01dc0b88d0d0ac20fdc1f9830b1aa20274191832b065236e47158e151c22385c7128245059600d4211811502a6548479980f71b7a013c821814e82a701dc0cd8d930aee03ec7d18e290efe014c3934115833e06840ad9520820701dc7318e3b1d0639fc6e582452a52053a054c0a91455032e30385d70bb2176c03d80070bf6032a07ccf3d2a3d032e0b88d0d0ac20fdc1f983ef022a066c0cf8055007203b40a280190042040c06481190196053c3b0873107de0cbc1f98bb706164c2491a9385057a0d8c07c8e1701a20d7a08ccf9d2a5d04561f98d0d07de2edc0b8830b02be01cc9849235270a14a407c811503a6437208ac2bd00ae0fdc1f9830b225a33b479980ed1b260324016832f06c6218c70b40f98a5207440f88777005a437203dc0071a1a0fdc1f983ef061614bc874960320fe04a42ed8db900f6015c0af8073252e54dc750915901ab0cb48088363246901ee83f8db91e06580c30390e923d6176c09483b70a5e05c42b0819f1f160af406a8db71bda38146a281f3019e01ec785864501f237c414f83af1bf604540a9407b80f605c42b094a91c06105c9c484df1bf60eb47dd8401165d035683f90e92c060edc3038f03033e3e2c15e80ed1b72175c2ed85bf025214bc0b8856101aa354469b8d6b029e1d843b187310f920464a548d69082e4e2426f842508ca359480f83ad0c8e357c4778151a012355a08cc2bd0ac23c2c32280f91aae0a7c82781151ac9035683f8f8b057a43a402a96030c0e176c09483b70a5e05c42fd856101aa3c2c32280f90232032c1e18cf3023b02e420d4119829e1d843ae8f9f0ef208947099453209e387408ac32f083503e67c1955f05560e5206ad6030c0e0edc0b885fb0ac252a4065814f0eba1de41128e2e8197105c6e78dbd2712074450980a987fe2832013c0cd22fd001e2fd8d0d0ac20fdc1f983ef061606243888007272643a483f813d239628b400f801901ee03fc0818101015236dc0138f05022a338c6f6817701aa21440f9900e804f013c83f93930a5e18243088e070bb6175c4ea91a31bfa106c8a480cb01d235146fd8df519c60cd40fe802702a2381434684b710be137426d8e0d1c06194c23740a987ee0c2c1f98d0d2c9a001c87491cb01f227540c48711272604f407f81150c12175c2ed8dfd07de106c0aa801f145a00648d180e92292040c83f852f0bf624d405481191d8636d434684b7023a11bc66d8e9f1d923a246b88d211da20cd401384dc823b0fbc8dd95e529bd046608e857c8153032c3888491015206dc82e8671237502a66b88119015233e40b984bb10861d2c3ee850b0d123b420b9ce99066a3a1208cc11902ab07e40fb8dce823b194c35b41199a42013401381511d910456783964881f343a49c9813d020603fc07b801920fe14bc2b0860b0c22176c7818f051b7203e478592a90ca6186c81084b70a1a0cbc08a8dbd1c5633b46a8804f03ee471469a411580ee07440f88d371ad635cc665817b09c603547dc40f9a1d24e4c09e80ff1a29001e0c487112c9a34341fb83f307de0c2c0a080070bb6175c0e380f900ae15dc08a8d851b4e01dc02981190c2234b46c9809d06460cac1948db903e236ac6ce8d991b3e369426f84250662091401a80db034a1d5208cc05307de0fdc0e38d8500ae0c2c4ea8607046e3c746fe841b1b5a032c0778cd31a5234bc26d8d9f004e07e419a815110be05d46d5411587de0fdc0e383f3023a05540d68e03022a086408c411580a60fbc1f983f7023a05540d6887f038e05043088d2d013a0c8c195832901ce03241978ded1c0a37d46f98def01b600cc1228173043604540d44173ac6a26520aaca05139e04844cb40f987de34341fb80070bb6071c1f9814103121c44b26856101f2105ca13841b21860d1c1d48237065e0d543088d2d013a19e40aa811d02e606b40e78a0513da385471886671c5505566c98d851aee367c6d98dab00ee07c407e80db09c63f5207cc3ef1a1a0fdc00385db038e175c1f9814103121c44b268561061603e43088219046e032c07480e301de34a408c8d851aee367c6d68cd31a5e06cc19a8d9b07660b1c0aa875906c1046608e8205023258d2102caf3132a28f4577411d95d204744c941b39b0a35dc6cf8dad19a634bc0fc804f066a009c0a88dab02ea137442f88431b66136c3a28da70eba15c4217956282eb12dc25f868d1b49054625d84d881f30fbc68683f7038e0fcc0a085611e0e34b403e809d0646) (q (ReplayFast.packedGroup 6 0x1c027859f136a02742bf815f2611027602f8007009e18241f98aef0b3e26d4275809d28024aca04ec05f07e62bbc959805f009e001c1f98aef0b3e26d40af90cd1dd64c9203dcb47079229f203ac6a52145013e2ec800727e6001c68693c1009e0fcc68683ef0bb22edc2df83f700ea14a45778a1d035a01ec2d484910faa42bc43682e5199e19fc333902e80f7176468683ef176e3be203ac04f1a1a0fbc2ec8bb70b7e0fdc02f93531439017e2cb8006809f0fbc003859716ed00de3de936a80670f1c501402f835a1b8a003cd0d0ac20fdc1f983ef000e05c4a7380330c12184484585bf0bae08d4017815f013a033403d8ae700ea017c0278037231215f4153920280eb02e40af939320fe52a4213807480f70fbc00394e70066422c017809d00f503360649233126102760af805900b602fc2be841b0dd64cf203dc00729ce00cc30486112116175c11a802f07de34341fb81c7013a017c0af819d00f600dc065c57d015321941a89202806f02e40af83a907de34341fb81c702e200dc008842f086613e4036921d057a0a9c7308e0b1bbe40ac73a403782be0fbc03c958d006e511c15883c327e258fa03dc23500f502760af8235272641fc7d594a9084e01e403dc41b01920204a064079817201d6a0a811880bf0fbca1083f707e6017c9f8841b21860d447be838f2a4247ec196405f82be0fdc1f994b727f650140a181452a4247ec0058d110659013e0e38b77142623d447b8ae716f604840648d8519a635dc6d690c5065e06ac0d380d8805f34341fb83f307de4e14017804d035a4902026d633165d00c60548a12805f0fcc0039235057a0fbca7380330c2234341fb81c702e20c2c703802f06560c9418f827d04fe35146fa8df301a64fa43d187a10e761d0c8bf803119c637fc0ca90e92a2100be00383ef29ce00d468683f7038e37ec0198e0707e648d430882350c12175c1858def005e37cc18e81431bea0b6c6f880df066a065412189371b0900be00383ef1a1a0fdca7381c71bde00d46fd80331c0e18440b8830b067609140178d45065237d406f893719aa36140ca8ce2805f001c1f794e7006a34341fb81c71bf637bc1f980331c0e48d415e93850c1216fc30881710ac2034c0178ccd261243a40ca818f19c636dc02f83ad03fa28ea019c03307de34341fb800729ce071c7054035a24a40d2019c00702e234341fb83f30066255c3059133140e00d403c9075009a057c0c9807b009e3a1c73d8e8319f6080404e8fbd246a4e149c48d5f065e0af403a407b800e00cc026815f006a34341f9804f02063a1a027c007006601340af83ef00e601e483a8a0722660fcc7ef94192711013603c8035000e00cc503913312ae068c03d81710bf634342b083f707e60c2c2bf8da903fe13ac065804d063a0ca419280d1065e0d8c1b280cd009e3e2c26a95ec819b045474b404f834607fc07b8175048a03840a78ddd1a6e3374066804e81c31d6c3b18fcb0f8a0bac0aa8e9c81a315fc275913302e217ec2b080c9001600640a28ecd1b62377c76185a309c23a8a03cc035000e00cc50391330c16255c0b885fb1a1a15841f780d1206a15fc6d490cd09d6032c894867b009a4fc41a382ed213e1b147759276809b3a1c741804d1b9500d60038033140e44cc305895700f617ec68683ef006a03442bf8da900f2032c76140d182be01cc81282ed082d01e689981711a1a15841f98d790afe13ac89480f701a237740fd85a309c205543ff88030eca01e466e81951aee054c2d88f7d1a6e0d446fe40d18ac205c4899857f09d644a407b83311b52124433d8d0d07ee0fcc18581f7029e1d6c3b18f2d1f961e043e2815501c2056c663807901a2347c6b78195006e01b41958daf057a3e940ba415b89c6125476782ef29f606b446040e1829e1d6c3b281f701fa06c407084e31d9e53ec0058019127623a40a281211b5d03860a7875b0fa23cb40fb8331198e01e40688d1f1ade03846dc84b71d56108c24b40f79ce63724026c1fb02e500d600380330c1605c42fd8d0d0ac20fdc1f9830b006a0274191832b01ee07e4026811502ea056c73981731b9105d67258dc102e7168c27091d7029d056e0b88561048a0bac3c9875d029e37742d188e7270904567388e471bb60914a92814e809b15840af8faf0326013468c8e711c8e0b4406b8790809b0cd40fc8115009a035c0ad8daf1ce6392c122893682b701dc2d184e1270503de74e8e971cd207ec2d184e10b9a2004401875d00f2053c6818f1d1b9d00d60038033140e44cc3058957034605c42fd8d0d0ac20c2c01a8e9d03f603dc6e7857f1b52053c06587631d2e1f140aac5a309c2173207bcd6502e2057c7d781931a52340c168912c806b41d40038033140e182c4ab81711a1a15841f9830b006a034447380f702aa054c7d78193022a4e1416885a3225a074c6d74155866a053c3b08731246a0af41af41538206377208acd1f0207168c9c240f7800e034419a81f906ae00cc50391330c16255c0b88d0d07e60fbc07b815b00e6064c08a810309d23ef48998d0d07e615e4375853925060bcc196923502a309c413e80248207001c019860b0326056c0d1857502061ba42199560822b3b0468c9389270a0b4403ac5cb00e9040e1f983ef0dda0e5491a8f831e460b6a07bc0070066281c899895702e2) (ReplayFast.packedGroup 6 0xfcc5fc81ad123a2fe448d8173034a069c997859f1376565443341a7923a246c1e78b2b12be26ec155815f24064fec7b683fb022a371c5ef87b90fc622aa0d2c3cf17f226ec0d28b2b180e1bc48ad8bdf0a5245ba0d2d32f0a5e155c0c494a910cd0626213913108dd05ce48e8bf9123630341e78b2b12be26ec679817302f7456c9974173a35e21348ad87e111562f7a0a9d6471099013e00383ef16fa013c68683ef00662dec5bb870b0a52165486e404f87de0fdc04283f30a5e0f1c1e78b2f1352526ca5485570be623d447b852f21d2155c023843b009e186c3118b7f26322e0a08ac52f21d252a4a9b84270aad021608a83f3000e00cc68683ef010a2b9c57a8af30b3a087c0d68f770ede1dac3b9884f0f6a204c7bf910102a502161f98995000e0fcc1fb911511c60fcc1f78ae7022a001c68683f3006602149c281ad02e604541f98d0d010a4e140d6800710ce0fdc1f7852f21d204a42ab8133039205ec5718af90b363de442687b726d60eac6f88f83252e54da0bdc52f0aae10ec1f78d0d07ee07241f99235057a001c433830b0c8a52340c1839504ae456457b859b263237c414d8df2810b021468683f315e6001c08a8033035a05ce1f98b1115ea2bbc08b87df0fce1fcc3da8855267e45ec0a9c5bf15fe1c841fd945b0e09045e2ca88aa822b0fcc1fb8a02810b14bc87481332952526c27b8557084e56dc2374033800e0fdc1f9811702a62c44501808503aa073c0c082190066054c0038d0d07e60fdc08b811307de2bd45798aef132a057c0ad8197022a2bfc7ad917a822b0fcc29488e311c22bd408a8af91ef2213442988550fc21fd43e6880f23c216ac2d3848f087612442df8aed099e1c8438e80ed08261a74649411587e6045457b84412632498457d84912bcd04561f988e311c22bd40c18f6f20522bf42838d431f164b4a042c11707e63434579800715ea04540d6815315de14a45188aff11c205cc0428f7915f205ec7b78afc82f71c3493e4085909a21543b687f5101e07642d5926f0c0a0214248938115d905de10394ac82eb03a482b4173822e0fcc471415b821a071c10690de806700cc1f9811715c50556a0a80250c5646ea0a7c00b280d045e08990e9022d047e23793da822f001c9978115000e34341fb814f02aa2f7c5ee8a1d023e045c0ad81750e1a41040d6870d1b8e0fec0b98ef90b5105d629683f7143a06b4483890b06fe1c341f784910b4258c45f284952082371c1ee82e9232a1cac10e82210ea1056e0aa8115029e0dfc0ad94b5264905ce2df85c30e422fa20adc61302b6186c3788be282b71c3477b415587ee053c08a837f0e1a001c68683f32a6604845108529079a27fc0c1827f144e1bc47bc884d0fc221048f086132509053e0038d0d07ee0fcc0a785432a660484b028a23144214a41cd8d9508821f943f38636829f053c0a9c11321d1053e0038be107364cbc75b41438d421c7c62a94de822b0fbc1fb83f3022900ce1f783f307ee00cc08ac11314262b9c09090e916ed00ce1f983f7000e050ca9980331a1a1bd41d48867270a0f1c5018f430e0a170c9c48855101e21343db812115ea2bcc0d6936b07f6394a019c00707ee0ea408983f3006654cc08a40379446165450e4033800e34341fb83f3028600cc1d4812115ea2bcc57e8529006e4e24017c3ff0b8600ba01bc1ad0dea053c1fd936b006e1ee42df884f237a3de457c414f9f0a56843908af915f616fc30c8f5682870ea408983f3022904669588af2822b43a4984410384fe0dac32186c9293e42c436780f79b72554a070c5d90e42459c103903281bf176ca9640d988360d1c96e40d586aa106a068c4eb0831033615a915d068a0cb204ec0210022051202fc6e90dce058c088404d87ee3f6a003c3f707e60fbc003939321d241fc04e805f11ea23dc027804c80bf034402f83cd013a001c83f843b076e43a49c983f707e60fbca0291bb28420e34027945901020074466867b019a52d449040d180be0f1c1f783f307ee343400383b7176e43a4089852f153e23b49988b1d246a4e1450694e7035a410485582e50e1e1dcc3d78f7703b6575c10c808504c2184419683632021013ea0291bb027a013ca0a409d80be0fbc1f983f7000e43a41db93930dd2027400c80b7017204f420d90df16390276068862b013a001c7d5907f085a43a49c9852f01b20092068c09d000e3eac83f842d07de0fcc1fb8d0d076e43a49c9852f01a2037c31695cd22b23c8ca73960301c23454a548f350c2236e406a40e1ac0641fc216944681bf3eac29790bf01b303fc2bd80d3a88e470a068c07f017202ec45888f7123224c449289290d7206b43458e0e813b001c7d5907f085a184c02f83ef1a1a10ec1db90e90c36189c04e40cda6324ab44949536813b2edc6f289212a6e406202fc3ef07e60fdc686800720fe10ec5798ae7013a017c311861b15f64c6457b405f87e60fdc003907f07de34345798ae7013a280c0d688e3076e238457f843b176e43a49c98af900be2bf4940868715ee42fc30e81010d5e383a04eca03035a43a49c9809d027a501454f409d91c623841db8aff2726580c2df86e307fe2b8ca5494a52375017e83f90e927260fdc1f9842d00be3cd407f8611217e21f202fd07f0a5e15ec8e185db0bae3c2c4b8404f884e52a2003c05f07e6)))) (q (q (ReplayFast.packedGroup 6 0xeac6e140018b52248c05f80bd00b2015c02a83c10786480c5c2921706f60e2c47092af083623d41e688c903461c740008927014a4f941b5831f05b50006386805700b20f0c1fd86190002176488a8d4b07ee235a000c5bf122200042c786e50ba614ac48b41a380b2015c1e0838b11ea1c3405f83c3017a106c5c288e107f60dec90185a912461bc402d867f0d221c6c49385810c32244400084630c9220fc411852b0f6e245c6e381a3257116a605f80bd00b6016402b85a911da0f0c982921708361a5c33145a980b6016402a83c911920b8433086c50495169e64688f48b47332437390d6859b0b3467a45a18cea19ec1a793fc8afb10fc45645778a02141c5c94571889633aa27fc68509fe1afa2b0c0e92a3a157a296d2a90aaa3a82285c621049a18fa26dc4132959108e9c78ad30b0e2b2a1dad205256d0b5603f9236851717248c2424780aa00ec12682d500da091c05680b3016a553c145865709b6109ca0a81e108d90a2e126803b05aa091c03680b32a9e108c32a828b076a0fb401d806d00aa02b41c184bb09b21bb477180ed016a40a4a1394bf09b6223c84144db80760a4224acead1d7211dc76443b580aa00ec12682d500da108c05682470166553c32a828b0706078425d875f052318f451f428b80aa00ec12682d5048e01b405680b32a9e108c32a8291092a136c14583ef0769136e22494a0876b093416a803b00da02ccaa78423092a015412395a7015a195429683b52b4e05d4089819a876b142c02a803b049a0b5412395a700da02b4059954f0846195424a852d09b605d4814819b044e377c7178d711fa63f341da8e9e8a17093416a803b00da02ccaa78423092a091c05686550a1601547e991270dda089c0878d868a1700ec036828b016202b402a941507ee546404e8d8689b7015401d824d05aa091c03680ad2b4e02ccaa784230caa05d428584950a5a0a4414585611fa6136a2b0d415071e066c0e583f723f514b61dc815f09761d7a285c0ed015a01541c181e10dda3b8c3089320884700ec16a806d0166108caa7407780ee1e9a0a6c5af09e6515a07ec0fd01b60532275c0b72b15138e70c8d6103a237da270c57d23861bac0f044df8de62d8a0f0d35503c1137659c83c914dd136e113819a89b30e0c1df44bf8a562f7225dc6ed097314fc29e8024892f2cfc1e48a7481f727fc1e48a0c805b00b407d449580760a4430d92f2891f10d4a4c448b8972375469984bf1bb1119638f85f8884b161c2ca8a8688470934418901307e60a42210c3c9168901a60c880ff00d205a220cc2cf212d101606382188413184410486088807187403a95e087cf155478b43d78e42182ca7d8608876747eca8f864086ff1c2c940436580ce08d407a436193860f3c57e435f8a321b321a3c2a305b50cd631582f70ced0cc67708676865f474c1f5431d9de60a541de42ef8b0e4f3a175c53f02210ba6040920a857f08341f3951885673d8c64c429f8c5218aca9b42699e8a4d0c86b425783ba42f2069c0d31b51091e03680b30565089e02a803929a108960de85e522310876366871d01da504a0e9c12503dd048e1dd943081f703ec0e981228437546408680bd2922508a10cc0f30a41081652f859514b907fe28986cf09a603940fc41fd88861bfcace41fb8dd219720fcc4d3128e133a0f9d1c9064a1b3a009c5851e82004c24541f18c2a46c20ecc2f70c56507a0d9c5d30e4106c603382da835744e433141a9a9661b9c87141a78b1614ac2e086e4834b19fc1be417385ee050e315825e822f1a4438e40f786d609fc85880f70d91040e385870d15d503de1fb827f24fe1b3ca4f80f6811b10ec94040858a5206b43868ccd21ba17f486a404fa8f249da019c32306561904882867a800f001c68683f707e600cc042804f115e22c45118a210b360f344ff808d030628941e3963b141a057c7758f6d022a4df450e408d944e3de442683c72c761f84506915b11562872027cd0d009e1c340b9859b011a06b4081879917f9040e6868085009e05cc2cd83cf011a06b44dc83f3270a057c1e68a711232245c38681a51dd63db408a8bdd08825852046c0850066013c0b9859b1a1a0f3c1e683f3011a4e144dc8917123229c40af810317fa06941558eeb27f63db41fd81151b8e2f743dc84410fc6494a081c70d0f3102360428033009e05cc2cd83cf078e0f341bf830b022e0234ae2880b109a1c148d78f790daa306c5a089bf034e1efc1ed83fb1ca6040a046c08d2b8a2132046c37f0b36050caeb82690e1a4a941e783c70e0a46bc7bc86d5168226fc0d387730f7e3ddc0ed83db21560874046833b080a1d020d3c7fd0fd2169c45585bf29362f8a0a1c70d0f55045e042804f02e60fcc08b92c50e1a166c0a181a707f641046e341a78e1a1c842df93530daa42b20a1d389126224bc67993f4822f069c0198085009e05cc1e6859b06fe0fcc46688c9265648d40d482af022a4c94294811708823fb43ef937514f21ed42e18143256d06a6995815f24064fec7b683fb022a371c99287b90fc6045a0d3cd0d010a0fdc0b9859b07de069c0c192212032056c70541a7806602140278173079a166c1f988cd119229d4a4f91c90c36098431e843b265648d48c1811514d906965fd818314e1040e1fb8a771832040c6074173809e021401980071a1a) (q (ReplayFast.packedGroup 6 0x40c43ee91f29ae7133cae384d29ad757dcb1b4d618cb215fa6afc3f52c9535569c98d549ab752242ac4d57961624d48704d5588ae41fa6a8c2ab1a8b1a5c8de8d438cba19843129048944304bc5104d198a62346269bd0131a19040608081c896e722cc5b94907846a241a69ac5d907ad34ce0968024961f149c5874d29855608a4679891e84530e3c1144d198cd240da68ac5750dd9344625c891e97771c245dd4d0da692515267cc2a304e60b7a679c2812b2d33b629c892a99d7040409f4ce3900216aa66ec5992c0d336e248909290e30b9c438483d835a20f266ac13521fd1d1e35186a5019113c6351874709e2428a669d159060d33361c58213041e47cc1e24cad993232b2663d501195b4ea448d4c998bbe281a3cbc5dd0f2d1d8e48883a68bcb568438e87630bc91dbe35086230ede579a649cd890e3d32362af8c5588763ca25c2cb8521cd2e4e2df83d6970f04d42ac855f0dd610ec97783a6970b0a041398b63900215621ebc3d70e392cae29890ff2572174c7d04b23826a439a570c6a115c12baeacc802495d30d8c1b480c895c3388c23694be95bf02cc78a4ad38e46081c8f14acb816a031411b45eb8bd6032252fc6e30cf929762ef8720947b17ac7ba4a3b894a4602518c4111f85288609b8900940b3bd414a872493e70b7c7f082dc8a5b0b7c16e803d1fc11336373959e89330b74aaa82de83571b9c37581aa80b737447b2812f0462157c308860b0086133424c805a8003000429647d380021f4a174c00105d10b5600082d489c3000427044bb800212ea25cc00109710f5e00083d683c300040f0429f80020a7a08ac00102290556000815482a300040a849ef800254da03cc00100f113e600084f893db00047c749cf800244824d8c00129f524d60008934932f000456f4993800257424bec0012b7125c60009594929f000498a49478002455249dc0011aa924de00092aa9267000485d492f8002479a495c0012735249e0008cf2924700047f7491f80024e6248dc00113dd1d9e0008766922f00047de49118002449a1eac00107a9242e0008fde920f00047324901800255da47ac0012a5d23b6000940a91cf0004a1b48e1800242fa46bc00124c923260008efc9183000472f469d80021a72117c001045d22be0009458910f00049af487f8002521243ec001275521d6000940290c70004a11450d8002143242fc00128292146000938a872700041c947d780021f5a424c00123d1210e000900a9083000485b436d80020db241fc0011bf9207e0008f189027000482f480b80023c6a401c0011dfd032600080c8804b0004012480180023b8a3fec0010ff91ffe20590748ffb176483a82ed081e1a7428c82350c1d1fa631493548fbb041c1df47d18716102c86f46378ba64ae49e985b886f300043488d8d094a56bc31b87c91dda0bcc1b68f6106f11f2634884a52b5e03041a695a08c6f000406380b5018a18da3e2c0010e42104c85c47bd8d22195219cc3390b711ee625295e68f5f0e0c89c47ab8886531436986d5164618ca3d3cae1244d1e8e13087a18226439a3c8c0010f211e5e0008d8b0a26177c1b686cd0d2257cc34e4793a8fe1b223c8cf6f2a063e123bfc6e9070e1df6ad08f4b01490c261848d83069a1c7a3bdc1f90ef6026a071c5131616184424d80e30e7a07e43bdc0111e3d027e311809e8ef31a4436347778b322c3a3b7cf21013d1db61fd93fa8ed70aac7d847658002549c853929c8ec70d34060875527c9179683685e501491d8600086910d8e00a46c6871d20be56823afd1e11eba16923aec01f26ed1d6ea5f8f0f2bcd1d6604381da8eab515c0a690708ea3188c350867c8e971114226871287d3000487281c121ae12941f495d10cf23c6428b8745811e134a3a1c451126615723a0c0012afe11348d4473b8e760fa4872473b894a55ec33c862320711cc686b94b10dce1cba395c00107e253d430e872b06411cbe252957b27f216e2395d57b089e0bfc1f184ba8acf000425c856700491c9e2e986e70b6a19bc32a47138002115c87281c12af91bfe36c91bf1ef11b9637686e38002408a344c0010ba635241eb86548d0b08d443440098d42002232ac5d30e39194e0008273271618a425d4647847a19b231bc4a906f117f620685f38d521c7a2f2c6291c591736350871c8b97052c65645c38bc615ea2d8c70b1df516ae22285568b531c1489b895c8b4f03fc0b4427baaae05a20fec619249907be36886db22dd068e2cc811b03f902fe23d8e26817b1acc38e40af8dd6157202dd15303dd0166385884480af10ec888405587da40ca00ac94f1b99000600a80bd000202bc05f805900aa0b841ba827f123e09840d188e100b64b0402b92170cbe248a0d1c0bd00b2015400080af017e068c13d89008347000405f80af00b2015416d83f306e9015e000892b11c2016402b8055223a205440f83c7252631d43d788ed110e0f0c1fd819d229a044c49795d70b4d02f600080bf015e016402a88c906ee44fa00ac05900aa0b7c16088c8800302fc05e8057000223b496088e107da23d420a8015125e0ffc6e980012582238447683ed11ea005449783ff017a02fc20a8059075e396a00ac00111da16a449192c111c20fb447a8381017a02fc20a805900ae005438f95a10cfe249c184861907e6235c173866b075a) (ReplayFast.packedGroup 6 0x3fc2d890e704c23f7e8568eb70de62fba6afc17707060aac1de84131efa3f7c2ec8d5e9fbf05dc689c2ab07060ef420583f52c5a0e0c15583bd08164e1c2098411147a344c8be8d589a270e0c1e0816310a212625aec8511fbd05de1f681768b6308ec3849619195d05de0bb85b11d862d3c85688450de61bd44088b4316ba46e44784b4f8b1e344a478c8f112fa2d3a689d3c3122a25f2645c6eb272e2a9a2d8c1770b6226962c7859f136d16c67618b2a82ef0fb407081772c2e4cbc2d888218e1a1b443848bbb0e0a497c5d045b1a15a1b5437a8b3f16863fb459b417787da16c44109075006a05dc106948f176a0bb433f917109fa40fa410c9d107ea3b0c42290ad10221bd44d28b3723722d0a2d8c3ed07ea0edc7dc8ec30b624c745a145b1876e3ee476185b1215a1bd447745b19d860edc7dc852f0faa42b441b86d50dea2cfc98c92a525c2208421d82610cfe3f7c3748389166a2a9c23493d72922198c2488d13191616fc2d88b3a9a2751746894aa7870e34ccacc886290431afc4108507154d3f7e29791bb14160e9c3128d329f73166cb20478d9cea1e347304b91879627023bbc7d5109a46bc85686d50dea269c5ad877714212cae97e90ac897f12fc5ed4a0f978a216c3da83cb1f7227124d2c6f50daa2d4c4d28777141d2ac65e28b2b1769285e3868709156232ac50b808717213f6e2998d328ff319fc3fc4faf854a3eba738d3a32749319e1ff911697af14cc4014ba39ce230745eb8c0118422c2460c4acf98ce31ac567948717453e7e2ae82891f3d14ae29585c926a510862108a7a9f5f0bd412f49e79f5e2fa2177c2ef189216644f34fd58242349a64fd07521660bb2637cc5d0b0e31f25b0c6f30dea2d82636c683193d22ae4558d2718dd0ace63682b29bc717b438e4d978dea1bc45b54d39837e16ea695c1dd0b710ae615c82e09a4b349469c8d2b1bc529667d48a5894cf1c343848a6696971b5437a86f116aa365c5a54da9a64636a26cbcd9716d52d7e3788b5e9f9b374c90a9385161242a27e5d58317e13f0e5f18599137d3e867d08b409ba72d041e38af8927b55046e946b185c60b8449e86b08b6b14dc88c85b521324b9c2bf4fb99f72267a7dec215042215fa7ddc3cb14193ebe7d78ab69f7327044c4948713513ebe5bb948717c93eae5ba948717a93ea61e48a629f4b56341494bbf8e1a1c245df4b5f8de61bd45af4fa1879626fa7cfc27910013e7629a8802978f0e0417381ad07b9270e4e18b44857f174c15f49c38796270a554c8b31551291e5238bc6857f0afc3904f8f8bb658027bfc52f0b5658a27bbcf61167d1c5e37787169eeb1844803860a9ee71c343848bc29edf1b6c2a54f658cfe1b227b1c58f0b2e310a7b0c3cb13793d760599412986710f46194f5b8b2e2f827abc59716a53cd61e38af69e5b02cc15493b693a7167c2cb89d29e3f24bc32e4f1b8d3211ac3304f19849a0ad278ace8714ba246a785c1590452091c0ce4ab18e1a1c245584f078dce174cb1086549dff02d41ba4ddb9d0e549c6ed80c89dfb0d241704efb86d2019c1714ef98826552a77bca430c793b8e02887571da31a9c2564ecfa55204fa766c10b077d290e30d8a43084e2c92762c9ff14c606b45384ec199263b0438f4ec38e1a1c245c14ec186a60f12755c6e92ba93a8e26d94e51d0e551c0644ea18bc646ca74bc53b12a53a1e20893a69c8311247204e839002155a73fc5351cc939de30d82ab1486383c11f4e73a7ee16d2738c7070e123292734c42709c1399686582850049398e4008d769cbf16fc9ec4e5b83423e2c3084e538322480a712c61f0c4234ca540c6e90dce575407f8169018608447124425884a2a02725c2291005391e1dc819c9c83186c2288dac9c634ad45774e2b8a5e037a704c22d032d07ce58096370a2607cc70484f51ffe0c948584e098a260ca426941f38a2607ca6eed4af077d35be30e94048007335c4ee80029a3f409436440039ade347c6ee80031c1138a61e1915d281e19da713c1632ba9325e15a940f192d389631082b50319386615a940f23492e6e0ae840907852e5e5cb858d1735384e34d82b10cb9383e213863c9c1b4d3c0ee4e07a6c63dca6f8c6e91be138161e889fe9bff00944708dfd888e18f26fbc8030c3e21f23ebc643088e1f5a6fad3670c7d37ce9028c0682eb06740ba819a9be30f041df850b289915c60e5844b0ae218f431089ee81a7187c0694def9e1641ec3634ded8a2e143c0644de5816a031411e4de19e9e4aa252ec41314b9376e4cb8dd98a321b3a0f1c1e3137d016e1f8805a9613124c5844b299602144c59481fe9bab265c06485170d9d278e2ce858d13c50c5e7a7940485cb0b9418b4dd393e216544e94dd1804600441474bbb8e1a2eea645c52f0b010ace1598c8a9b9b47b42798dc29b9718ac33b4dc9818219e26e1c5312991370640086ec9b7b059410b4db781624d926dac68f0d8d36ce29886ec9b5f00e42ae4dad9002239a6d5d1d110d936a69d08c52950329fc2c68a809b4b05741e14d9f882203226ced5a90a81101e20384090191210600888409b371b9c3128d999a6615626c9c58f0b3e2612699c13b1a6536266c28d878ab2155c22289ee9b0b14cc40089ef089a157a6c1c6271b0517de2fb820f0b75360e37386251aef27bc2ac47dd8716))) (q (ReplayFast.packedGroup 6 0x7c46124bad9bc204fa5d5d2871c5d2e265e4849317b92e1e38490ac96e70bb464f84ef159640fa5b8cab717ce2f8c98f8b76879f26241e78a9a934326845ec4b6dab5a2f3a5b4cd350176327a5b2c70926392d865fc8bc716f917b62838c2e8bd717b42f54345868a0aea5aec80105ea28d25abc68112b92d3e1f98a9e969b3eec4b94b4995e22be40fe8afc968b438ca828e2519d12c7e9128c0495bb1a04afa9584954f1bac55340d38c36034a204c40919991eae2ca87aa8f2f174c3cb418983124ee256cc6f92ae52b562c69190959f38ac7c74aab8a26135a1f3c42b07cd1066015841883d707ac4544aa99a8e22a2078c0f120ed28de30f8dfc946714cc9cb4a118e1a4d4a4fcc5952c2927d638690d493d31c2cae549cf871e273a0d7c24f035d221e37388868e8322443a049e58b1e53f24edc6f10c9927661c1945083fb1bf40fe49d78b2e167c4da49ad98122f9488d8bf2935728cc6938a36934f167c2c789e4806b41d42ec8035042235e24d1ce951a0a11ec74748c39b8612bc06281471b9905de1f9817690b30d8c16e42bf8dd60afc95c48219fa61ed6023845a8f23110421f89c682ef3edc0bb44b18192019c11a866c85df1bb47e985551ebd05de1778383055605dc2588f7d1a8a2162258c38305560ef41e0821109620fb420d8ff31e5912c61558697237a19848fb8d4285df0fb417781770f2212c441087b50a26362c6ab47b59d86114c3ea884d0f6a1c149198ead0dea305421f8b4c8f6b211c40d85970f6a3d5c5ad89a316911ed642d87b513cd208609a897d001600746c5881388ae157a258c81302ee1e4476188470faa4cbc40d884d0e0a48cc37a84b110423052409c17705de1e44761961709be1172335c6eb0a6a14cc42883a688bb3b6c85642ef87da230c0bb82ef102611749e6866a90274ebc40949a3a45e10fc8db8b5692a3110421f8b8891870fb41778177118611744a849a19f562ad24a8c66b0b3e163c4f289a31c7a2634a9f89ac918714bc7b590e923ca576c23480e31aa91ede9f78be888bb46f434b961b1a850bbe0bb8fb905de0fb45079233168d0bbe1f6879082ef05dc177845d10b253347b9838305563df44618b730f6e42b463793c50f3a24b62c78c4891872164a668f7307060aac1de83fb1efa216c3da88c318b242b436b86f315b22eb4a398c8491872164a6683f5026a2eaca8388c288bb0fb40bb82ef08ba1edc5b08f7311674f0c85647b787da25f47b98b8712c911760bb83ed1ee611743db8aa901c2216c85687b50b2e25423dbc45d02ee0fb47b987b7215a1bd45a247b7981616545f3445dac2e0bbe3db838305560ef41e0821102ee24b422e82ef02d234341f680ff0c263dcc8738261215a211c379881b0c6a31f222ec7b708ba1edc1c182ab077a24b40bb840b1ee609044d088b32159268668987b6925b1edc1c182ab077a0f041088177299e189c49681690032366a496c38305560f04a67862502c624b45ae4951959e2d623dbc177138509062cb859f13b105de0bb82410f6e21661c182ab077a0f04108885907da439c7f9819105b5216667982ab04520e0c1de84eb125e0f041088851210e0fb442c44eb817213aa42cc0d50cc51ede120817712a20e0c15583bd0782084422e827b02d21b9c07f8859246511761f6838305560ef41e082111fe6509c20d845d01721eda4a8c3ed07060aac1de83c104223fcca13841b0172031c1aa845d04c21edc13d81ab0c260e9442c8c1517ee530c31a48598ab24f323dbc38305560f040b1938710a11176873885905b509060bb824108ba1edc38384df169e42b23dbc3ed0f6d21c62c7859718951ede26f85b10b1e165c4a8897d18951176120817707da1174335c4df0b632f14856445d8b1e167c4f489ad134626344f089e507020ffc17386830c2e19aa120c177048216c443892332c2e0fb460a89a10f6e11045b88b3315562b7422e4871ac2e0fb42cb89a117ca1bbc3418f5b16ee2adc9f788709343585c5f445b1848205dc2d883ed102511761738b6519b611723dbc6f50e0a213460f87b7102e46e44f34821a3722d6a409cbc510b61ed440985970b3e4f2c4eb89a11356521c4ed45b19ed614bc87493930aae04b4aed95dd163e0fb42d880ad016e01cc11b806b19ae229443b8881110620f444c45b1a86624aa120c17704820fb4b0b8bc50faa21b42d88813a46642b436a86f509622d6c7f68b6c8b634ccca308b5104d61bbc633424182ee090212ecf371b7e1602120c24107da48cc5e290ad0dea2ccc4d38b690a0e09741fa8a108483166c2cf89f9131e27d490489f082ef05dc1c182ab077a102c6af85b12b9231046238cf307ea0e0c1de840b07f60f049e18ad510420984856884521ce1b5437987e3022609040c8854d0c22182c16d89391025311e155813512fa2ac42ac807d0106157c0d5814f0cfe45d42694c4182ee357c2d8838305560ef420583c129aa041c07f810b21ce4ae41308bb50ab24f347ef45b19abe05dc1c182ab077a102c1fd83c10b623b6c694882115aa42b442282610daa1bcc3f190e7022606442a682db1882311c1ab92229a5305dc1c182ab077a102c6af85b11db60fec09a90e704c22b525d5c13521ce09cc67988011a512b5675b8bbb215a1b5c3798bab15aa352c63d45b187060f04a6a8fb907ea) (q (ReplayFast.packedGroup 6 0x60c98688d51a251e6e01a870916721bccaf844219f2a026c28a8610862b00d459f8125141e202c3cd8315006a0fd421087bb07e61dec3ce88f091e705dc03d48f1954a2d6c9048b5888431c24423881b062a00d4210480b8f36202c18a8c588f770fb4070479ba73e0c544f34543824a00d44778d3488432cd4a768b36862b049401a8a0f0a860c54b0b81350abe10ec633897d11e227944794315a73e00d438493190faa10ec426907f16721bcc2c787048543541467490e3025204cc4704125854200d450787bb024a01545a88ac3141e1eec09283f3006a1c2459e8aa1108e27e485692330f3610ec3788b471682186c0bb81eb07da190452d8421165e09841ad8314824b1eec3848a230faa21144268811024a46e4561ca23006a2cda511c7bb006a1c24507961710163b6485647bb8e121eec51188671b7e4c2485689f90de210ec8ec8dd294471eec9cf89e78f3a4c223ddc2a1006a1c243dd958710ce2ce44d0c6f30b1a42b23ddc8670b364e7c01a8709263242b421d86f320fe2ce2150c035167a0a8401a8b35166e10f438489f9166d0a861508035141e1eec4d096171db1268650782a10f761c24856961710171bcc26e817716bd1eee38488672152166c422884f108e1ccc9198f792712374c0f58d412b4a4e348cc45c3969642b2092c035092e04940bb8f7916d50a8601a82a0815f02bc1d342a18e12211c40d8b3526522cfa092cb6716a50156a8282a0806b049401a8055141e24a44609258854304d44054125806a304415087bb00aa2b0c49486f5141e170c4d08be5024a0fb47618b830faa42b443683c90b0e29e45f981770ef634d460b8c1d183e0ffc8a649a1925204d4b0b897d17e6157c53c843b04c6163c45645c3806a302402a86f50b851eee01a8bd500aa1bd43dd8be50b2e1e9a414c84d109e205cade47bb806a24a4507897d24b1170e1f68ec30b3642b22dac5370b850a861f98054844b1654302412587ea015690a8035824a0154507961716ca1c241508035044a0f243dd86f50ff9089637a85b4806b08945b28a0f024a00d402a96170dea1dec41447bb921a29b469a817713ce1eec5b848298e1216d699790ac85430fb402a422587ea015601a81250e121bd41128b6500aa16d4ac382a08ffb165c85645b5a2e634d41e38d411e6a4e249048a9a80ab1c2437a85b52b0e0152112c035024a2d9441495870ffa3734112923490532d9401a8125141e1ff42da877ba1c2144cb178b0b046a1dec24d45b59b9a1bd42978557087616d23fec035024a283c7b38d5f1b9916d64338f350b3653e202ac8672b5a4c2201ac05516ca1c243fe870f0f7e00d41f689a0806b015401a87090ffa0f244238733105216d4511817714fa31bc2104a23974631bc6f047fd8b6a04945118b6500aa0fd463e8d348b6b0494511805507ea16d201aca0f024a288c5b2805507ea16d463e80350e120f243fe88c114e201ec07d8a4d14d6124c584930d2bf229da3feca23024a283c02a961707ea1c2442288110dea0f2485685b5006a38940bb859717c22e245f4963911c9015602a87090dea0a8671b90ac80ab283c0928055078e48d44718d1280ab37f483f843b16c100d602a80b7006901562ec8054806b549c9d790750bb21ff481a803505423ef2715c3c914d5389624b8a6d29da29aa6fec709078e21145778aed15ee2044a7645b58b9e0fb42da4de1980630848ce8c1a96cb001c0924b61a6323cd2511cb65265e37f46f08a0f16ca166c5118abd0e121c3c43387bf026a0fb487f8b609bfb0fcc5b2859b10cd37861fa8a0f024a3d9c6e6cb651b7f219c2ca93089b37186c25d4d6b88963e7a6afc23121c1355e4cb86cc9a8f10ec87c4d45815a02e41ba4d438b1e542a694c2bf0dd9349e2c390ac999b5414a798d85296531be341895c9723186498b4125824a333247bc2831182190c005801d1b161152092cc6f11ee2e440928a0f19aa04d41f9855f089631f44be8c669a27432ca5d8cdb8396398a633c55f18ce158472d4cd1946e07fc580963709ea265c25a822d0baa2c3247bc8f7199b1bd462cd347109a4f0c38244bfa76212fa47bcc6f0dea283c09a85590abe149421d88f707023164490897d092d23de1f68fa911ee25f263ec3ed1ab131be1e38af10e121bd4af84c678ab206840ce8535045a05ba62cc7090c2e3e9a460c8c105062d26374863e9017112c5a28a331f3a1572092c3f5078e283c5c882310dea48d457888e30b1e319c6378f3500b631644058705109a214c3f088271692186c8e4863d146e432c1428e65087604948f09385037212e4a3e8cd10b75202e00b8b0d0a26174c2ef8d6b101531be2c79497261204bcac4855e98cf0f1c57886f50b1e42a402d8c590e6b1cd49a54c61946e200c3eb4c5987ea4c22620d34b17a12e4676d8b64969f14c4a1d91ec941f283c4cf859f1721283e50789d71721283e1e58b4f17222a7c1f6859b134a26ec1db8a0e972331044cf8c4117220f4452d4c4197223102528c61b2375052e0a58a50989311244314c47a4ba573c4da4759944a2afc3ac8bd098830f24936426584ca54541318a9a97232e446208b42844b432c2898d8b083e07fcb1b8b01146e49a41b784f5004a032411284b498832e4454f81770e121e645a04c25967a2cdc4848b4097232d945c84bc798c2) (ReplayFast.packedGroup 6 0x10cc23395e0912739ac72d83ed07ea04d409d812d0476146c20b89f31d36387c77089cb250e062c44982cc9cd7396c1d083ed082e47242438c2e9cb70e8408983f307ea0fb4a9a8e5b2162154c09a852f027604b44f980a11dc20b3467795df1b7d396e8e484870aa539668438f2b26d939462e78566996b329c65a4e4987962cd271dce671c7e0c446b14e339b7e502416e4e25a3b618426fec41713ee38f474f41bb837614f425585ba98d331a493892729be7189432d4a5b8dd6296a481ce9512063a6a6f0c2832ad1377e813824a9b9b18a4636d5b118d933b6af080c719f51ade05980b50d6d19c635786e30ce202e46764dc58c5235b26dfc34906e936ee6dd83531df936ee35b8eff0571341628e8fad1a03019c0d04cb5aa761edc2208b6f11590ffe1ff8bf6990703b427643ff96720ffc5bc4c6998d649446344c5f80ce08d40cf4c5d9906317262dc66118a350f41704495892a317c754847d1d49312e62d8c4b21a2314262fc48308f23ad221cc4ab087111fe6828e9b08fe3a52627cd011ac6453c89640fd9bf638746e78e7b075603f25a9cbf10b0e2f8a2a9d53b0f6e329c22085530fcb1f943f3881b10aa1c143698632945f2e745178c5f189e20f45a94bc7908a4b84794881108822f1a653c5970f6d0d16171834505bd30ce42288111e5244748fa4ab3804212ac25c932694331c1c3868ca714322e540438ab2985f30bc3839333196930be28d8453265e3a3474c898f1866141c6174d138cf6260433a4c29aad222bc2d04991976e1f54426898f0e0a48ccac88c5e931f4a9450792331851263603394169317137c5db90ac90df26444c5898f10de2632599c7b70b3200c43db811b1a05172e11d87070e1a4a1c5fb85cb1665340e0f78d7499cb1b9c4b6880099bf39ac73e830f1acd297e8bc8d53140100be20b8891005d240e23b8e8e91f717e430548a588822f2244dce991a0611fc74948818cf601d418045f5a7c2147c063830114bd00be03980bb016e08ec2fa802f02fa337c83488fb22be240a017c881113622944418877005e22620c3cd03030e387266ccf292a7505f60be818702f233620becdbb02fa33921c2c38510c656c46894d9188de41ec88680c71b91363e8bc89729b035204311868f28c927c62cd89f09adb509433a4d5f804233d26aace3d13b9350e06180b106e90ff61fe897288f7340c23d8e929a7f030c0588301290219dc15d906505b527762f789dd1d3934be061837505c519f6239945f0cf9347635387229a2f12ac6e14bb38e0a42b4426870b0e1a35fc5d94d138dd231b44314d0f8e161c345d9437f88860dfa67dc301149133d6255932699e325b40f04ced8c520b3479586b698db128c33d46818d0231b22f0c4a90bc11dde3bb923319d31c345de4c839be6323c2e08c8298bb37cc64d42f19cc239d46ef8e0b05e23a7a629ce61058a3a22619cc3318b930be629843d185d338683f8fd31aa9109e83f84271aa933166eb848898fb45f437142c9998a0b2469249cd939a35b2276cb4309d900167448e0b1cea3a7c6d880051ae131be17684ef193d31662cf91dc8913188c60e41d199c2331423d8d3f1a5e12240e88d80983b498c67680248913363c23d8d90890f188c8dd41df83be122424384831a39122668784891d512f56267910d09012e8e2cf859b130d0c4e67d8e8508fe3a020efcead1d921214690409f8d1e027a0e2c1df038a4f84308414b9ae23a247268d211bbe0c4ca9e814a8e7f3ab4276873f1a4127de71781791bbd2736244847f1ad1272e4e689f70a06272a33ecf210cf92e46790914521b12e2605c8f18939b140428389cc970711148be8d3294bf147c27789170176297a33ed1450cf92dc68f782cc949355c433b4981869e0c02166c6770cf2020c371414b9492052c4c042c7859a3f0467882c71c750b3672882cd1c652dae0238ece8e9f33c4724847f1c850ebe0238458819f033c3a742d185a20b141648cfa85a333d41688e5087572dac1d783ab1b9d2dae6e28e5896cf2d7c8564b659d5a348427684851af63b225b0c021002204fa39fc4851e023b22137c73f04dd2d6e28d916b18c12d6669080271ae12d3e23684809697031c2324b47a10e3cac89c4b43a39e345a333ced31cf2199c7634ac39d7a3ac43338e6e954b1a0c3408c8294b71ba421c4a23900e1f7a27bc4f708da52442f84a0f908e206c22086330dbe45a24f3c15f298d2786470885f237523ce2cf858f1129112e2258ce88f2f144c3cb860c889754142258805259a01043e994f3013602d407384b51e8d1a2e30c868b0dee158c32448f18b3e163c4f048e7979616444d948d5937216445f5463794ba362c743891a895f297440585d30caa0ce427a84af0c6e00840e1480b881606ca342ca5d2b9228c4286868501911eee51281ad17f51e762988b4f085216ea3cdc38b2922217a39ad123125e239a2a1c6f10de62fc218ac6f3172104965e7844317bd00d601a8b43024a1e6c38485430f761f544268735062a00d42cb8b368a871e6c18a854326122c4c9c44735a46623cc89544b38de6161c39a4315862a049401a8a0f00b61e7402a83f319aa585c09a88050abe12cc82d8b39166a28345508d4316751e765078035062a049402d87090f36561c1db907f0876577491a8a0d21524e249c28fcd0926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ac15c803104c20e941398281073e225c2448f2100c601d4636849f10a21164481851501fa043415482470192055c704410d87da105c4f582b900620e7c1398dd7050212241f988971e420fd413080630c460e9403a8c6d08b2240c8a586650c8a0af408682d90cba559c66f963c821b0fb420b89eb057200c41cf82731bae0a0424483f3112e3c841fa826100c6188c1d2807518da116462d890281fb4f34113886b08f501d613080631e42105c229890309d2147c3c580ed0342114c20b8777044d018ea9d8ca71d6d00c64f582b907da05e43118dd707e60fd403a83a70dd60e1c1c485a101fa0e1424f84a5021a00c403287851e06018c11682350c8d018e848860c8063129431184170062018c0b38ef30cee44bc14d8f03007a11fa14dc4171d1d059e0188623082e0a6c685803d05b6350ca3c8f1102ce47341fe429b8062188c6eb86650c8a105c15e87851caa3f1c14d8301069e228a031c0310c46375c20b843b0f0a018c1528ef30cee44bc9de93cd1d3d0a964518dbf05b903f61f683f300ea0e9c1c389eb057205e420b83f508a603f40be82a50c46375c77986770d4644bc48193e10a3e242c75342a587da0fcc31186eb0b420a94790865e854b0fd4a739095291e3c3c32f417daa761edc65385cb08821b44b0740fd88a6105c3bb8e8f006300c43db85770aa501d64f582b907da05e43118dd70bf6105c1f983f50226154c03a8c6d075e05f40938131004a4ffc1528cb705b63f1c8f88f2f2352135c080850d01fa539c9e1417d8c46224c0be82a9196e0b8a0bec89318520ffa03ac3f507da05e44f582b90226154c1d0841707e6114c0be812702621ecc03a849927863a3224cd4e7054a4ffc6eb84f1093101d605086231bae12240128ab300ea3bcc33d8677094e515caad40758cca191415e8e5505360c0405980750bea3c84481429b9c760a6c73347b387ea0fb420b83f313d6044c2a98131014228643c88845109e1eccb138f6325a11ece517859713211e4621f88a482fb27ac15c845307e60fd41f681130aa60e84311841720ce2d843bb822702fa1bb4779867b0cee1a8c7c04227a79a3a320bec6231bae0af460e86ed044e00fc29b82db0202350ca3c94751e221ecc71d817d189d1dde3c889d30eed1e463c8843f1c9127ae14190b08573375c15c898b8cd6156244bc62300ea450c33d42b987da375c4be83f307420e9409d82b9054a27ca40ec6091f3618421ffccb711260b6a15cc6231bae200415c86771de60c04a3a80b313d50ae6aad89f282f300d41ff8179073e0a04141827307e60fd41f6898b14924154130881d0cfa105c481914b112e02cc07980ed05712076a9d8de90f6e44742208cd9103a1c1c36d87e71b2a3032524c17913bb09cc14083a5139733942ac498b873e0a0413983ed07e633143118d13094a272c990898a939745f426fc28104e60e945b143ff806a0fcc0bc82830a360a0413983a504c20fb420b83ff09be263c65a89030cfb36444e586290cf9263e672855c89bf115c97b88af0c5233b21ffc283073e0a0413983a507da105c6eb8cc50c460ffc61787d325ee22bc33d80751e7105e60bc8034830f135c26a904d01da245a0bcc3f507e6137c8be8179074e0e144c78c8b07da1bac37485a1094a04348588186931f3f1c01e8063112d061e2528bb70b9645f420b87850086061c0d08adf1e220b8a0c3c23b13a2061a3c2c49f0096023c6978647819251e417145cbaa76329c50787b682f300d4323878502f2137c8be83ed07e60fd44c7812702621b8c2e58fc700ce225c636802521960eba2e5c4df02f20fb41fa83f30f0a191c4c78131024e172c8be86e305b6350ca3c816f1e22067a4c7c23b24aa4c845b090672bc6263c66b803900d6224c05983af0c3a33ea4c7c4171aa9224e7e391db09ad1e1601a864702f20fb41f989cb21621e122e5cee10b951e160bc811309be45f41f6841707e60fd42a98893024e04c4371898f1b7611fc17189a30cea03cc3c2489393a23a7a323c17909be04d409d812d13e63b8401a85cb98fa0b341a98a4882f3137c1f683f307ea224c2e580352642472408985530c4605e4323898f9f8e019c44b8c6d075d191e4c786470cda03bc171498f9a860b8a0bcc41704764954af18e1d1b9e05e44ee45cb87da105c1fa813504764c4c92a85cb1c3a373c0bc89dd1b86129401a45cb9c7a172c595489387da47241d0811309be105c1f983f51126154c01a91c9133645f431186ed0a7214dc080898f026233149ff82a5196e0b6c7e3806709ae13548268916996f20b41ba80f309ad263e11d89d120ce3b3c113803f030f061c6c748938742121c01a46718dc619c404082cc8aef046c71e44df806a224c1d386eb07da105c2bb90b107fe156461743ff87fe137c2c7898e985351e416d498faa761c1485688290e1a10fc5ba457787da0fcc44983a70dd21bac1c483870a36105c4c789cb19f651e42ac93bd185215dc70f4c29ac4630a403282da931f47241f68893074e1bac2bb8559082e30ba2bbc51b2a76156465384530f6e48cc4c78441181a1c342bb8cb6912700d444990b102260fb420b8dfd0aa630ba6fec3ed07ea04d411d931324aa37f2449c51b07da105c1f98e5b1cd6224c4e58e1f0c3a55a40238455267610a46764e1f88a6240a4e5d10d1b22) (ReplayFast.packedGroup 6 0x115c01e8851068901d601a83ed0d6201d4738911108761bfe37d870d2502278c60346fb96fa16744d446b18a62357c44886231b660e1c6cc407587da14c44488b5f13862d34382884d109e205c3e386b12b8a56f421d8075299212445be8b7509862ab2362c70b0e1a26bc2c88ba68d6321343ea870d16fd19f639385311a51179634894f10bc919b638586db0a9a2e62323c6910bc9172e5fe8be3137e237451345898ba61c9c39787208aef284c4d48cdd16ed126638587988913174c9788566890b114c8ed84ec88f7274423cc771299511cea0d835e882f167c4f843ff8a5e16ac69990e88577443485e94472276447a113c6e31b6502fe6738e21090a02fa10bc5bf0cfe168a0eac443253656720e7c589161d034628f833080631564874939c805f27346654015805e00c40e7801511ee0fb4018802f002a0fd41f981cf042e3f1c03280670552114c0ea841708f6034415c82268553144c26b8e3503f1085e018802f002a11ec06883ed07ea0fcc0e781d5082e0ae44d1845307fe0aa410b8b28857345146bd86c685530e844cd40d188f60fb41fa83f3006200bc0e7801503aa105ca7382a908a6034403380350436240c28882b90d921d9c03991c312d90ae61b388430d8a245c33c40d188a6268c0ef86b101a214641b3956c85531dec6c585130c222c2c12ec2350bae05f63b38d56802b005401a41578882353a00ac3ed07ea0fcc01881cf002a09740ea817d005e105c6c0821b042e09cc140839f20aa0584481914b0a2e1354251802513463c4c364876702ae066c68394451d3d085e1d386eb0dd20e1c1c48c6d12da1684012849f00ca34fc4cb82db1dc2524c15d41d58f6e329c2e5953b08822c4c01a870d0dfe36045e04015874a0054029d0b10069005601a81cf07da11ec01781d500ce3cbc0c883f307ea3f1c0188113074a0ae40988127074205f425b841704364154481816109aa46a437181012a26245c10b85bf002a1b243398a5f16a24ccc37d885c802b240c16b86c500a63a7c5a88479002907561d2847b03aa432c1a241d588f60fb41f98031039e044c15c802f02620e8420b8035043641544d1417d806a0aa4018802f03aa04341d3838908f6019c03283ed07e609740e7817d08a6105c24441d587da0fd41f98031055209740e7817d08a600bc20b81d508e606840ce89a31bca2b7c70387c104364b62154c1cf005e00c41f6841707e6044c1d281270262432422982a900ce11cc15c80350913086c481851d0176031c27486930182264a154c47b07e6044c0e7803107da105c22982b9134600d410dd10d1b22008c6e241cf805e00c40e7821b1b1625f210dc02f026a0fb41fa821b00e6541c0cd421b92fa00ba0eac0732a0e065a0e7c02f026a09740c0814f1315060609a855e821b3c4c4c6402f805e00c4244825d0aee0aa41f983f50302144c0868fc7007a543a086c031091209742bb81810a26362c1f683f308f600bc24c82a9082e0fd487089d5159657f4269842908b2003c006828105760e9c16d86eb0dd2265c69f810c83030fb423d802f0912097424c85770552105c1fa823b13a2368470e818112e634f40ea81cf1aca37ec021821b20a900be1548031091209742bb844d146611ec1f983f5005e362c289866b10c61bb41d382530c5a1b1c33781fe805f0fb4018848905520fd41fe802f13150976141825c8beb1ba41d34577855211ec01883fd0aee114c99d8283068915de154803108f615dc0a783fd207a0d1497b839f122115de14194bb0aed0aa678682a88aa721ac7898dd88553154c244847b00620fb420b83f307ea0aa424c85f50a2651bc88689028beb126415485f51f8e105c74f8e8f1b46359c9e58c590a92061404389c68beb126420b89a3221a034423780231b8a00d224cc7b72a76110424c42a9882e08ec15489d11b423a3470e8181163e11044da45538abe1226018847b074a122402385530aef432c3fb455389120fd42a983af96c20eba2a9c489008e0e8423d8031025a15542a98f0500d602b41b786cd0dca506a2a9c4890aaa0e9423d83451f0614b224ccde91c7a54ec6a78b6f0b3e495a244c3a50062122401c954700d512261d283f50912419c23d834489130e94018847b027641fcaa3806b068a008c23884ec88ff41fc989447b80620fb41f984739b0200d21ffc2830502114c22c842903fd0ff601e8f0521d601aa198c209046e184215cc7b705721654a9c8c0c8573340c3db42a9966638f2152c62b0ce10a6ea3c837482f304ec74141678c264b7a018c0310069018e0688472806305e40b3839f05020a0c139803107da0fcc33e905504c2105c031822682f300d44ee81668117507433640539d163a4471f8d631bf2395470d80530115059e0b38179006909765a483a6849311446244179a16205e401883f307da114c12e83a71b9a0eba0bcc03102f20fcc12e83a7027604d407e89f3068a36ec7708dca82cf00d40b3803107e60fb46f0825d074e09246c880230cf909761f983ed0dd20e1c67d80b328f238cc19882dc8493105c0898553044f3a3c74a84791d3d059e01a80af026a04b409d803107e627cc77082cd0d6e01ac6dd4031806200d2086d2db021a3c849e6889a821b10a496d8249257e097207ec1351e5e389203ac66b0ab900c60bc83ed082e0fcc1fa8dd70c46)) (q (ReplayFast.packedGroup 6 0x169460d85c917e10a6e01b8cf30702439c09382a5121633ec15182df05ba019c14d490b854e51e416e48f7806e0e0447b83a519e60fd478582a512da240e13984b919ea214247bc037070233cc1c190e7024e0a944b688a483ab1c1c38686db172a07545d248a589760a8c983825e87030e041ee803707ea4f344e884c994ba1764b25438187ba00dc6798381099209cc1d288a491cf091c5a148a584c20e0c78587770102020c47c82cd0cf6184c45286e721e61c6c86648a5a5be3d8a264ccf307ea0e0c8738127099243ccab7815f05463bcc3bb82cd01061c6c8c544c989921b8c3bb86ed00463c5a264c081010602b405c88f9059a19ec1ba867f0c261edc14b88a50de21322452c9410b0e252a3dbc3c10f6747c416d47778dc600944a186750cf61aa4180438199e60fd41c0962d26410f7601b838307ba1ddc3c2c2ab02ee188c37694cf026a375c335477787da1ddc3d9877704e600dc1ee83f507061edc45247778eee1e1446ecbc50cf9210e44b862d004a1bb42aa81608cfb19f4856477787da00dc1ee83f50706210c3bb826104e622943c148d58cd61f4c3768f4f0ec522962988db310c64be4a644863912236cc87c8f4f12211dde421803707060f741fa90e7025a04d442e88630eed228e873813502760fd41c188971a66226e15189f2912f11144a1957490c72ed442290ad10221b4c2a186330a5e433a42ed62d1b66370ca6a82a325f1210e3db87850f6709843c146358f6618d23fbceb71a1e42b43e0c6f30de231e23dbc785050200dc1ee8383044e04b487f47b39036214c2a187048f4f08ec75b8b1f19621e8e2a190ac8f0b00dc1ee838321ce04ec09687848f431b8c37694cf054620023c2c2270f0a3de438285430fd224940aa4785909a1ac43ea42279122089a1eec3f507b91e0e75b87779a1e42b4336c6f1181d17d636992de87bb00dc1c1866d07ba0aac1e08177077a084431184eb07da509c86187470ced0f761f6866d0bea0f745db9233108a42b43f186f1191e27ec63288dd14810f7633683dd006d1d463098d1287bb0f7433ed2330de2306a336c5f5006e0e0c33682ab078205dc35083bd0422188c3318d1504f519b61f685f5006e19f42e5c66d109a3de438286d1108a1f8c2e5472f8f06561233ed62d0cfa00dc34484168e5b1c1485688530db21c340f788270c962e7a2fac3ed0be91bfe27d95e08beb00dc1c185f50dfe0aac1de83c102ee3df427594270422188c3a3841b0cc6031c3d746ff8dfe17d401b858315ae0f76382884d24661f54338870d177a2e941ee87a7172917d601b83830bea0aac0bb86a11efa1c9e31194ee8e07452c26745f58bea1bfe01b83830cda21347bc87050da61b4436a884510221f8c2a681130dfe0e9a2a6c54d17c519b640b87e10faa1b643868d0f0c6a1e8c33645f5806e33cc2fa838187020f2a2fac5f50cfb00dc338884d1ef21c145df86d30daa1bcc42288110fc619f437fc2610c6a303a33ed0e7022658b42a68c448ce3205c3ea86d90e1a1c245dd8635174209843d081ee8beb00dcb168417882e3de438286d30da21bcc4228c79188a204431a87a32b21105e42687d50e1a1b4420b85c3909a1f543868b7d16ea2dfc3d58b7682b733cc1c1956f02b60a8c67886710dce049c80a4583a1e655bc15394af257644621e5c1b314ba174c32a8411214a0ce21c0c38314ba174c32a8d490e4e0ce425d920104e6507a01bc3ed07ea005401a803700ea17d438185830cfa1ac41db85c311aa3e8442d86ff07963d841c089b70c2a1cb237fcb390b22267a1c0c3cb070226a233ec0370cfa038400a467da78617d600a8035006e01d42fa83b70cfa1bee3588b668beb005401a803700ea17d437d8d9721591bee01b8015006a01d42fa90ad141e2d522fac035002a1c34358858908a632e44a88b9d087a2e3a2bbc6db0da21c342bb45c392fa04d40408083233615622c1c689002901d635086230e3a1c7c03a82ed0bbe198c20a8f21069a1d4201bc3f5006a0fb400a803708ff1a84311865d00eb3bcca6e403787da01d400a803706fe4cbc2ad437f806a1c3436886b10b260dfc20bcb7f07bb1c1425291631052098421d8f452352452c007803f0bea344a1bfcb970b0e16545d4403787da01d400a81852c5a105c2e18703006e4c0ca98837f08fe160c2ca83dd07022cda2c1cc07024a4a021eec70f0f7e2114408859517ba2f8c5f381ad223a14141ee830d221111fe5b68bc886ff2dec5c68b8106fe2dda20bc70b0e1a1b446878b99171653145d8418596be0614386818b8faa21349908704830b2e045bb8b7916ea2dfc2c18b7c80eb0fd401a83ed002a061403a86a10e921dbc2438e23154d01d61f680750d620234b0b818a811b1ac43ea884d1f423de423f808d082d061601a8075002a1d6c1f681852c2e01d4358818b9db62d9a0c2c03507da01d400a81850eb6062c29786fb0e1a211c40d8f771f42433c6a7418b83161c342add0ad0de21bd45a0418b96f612645c04185806a01d400a875b07da01d43978e710d8a2d3437d86ff0e1e10ec3b988d511ce062c08981850ab6222c335418b835a27d40ed818b010e2622397cb2b0d631c2c3868b7a80eb00d41f68075094a43fc09cc5310272532203ac3f50a62224401a83ed002a357cb1686b100ea04d487c903d25ee) (q (ReplayFast.packedGroup 6 0xdc01a80bd0196030400a86910d8e0a046c6816d07ea388c28981b10a2e452c11d885108b2086c4358de30a76576c0e381d1169905b60608647002903061d280150f921ef4a78877f0d221b1c1408d8d07ea045c481816d05d616cc8368f5d0181032e05e8037002a00d434883ed0efe0e9c1fa80cb027604b41668ef313e5032e01a869101961c7c6f185e50e3a2c5420a92c7075e224a065d067006a032c32383af11260d12065cb611b1a1a443e481170bd2179c83c8997090a1b3205ec037002a00d46c68691019602f41f681350cd61dfc1fa83a705021b1c2ae824103623c0c9f34241850236343e492f71205032e01b8015006a1a446f194e51b1a265c01440bd81964f0c05e40cb806e00d41f680150d221b1c065864703631a44289850f2b42536438e40fd8be21e3a065c2730f92032c2558dc481971ef434886c71b1a214409381170bce341205ec037002a00d434883ed017a003c00f862b059a19d477982fb0df6363408b84a90bd2265c0d880c8817b0fb400a8d8d0d2202f41d38131024e0b3437180251de63d2ca3a95b10cea1b3416d849109fa06441d58b3f1682469c59a40bd8dd21df201bc037070602f43c28037017a032c12080fd0a5e15641d282a487bb007431691ba854b14bc2ac812d02760e0c8dd8557054a10b444d862c81fb032c1ee88f3017a137c07e43ff816e13ac4b68169296d03f601b83dd017a0fd406590e707da04ec09683ff04824c4c4f980fd054e0b8c6a183752546592a1ffc53122224c9c44d88ae8483032c01b80bd07ea0f741c182412376184c362826104e60a043ac83ff0d0647fc18b83ed12222ed43e981130e1e4b7c3524759876e52e2362c0bd006e0e0c12091bb0c2614bc1db80cb07ea0f7487383ed022604ec096962d0aae10eca5c88a30f422ed432986330e1e1a963b98b7f0f761d62329cbb51e4d090601b8383019602f41ee82410ca609cc345c2810d161bb447988008d173d3c316842d0866239ca2a46538482032c01b80bd07ea0e0c87383ed027604b442e94550546210c6ac8179825a04ec0128fd302f109061ee80cb006e02f41fa83830482098413982810d06006405680b728aa396411b8169048e239c66b843b113a540432986c51e511a0e1c187a110021a0609685588ca722442c1d0ff08db345c699424187ba032c01b80bd0706439c09d812d11e61e82065c037017a0fd41c18cf307da04d41d390ff04c209ccb0b855f0ab210ec21586e70a6a19ac79588af010202dc47c867b019613ac2fc83bd048e0684a83860909fa09044b189650d0245c2120d0ff11f23ca2065c0b90ab21b9c040867b0d6643fc47c85250e3a16fc06588fd117a4d4c4aa40cba1fe23e464640bd87ba00dc1c180bd05560f040bb83bd0422188c37680cb1a1a15d433186a10d4a562a065c1770556188c9a48383077a0fec1e0821107ea33cc7be80cb09d6056c4288653210e4c8443885830cc61bbc33f86a30e8e55944838d5d1069056e1c183bd21ce0fb47f987b68197188c15586a10cc6421c23695c9264102f61f683f502b602f41ee8241019609844e98bc525be18547e14483a92218b4a3d40cb806e0f7405e8241279a056c1c190e720ce2d8431686ed28f627441a185db0ae63e1c0658ddc8687592c305816529d509061f6803719e602f41c1824121e655bc0af838109d60a8c2709087004909061ee815b1ec609041308940848300dc1ee815b017a0fd41a18f6326422f1467990e702264f1443882410842120c2c1c5971259120e34191752215090643893c51ec61abc12084530b061a0c2418eae8b07160c30b8615182d090656b8bc50faa211442d882310da1f8c3f98241129625443458bf492a321143f18c91135632142958bc29297329464a8c6b148e3b9c61e4583978a21c44229171102231a434186872b3a30d21a1c15b068602f401b858307ba09847b18941a5c24f121a1c037017a160c0ad8cf307ea0f741c190e7024e0d0c4a080ad017213ac777837510ca47c4171434385460b746a183431fe6063412f494189720094993949109223d8c5e2884510224f1443891b711ca1a0c6134241986e3204ac18c62817b02f40ad83dd13a22da49e640bd87da00dc1ee838107ea0e0c14d815b063a090405e801b003a01f405680bb0c5a0dd437685412ade327ca83909b048e242e6779530817b090401b83f507060a6c0ad890b04e60a8c8738f7d07820ef43db818f04220dd407980b50c2217c405e490b806e0f741c08cf307060a6c0128fd3210e25044738f7d07820ef499082111215250601b838307ba0e046798025210e3f4c0ad829b21ce324c209890b264224dca53490b87ae1774064806709d90e061c181271e160e9a14dc4111fcd090601b83f502b60f741e5919f2641056e1f683f5053600dc1ee838102b64f341c1824104e60a0467886290dce274406f81c7054a23dc02f429b87ea0f740ad93cd2c4e2742120c03707ba0e040ad93cd21ce0fd4833829b176e274448586e701be592c2df87d51f8621b44a09279048125064e2859917d1242ea208cfb0152030c2b9964a91ef04144a9429b806e439c1ee815b279a56d44e8415b82b60e9414d415b853609cc13088f7006e33cc1fa838107ba056c78582a519f6031caf08491176e211442d88110fe63d8c61f84bf223a) (ReplayFast.packedGroup 6 0x9841c18ac7142e09ac11c85d9068508e64e8823884d75394092956f048e0b4c0af83a5032e381c3674241a15a1b4c37892df181d08e68568bc70cd9086e1fa80c104c202fc5638a1703a22f1c7b141d1958e285c13090ad0da61bcc37892df18f1056ea6a8f4f1a19030606080bd21ce0e0c1fa80bf03a20c5c0ad82a3054e07545b0862d288223744e88343295e15cc1df41d5870633cc879815f09d652bc0f08937004a10cc2c041d1817e03045e28ad703a23d8c2cb858f18461eb462241d18182044605f85b0818302f4873811307ea02fc01b8e870182539426d962d2a8e03240058bad022204962ec94008223043413593030b36049498c410d976a218485687e70daa1bc42a640c1817a0e0c873882107ea02fc01b80c120ce2eb45b0800d007218b437685412c2211d427640c1817a0e0c87380c10782064416f40c1817a439c0938cf307060fd405f80372a8e208474382a31cb2030452e84af2a4e043406440c1aa8e505c16b80c0821b00743169266818312042428e070e3e0eec0cf40bf87da044405f80c1006e02f408681d1074a43a20e8c23905a60a9c140838304e633c437386cf043615e426f8ded0426470a086c111021a02fc1408273018202f40e88ce50d020ffc1d541d18222043405f8037017a086c01b82810706415424a84ed0a2e21aa088c3ed017e09cc14081d1022200da0e8c0bd018202fc0e8823907da075211cc28104e60e0c67883c1077a18a40b184eb10a1075601b80bf04e60a0411c81d1021a075417086cf01da4eda0eac2d9279a2d920e8c3ed017e074401b828104e604461d2898f08ae4bdc0ea410d817e0a04139810d026a272a086c10d017a02fc01b83ed050209cc0888240854b13ac0c6424189be08a41d5411185020a9c1698247074a1b3c26f8ded02ba0672086c0bd0182044405f828104e600dc08683ed026a263c22b92f7115e3712088c38321e655bc0af8345054e049c29d811107da4aea0d8c4b90871043606080bd07ea02fc1408273006e0e0c1f681b10d2a1a4c0e8823904360904152810d0782057478e88fa854b3144240424187ea0a041399161097205b44ad89028473407422d81d587aa37120e8c3ed017e00dc123821b08a613b20d8c0bd017e0a0401b80f1036208a416641b1806e02fc1f6831b0d9103c616986c8817f030401b80bd0706439c1fa81d1017e03c40d8813b025a225c0aa808100fa020c05682cd09a601ac24241b187060fd41f690e720ce056c12081d5054a419c0d880830cde07845b5803f09ad075615386770cf21b1c28b8917043605948e140f1817e074405e83ed21ce0304078813b025a0ffc44d83aa800717bc00140f1817e074405e83f507da439c06080f08363134c267803f20a903c6af18bb7279a19f205fc0bd21ce0e0c05f80f1027614bc8dd8629241d03c605e80bf03a20e0c1fa83ed21ce030401b906716c209040ad80f10362075411c82a5a3b6121211cc6e7054e419c1208239077e05940b1813f0016551c3b3423981b252bca9593da83ab19e4ae086c6836351046b686770d263e02078d067048252f4089947b0bc2184c078415b87060fd41e0900102b503c68bb8537054e05b41df909902ca523c4cb847b1aa62afc55a81d5254902fe05e90e7017e04ec0e8889b017a439c05f812d027603040e883ff0dc600dc1f68ce5004a06c46b640bf83a202f41fa83ed21ce030401b906716c209043da80bf001a00e416f82a701e2121433b86792b821b9c0b694b7213255442db40f18d8e405c24040bf817a439c1f683f503a2419c1208b61297a044c0608037027e006407f80bf01e257046b68679296e1a54a1e83fb136252bc677860b159227dc43740f1976e2b5c3638693103a062a05fc0bd21ce0e0c1fa81d1027e03fc082801907da419c12094bd018200dca3b80bf01e219dca5b83c1054e05b2078c0f10b7e19fca1e954719de1d9c56485d51dca2eaa05fc0bd21ce0fd40e8813f28ee03fc1f680c1006e02fc1e1821501b102fe05e90e707ea074409f810507da51dc5b090790b7e03fc3da906704820304153816d296e19dc33f93cd1dca02fc198861101d2120205fc2391b6e4a1c03580be83a302f4873811307060fd41f680c1006e33cc09a812703a20d1456b82a509be1b8c1d58c6d0546097c17d866b09fa37b48a5851302ba415499083c309aa1c141fd8491109a1f8434181e713be2c9c15946839156312a335c66b220e1164267466b8d9a20b482a84d689bf007422c816087571b8c6368024868b33cc1c190f32ade13ac15186e303c10a9606083ed006e02f41c190e719e604d409381d1176e2b5c152801b00460a8c31583452b820eac33a434589be19d41a2869305d5137e7168344854b030456b83ed006e02f41c190e707ea33cc09a812703a22edc12082cd0d260a9405b896d09d617e4a5b834523e21216a1e82e2854b0904166869315ae07445db82a505d60d141d5d43d05b90d16304818a85d74a8c2fc881f1b490a96349867f15ae52f45db8297054a50f467793c721590a96089881d15ae4c8439642419de63d2ca3a87b3078507468b086e3114905b695d94af0b6d032e01284ab132503063b08036817b0fb401a8037002a1a4406586c7050209cc05e8d8d018205b440083a50e3e15749f28f0320d906c6214855682db)))) (q (q (ReplayFast.packedGroup 6 0x1874315828f00760124239d3cd0e7d11be1788003074e11bcad491de88df000c1d384158512443c83792cb1e0601bc12542f180060e9c17886e70c3a18ac2ae95a90ec50bc600183a705e21054147845b8092157a20ac3a705123702178c003074e029c007801f049e05ac0e480a50cee0dcc354806f227e364c1788415042a0f5a178c66505e1059e1d386ed04c2059a22bcf4b0e3d10c66a486550d0a1a8425742f38c461a84828866308621502107c6a129be173438f82f3041d10e629890ff1122282c69944338e161c344d744198a1a134a1ffc3831a190b4e169963687fb1a446c68ded1aad0f762d383c0875717a40de93dc86eb02f43204347819217ac2098dbc868b143424d4343889e190219ed3131c5d0c5e5658316866336343158776862f27543598ad28623140c2f642fb86aa1b2216cc8e10c7d0b5e52e9527132e032428c8364855313d438e41b183620092141c67b0cea1aa48a142819186250c6e14273877e5544390426f9dc610a43ab40af8b4219dc05786a70d1909b61668ed10cf5091623784ec841f177c20a420d9dea0a5438f41d593a233f20c4c3011e96030c06386a90311065e1808f4b1e9a030c063818988ca1c92035c6ed238e4c9a01bc1c7041a083c390400387e6000a015c025126e03fc2bd4015894e1a9c33a4003802a3edc00a8f0d005600541418197168a00dc03583ed21ce011c223800303aa062210dc6e71dde23820eac12702be55bc03c82a303a9062656b93c30b61000e00a8197088e0a0c03590e7008e00ac5a2803707ea0fb41d482bd19d604fc08280ff031218fcaa383fd1bde2ca4a5b809b29c6274411d816d185a000a0c4c015050601ac8738197168a011c1fa813f01fe00ac1f68189296e509c8468ca083130054141806b21ce065c5a2804707ea04fc0829440805700540158f0c82cb4b3401f914b0136133c05a92a0805701ac01b801505060fb41c1831d032e2d1487383f5008e062401581650c7e551c46086e70136362ca8394a700fe24fc7058e4d1cea35c47178311114d059600a828300d6439c01b819707da0e0c18e802b024e111c023843b05362d1408983f502ca086c470807d015a23fc1ba8cef11b64f1c86d421b8dda15041e5917d283e00920b2c28321ce049cab782a3004a3cac64f917c8057111c14190e7008e0e0c5a283f516d604fc07f89f3077e104c0b28283168a12dc31782bd279a393473a824500560b5c8138e8904da35c2015c2831c9a18bc15e839705c63484844802b1c5d065e00a81971e19039646180e4832f0054141806b21ce065c09a80472191065e00a828300d6439c1fa8fe3002a0a0c03590e7008e00dc1f683f5089204b4461863f02ef356447041658dce254a072cd591a65030635890ac80571064015826e817f09248dd40bd9fa6477a047c4ad27da3472035c035006f27ac00ac03700d605dc3478749115200541558cf680d70fb405f80bd070600dc060806b01ca023c00d83dc811f585c1fa8383032e04ec096808f23b6086c67c8024811f065c096813b011e0fd41c181650437008c13941658706009415183bd02ca0f020cbca33032d023e1fa83831d0e539426d962d062e4a0c06489971bda134c2678fc7011e11140128851068d03961fa806b018202fc05e80e502b60e0c15490e7032e086c14089591fa64efa154cb6120ce0ebc24188f7259a00fc09f421b8706065c4ac8d72832f439c18b885082b7002c26f411186de07e2072c06b017e02f4ab782a3054e03940cb90e7024e0752072c0bd070602fc060806b2ade0a8c2418cf3006e539426d928320aa137c1538ded099d01ae01b80c1017e02f407283f500d604449898135170a163c2cd894880d700dc06080bd01ca0fd405f806b0223144c6c5897d0222086c19841119b162974a9389972c6d01ae06080bd01ca0fd405f83a9057a044411d815b055201fc005801900fa02b405b889100d605a400142a987062e1409682a905670a8ca2a42a98276338c699415b87ea0e0c0ad95b3054609cc87385590502200475c833d112a118c44f4273827604b4421411181ca030409a80bf017a439c1398cf307ea0e0c46a886300fe01f405d9507111e34b427e88bb116e27a445c40e5806e030405e80e5264243849e68231046a33cc04d82a881cb00dc06080bf01ca0444289826b04360fd4198426b87ea1a2407141d194ba1a72072c037018202fc05e838307ea33cc08881d101ca0aa410dc36f08e5039604d80e508e507466c585131d0e2974a939055099e03244a1823510d212d2088c0bd017e0444338884c82231c147bc86d50de631fc6398c4526de31e2060c0bd07060304670811082cb059406c41798c264302088c111017a03040e880bf11e623c40bc8273050220042ab843b2632269a0bcc0bd0182439c096811103a20e0c0bc945483a333cc09a85590a66204a088c1d115ae04420e8c0bd01820744297855902760e0c9b841d1817a02fc1c180c10436056c15181d10d1605e605e82a30706439c479817883a302fc1fa81d1017e02f41c180c121ce086c1fa812d10ba08e65da87a2843702f406080bf070633cc09a90e704e6235400e8812818302f410d80bf04722f140608261032e275c120419784e643ccab7815f054e091c9f58197062e075211cc3f5017e02f410d80370182) (q (ReplayFast.packedGroup 6 0x3a1c054c0a9070d120e12f880089030e242988535039201c411d838500060dcc1c38ac726260c3e7448e751ae234b41878a0081533c64686407187121b9c00a838300061a2428e952726da12040548483279a160c0388b648b07114c24a40a9890200541c486e714ba09ec3448383015215361ba8f3d0c81120600a83890a3a0e0c74380030a6a12041c3451d8d120e24001851d0a9a16061c385799ba236722a6c01507121b9c52e827b070a0e0c00185352c96053433d8ec10a9a0e1a18bc3170c1d15de00a86e714ba09ec054863e8ae71bcc5ed455b8d4201422a6c83b28a914761c48387002a1b9c52e827b015309e405444cba9ea0382054c6e70706000c68680a90569120e80e80bc87130fcc00a838909960e0c505838700060a3c024848289970e2400183871e460fcc6e8828f094f00ec02481de89374c8411d82c72a3629347088e15061a385a242c37901f9120e1c18a0b00060a3c01d95a929aa120ca2e827289070e0cb1584ec86e302c42f88371017623b2240cf1928a911b6001846c816302c4988446daab6503a1d1c23b2a3638ba1c4c01507061bb47e783888743503c1cfd44d0e3d0e2600a8383070e18ec1c495b309d90e2600195a6870f439c00a438587e60fb400a83831de608341a586e71a190dfe2e685af2bcd0d2e9f285f327f90bf64cd84ec83bf13b484081de802b0fb400a42f186e60b0a164c1270262009215bc0930996038433c41e9a59607a2102c471040a09267848494840b4c845b241e9a02e19e20d7c2fd01910626791908e81c31aa435380c8802b0fd400a408d9ed20b2200ac015000600d431186a10cba1a841a594de802b0fcc01a80152c5a023407080150d62000c0c480bf079230920c4c84510220f2424b8aa11fb22d02046c0152c5a000c0708a590e1a2114427808d03121bd48568a6d0b2a29ca0c4ca61040a3de2046c0e1002a585c04680bf8c3a53d405f906e81c3038400ac3f300290616448861b049236ca00ac015006905be54889a11511005623f83f30029023e221928080c32ce472b8b2e802b00d4047846d002a0e1c3748dcd1a26020c553837f002a0e1c04786e91a2612940c4849f0cee1aa4041838500061dfc37581e907120e841cf82f1193205bc06480610339023e01a808f08da00543758389035e4c9c0418185070e160a0d7c08f000606ba057ced72159023e01a808f08da005400182bf056d023e23680150efe000c1b98387057e062437581e90dd202bc1d181351a9a364c04740af80061574057816b242111b600a839f1691112e87b844a8297299c85641398e1a1c240f78ba0802b04e40a5846d002911ce3e4848088db044c5af9321215a1c340f78b76827300540a58473027211b424180350f921dc2241c891027604b44708db288db11b409a800306e604e409d812d006a1294241848504c23b5c3d34485800635341a591570599120e11d951b08de29ec5398a6b19623fc2236c035112211b413c90b088e711cc0a58003090911ce239814b26421bea239c14b002a04d40468015029604b409a80031fba2d6c1258b910069052e344814a856f125c26e86b116ce211c5a9858710364474536826326b9052e00a814b026a126a0a5c015074a120c00a800302962d841d782b685e3000c1b98d4d05910ade7ee84728297005400182b7029658dc58081ff28d220b434888248297000c1b98035002a04ec15b8421002a04ec0018fdd025a14740a582c10696455c33b414b9fba49546c9814a856f0bc400a94bd027604b40018373006a147401a837324aa3f7425392cb049613a4ae0878b0046335c15b8d4d1305147600186e70c56065c37181e919de353446244a79fba0dcc92a867b0cea0d2c35391451a9a092c3c58cd71305120e01a8015074a42c2237c46f0b3a16344c2446f950e16444c34015874e11bc00a848286ff000c1bf8ed70ab5121607e80348907000c2414433800610ca241c26116be125c76b9162882b40a439e81a0802b11bc1d38003002a00d420a81af9dae1bea00ac1af074e005400184852c3e05d484c8483086e440a242d0ff035f0e9c0018289006a443cb0f8805035d11be00a83a7090a11bc25385890069129e130800318ce2d7c9e18bb288df1a2401a846f09372d7c35888b2890b00d4001801518ce0e9c30e910f090a1624881448580062d7c35895f109b9120e84c85bb0b7217a49ef44818d22187402890d9090212a4059851d292912068a1930b060103f634880290d8e51a47fc80f328d603f223dc70b0e1a2aba237c5590dce1d542af867b207a0622193ca8b151e3b7c5494073ab522dc200ac00300e6005434490ff064d10ce7f490f8882b12948874327a64215dc5b342c980064bd2039c07f0036002c03e80ad016e01cc15b82371f66473443c82c910ed023e5b3870b0e1a299200ac3a7002a023c20a431b8d9a0c9c18d84d700920b3220ac03504c2105499087f6882b000c20a41af9dc638b40d791070e45023e04782f18ec200d2053c27905122d8a047c00302d6029c047803482d720146e840a79ad60232047c003014e023cad4816b05e200ec37191ef04d90bc61b9823b19ae44fc4c3843313422612047c00304f20a248878ee30fa606bc0474015806a0bc400183a71ba2187c6e68015221e1a3483742f1806a000c1d382f108de) (ReplayFast.packedGroup 6 0x9120d1cbd317c62ff43ec8c06820b00540388037070e0984082962d099227443c14105870e005401b81a300be0414a7a8b7322f9068e2da85bd02c637da082c387002a00dc02f94f51ab1017e1c18df700be21f2038c3f300e1017e02f8163038e104c1e24071806e14bc00a83832376000c1c3825300e20a3c072d599272901c601b852f002a0e0c8dd863b0ab900de1f68037074a00540388e87006e000c082906701ca0ad40b4c3f3014103961f9833d006e041483380150706039400a80370706000c7ee849b1ff20f720b2ca6d14ea260c53581a313fd041600a80711d0e00dc1c18003025a04ec08283f3112e53541398ef3082651740b28169237a10e41b8416987e600541c1813b112e3a1c00195d5056a1214298855500360dc49668ded20fa3f1c5a7416587e600541c188971b16009412c8db3014a038a082c037002a01c41c18105050205a44208165055e34cc1f98d5882d300dc00a80711d0e000c0b282b5004605a47c14165802a0e0c01b812d28a904e624186ec820b04ec096822707e6191a038c037074a0fcc00a803700e2041410683830712044c0b29321027242b436a86f321ba2f6a0b2c689006e0054106838300e204141c4838516c23c5c37683af02c90e265b086232bc6499a19ec015067a00da106c3f3041a3bcc01b94bd00060dcc6778a4d07a22622106c3f304190e1630d8b6b0c81083600a803700e2419c1c1800306e60394106849b00d20f02072c3011e96039219ec383041b29741ee40e581ca0f120eac61d16d655a2082c015006e01c483383830006041415a944d0186169c1df4105806e000c00a838303aa041407f95d483ab00541c1945480e30fcc03840e58186169a038c037027600541c1800303aa01c410680e5067a1b9c69b8015070600dc106884103aa039421c8389070a0cf42aa86e72c1a05846994389802a00dc0ea820d01ca0cf437394db1de60ffa19ec0150706155c5058b8281cb00541c18037041a210419e86e70a621d6c07282af1a190e1677a8305052a28140618b4a867b083400a8037027604b41c186ed1256188c068420d80e2075411d800306e600dc09d820d0152155c4b39313067a3a24690953d2a350836001853302d315547ee81de80e300540ea823b006e04b41c1820d00e221047e7861b0a6215541c283891006343405b824702d2335c446887b114221dc44c8d3b11050e2601b812d002a0e0c10680711f9e15546f5420da96606a4a828bd680e300dc09d812d002a0e0c0388227050101c601b812d002a0e0c00180710dda14cc106880317123432106c037002a0e0c03886ed07ce1902038c01500e200da0eac003002a0dcc01b813b025a0e0c3448a5d2c9605a42ee8fdd03aa0e24240842122722b84276824b041a0f9c42486070152112a240c389002a0e0c01b81d51082000c7ee812d14ba05a43448373297a1204373875b041a0e94b068d33015a08dc22544818276483a225ccef19ae21ea1c4c037002a0e0c0ea86891f9e0f9c30d83a50c81075600180371fba005452e812d02d21a240ea83e70a66077a178c2f103c90e16a7a88032ad1075600a838300065752085ccef05860792068c8911ab102a6001903a80e3000c540406f99de236201bc3ed07e601c41c486e7070a005401b80a504d601bc8de8f85082613dc823406f802a0e2437380371d0e0e0c00180a8806f01c41c48385002a0e0c0018373006e01bc08581d52642112ca48853f070e1204068807f2132070c20983c50f3e1692068d32101a112061c38003002a0e24373810b0706010469b444b80060e24038803700de042c2c081d586e61b9c299855f089a259c9898b2507463a2469090132a79042e1c48071006e0e1c240806f006e0e141c486e700e2536c2258003002a0e1c14495a713a208ec1c18bb50aee043c08581d50b0634b404d914b016a44e46ef4583a76a25da2bbc38507121b9c038806f29b6112c00a838705120e0c2a080bd091e1c0c26a807080df00dc037851c890345f44a340d184760c3a037c015006e08ec001837307120e141c185310a6a157c0e48967262656cc1879005049500de03883890dce0e1400a868914ba592c2ee806f29b628c4a698577071201c400a868914ba592c2ee83850dce01bca6d8a3129a6160c13d803700060dcc1c185330abe11344b3913904962c946dc86070a1a404c24080d08b07112c2bbc4190a9b006400e85408833143420c883f0c2101be3448389000601bc2bb858080df005452e80712c9617741c1936d07121b9c13d8689006e000c1c2855f089a01bc1258db91e06181c33d8ec10822106447980d080e30fcc03880030a9a160c99083871ba2548c2d2d5a70e7d160e2a680710712000c34485808a9b00541c480710dce439c1c180031a1a116c809448199de4f22050c6970f2622a2038c38900e200541c382890dce0e0c841863c80e30e24acd80a10a6214d40e48533002a01c411d86e70006439c40180ad016e3ecc13d931301a334b467e887680e30e24373868901a212049e68385071201c4a6e80150dce297413d8689176a14941c18d0d048e592c0bf85bf10b642b43f986f30d5a27242d24481802a0e0c2a640d180e22aa4ae483890a6614d41c38803015a0342038c3f300e2120428ed32119861e8a240c01507121b9c1c180030902))) (q (ReplayFast.packedGroup 6 0x2f48438df30d5601c406440d7817615342f8846d0e3902fe2b990ac810b0fcc0358ef300060dcc0378037008e005487381350706565c093806b2b920ac477c892f019202f489c807199061252035c015070600dc023959721ce04d409383f300060dcc08983bd078206440c782f3176a01ac6a6842502961b5437990dd14fd01ae208830506e6182c38d80711e3d011e00a8383006e000c02396172ade057c4ec8f2522ba575400d90e70a6e0fcc08983731a6a01ac4858fc71f2a426a035c3731c9a3a2473a82cb061a29544fe8a4b149e021452940478006011c05f8105008e00541c1803721ce04d41f981690d1201aca4880d71336077c7e3818680d7005401b804702d21a2400183f306e60414873813507063be40a3915d297a33bc03584370dda149421181c880d7041401b801521ce0e0c09a8821008e05a434481272b2e000c8ae82cd281e4284035825909da149433d806903920534a2241c980060fcc1b98113297a33bc20b85c3142e3de486e8acc82d3439c09a800302d2517438f940f0eba3e0a0b4c38300061364aea875d289904160238015070600dc77c8003020a20ec13c8f1905121364a0780b9018e0564392880311c2119429e86ec820b005401b80470006439cacb8127016a18fa06bc0b9055a0b2205ac25911c202e415a4047806e011c05a83a5000600541c183c1032204d40b883a905820fcc1b9810502d210947268e891cc2348406b833282d306441eb904b05f904160408070816b00541c180370782011c0c88135077a10440b883a900060e5c1f98373016a1a240829143227e10943c64105816a00dc0238131002a08a410d863e816b005401b83830782011c0c88131026a08a405a82790162396427640b58006005401b83f306e60e0c1e08047032204c409a83bd082208a41ba86e711c24ff40384047802a000c87383f3008e02d46e881050d1205a4024820482d311641024105800600dc00a83f321ce02d46e880470452150425380a8816b011c00a80370706000c1f9837321ce0ef420891431df208a40e182790512017c05a83cb01ea040647084ba81eb01f4a83893f061d02d600a8383006e08a487382790512396402380b1016903969908238816b439c144827900060a444708161007f02ec056803e816318ec05e405fa9ea1dda023c01507e6439c1c18003008e36ccaf7863b21f1011e00a90e708b6000c0238015006e0e0c87383f306e60ef4208914304c23be411481c300be01cc05a871d0162026c11e80e4816b005401b800307063be41de841121ce0fcc023805f00e60dcc8a182610452070c35980b51bca026c072c55f061e10ec5da86530c7205bc4b48d25058a138a039ca3f0036157c7f483d7082a0d1202fc037002a439c0238003147e094c00d83f3070605ac1b983bd0822450c77c8229038601cc070867b04da07a438d89570abe1054263824b0ac23b6c18740478006005401b838321ce0fcc0b582291c9609e41448055015a02ec72c803f8a3e01b4125403787da017c01b8039800605a201bc3f3006e58b40e48101000600541b9805f020a0ac401b8a3d041a08ec0728039007e011c00580f5068d011e0e480e5007e00dc00a838300be4e1c0828ef329ba011c966820d0a35039600a803700be04140e480e51d9e04fc32b8c2c81cb000c00a8373020a3bcc0e4805f055e00dc1c193871a660394037c07d00dd07261f980372c5a07941c381050006075480980412b523bcc0eb81c90476000c1b989d1061d0796082805f006e0bb483a85d90cb251742bf41d583ae0054082805f006e0e0c7e785370a7607241c38247110e079405b80ad046e01f40ea41e5816e02b411b907528ba473444541d780be00dc1c383f301c904161f9805f020a028600180a0820b083401b805f020a03944e8820d020a000c1b995a7227e0e8a0eac9d11a5a22c2072c0150706000c528852f015204ec072410587e6017c00180a103aa0e1c001820d020907561f98015006e017c1c191bb0c4e14bc24393870006334c1c3813b1a6602b4a3f810b9f6601c2079cd5303c901c603e810a80bf000c02f8071017f093441d940f0e3d01c6038805f00060e1c83383a080e3000c02f8037002a0e0c8dd852f04b211b41cf405f80be0e9402f80f316c202fc038803703aa2eb401c804729ca09120eac0f300be005401b83830782058c09f80470c8503ce1f980f3017e00dc297962d076e017c08980030aae10ec5da81d507a2270498c89bc83ab546c38787731d8a075c4ff417799de2932079c015006e02fcb16805f027604b41c191bb168a05da05fc015006e01c4a728e8709b6363434880c9005203cc363407187e6017c1d2800300e200dc05f81d506e635345d141d586e6314c1d1410586e63f744e882c3074502fe2ec8c6f062d01c601b962d002a00dc02f83830fd201c408284c913a202fa082c00306e604b409d8155010201f40568cef1f660bc205fc5cb002901c601b80bf03a9017e1f98071006e04141c382612c5a017c1068227176a090449e8819133909065da8240844f005401b80032b52136c74385e51b1a1a446f6831a841b0054264803680bf00dc00a810509b658b40e3838700e2000c144805f015a34c411b8fb3041a01f411389d11a59089e45a88bf121222ea106d4f5003a53941c1826b2106) (q (ReplayFast.packedGroup 6 0x1c041e285750355072687493930a5e28b44a9813c832f0b8c864803d0c85061e0af819d294e00f4a1a41859be218fa0b7c29b1925034e0af80d282d71bbc6f34169975e2f045ca8edd177104ee09d8f670b3626620b3c70b0e1a2cc2072c8530e6621343e380e482971a4402841478faa48cc3848c3a8277166c58d40279fee009a086c2f7066a1d5c35184ac821708b411a876681d35474074819a820b129466495e10d6e13bc0fc40fd8a9648cc5f440f59ede1f52072c82f2b4a124433f90d8806f0fcc1fa91c9006d0346157960d07824fdc058c15d218500de1f68015008e00dc058863e806f00dc4eb90b1014a1bbc00a85b08163188430f800321ce565c09382c9016a0a9201bc037228204ec0969569168a190447083ed01a100de1f68037008e186c5a2838305de439a01bc047089202c43838b23168a000c85890e7025a230c01b80e507a226e44d989c1161226fa072c0031b261c1c3d140b1808e2c8c052c0150006029453e403788a211244f080b728fe00da052c01507a22712050c59723c10236a7a8034808f011c00a808d00064d64b0b809f962600fa046c00300f5011e02380150006137403d803f00e7161c9194047811a011c37581350ab101c6790809e80d749247a0404780d6011c1d3406b874e04d4046405f9e1e13e2023c113002a000c26e807b1f1200fe53683c9166d00ee542826315a100e61168a07042657aa01bc081015a02e405d91c1021500561fa83ed007e00e400a40298a2e35ca00ac003002a00dc01f80292c2e55bc4ec8f250706057caea90e70036457412c80a50a6e34d4089932f021900a61f9803f01420fcc0358047000600a402f86892bde09849908eb700e100a600a8037007e017c023800300d656a41c18e8700e600a41d2803b1eb20682038cbbb0f4501ae00a8383007e017cb08936d1d0e00dc77c80030162470403580708163005401b8383007e017c873961126da0f040c880b080e71a4419881170cea16bc376405f808e00fc00a80370706000c02f95a91ba201cc072854101fa0622072c037007e011c02f8073002a0e0c0018e871df204d41b8855f0e3a41f4024828f003603947c595550d9d03962af8049051e006c0d08f5911921b3a039c0031ba256a400a8e8707063be431b86470312150478a8135001601ca02fc047002a00fc7438383006e3be400190e702d20f040c8805f06e241f49b680b189da01ae00a8383006e011c87381351335017e09a80151d0e0e0c77c891b133600740ef4047802a00dc01f8e870706000c0238f19077a08a4035805f074a005401b8383051209e40809507000651fc041803f01623be40e18e87228603940b0833903421c6c10e40e584f200541c1800301ea244202fc06b002a0e0c01f804704f20a2401b80031d0e3c64114805f0162039207ad47f01e902c613c8289000604d42ac8801015a541c82b81a080d7011c1d28015070600fc0238279051200dc0018e871e3208a472c8ef900d6246c34480ad0162415c27640f3887a3d5206bc6f312c101ae00a8037008e000c01f8e871e3218bc1cb8f150ab202b4a3f90570dce1b2489f867f11a2234c18a88ce808f00fc00a80371d0e000c023806b0a160ad2042c7e1135901ae00a90e7024e04d4acb838300060f040c8808508e60c7403588e104be12ea042c0150706000c1ba88e10c42065c035c07d28fe24fc16380f2808f005401b90e7026a565c01f8637219100fe1f98037008e00fc00a956f02be0abc001806b010a56341474085802a0e0c0238037007e55bc001815f00aa0abc9c390e72b2e0b24056950724f501ae00a8383008e00dc01f956f02be01547e791c9048e221ca83909a80ab0bb42ec8d60807f0fcc03580370006035c123803f202604c4024819d09da5174850871e807f01ac06b82471de6005402382af006e00fc02a843107063f3c1448d9b0ab6149447f9507010a068206bc015006e011c035803f00aa000c1b9843104c20e0c1e08fb101ae051c0c8913f0209051e001806b01ae374400a8383006e3be411481c3008e3ec41de8f3b007e01541b9843104c203d4082913f20e64162082ca67084a42b42fa816e81af00541c18047007e41cc7e740858226035a02ac003026a57bc0c290f8807f0fcc03583a500d602141238047002a00dc1c18003028e556c32c803f0af202140238015070600dc0358247028e556c32c803f0702041201fc0030a6a14cc01f845b2a9900fe00188030512015401f41478e3e51740ce4085810a0e940354085802a00dc114806b008e0e0c0018085020a37442a08147001602a20a3c0150706011c01b8229010a000c03581051ba215047d88bb506e6416489f814702ce05ba0a3c0470006005401b806b070608a404281051ba21504505891120b2572489c84ec820b186c058863c810b01ac0238003010a006c0058a3f0c363bda042c003002a00dc1c1806b02d6011c1148b250dce189c488855c80df01546ac406b808e005401b800321ce565c09383f306e601ac04282af1de601bc68840d7927e437485686f31271021600a803708620fcc8738127026a565c1c18003077a0f040c8808501ae01f449f82d11aa6231206bc383125e247c12f84b8810b0a541bf834a80d700541c18037008e565c8738135024e3be403582af0562021406b892f0592) (ReplayFast.packedGroup 6 0x4e241db83970743163c1b841878006350485487070faa218441b87db0742374c01a8623087e061a1d0c7070f590e7e00190a900d64c221cbcaf1078e2ce21cacb2d08ee4752045c003215200d404593890f7a363445493851ba60e2638587ac8117000c8548a9f006a1c1c1c4862328ce1a3c32e88eb1b6a544c248954707c213f448b808b2612110c7c8408b845a2b3c0458a068713000c6e987070f5a42a21c3c59b06e10e1621f8f288703099c75b437f888603d21b8c43f10521c1436892a4869f19fc393434b888209021a3c59924650d1635082ec867b40f41ca43398e0a42b4426870b0e1a343c8d58b98866703b428f4331a4d6215a197c5591ab658242ab4317802a563a179c62705e50c3e0108e96861b000c4ec430780063c920eac62703a90c1629985aa85fb0ed44af42f58e1a20f2054c0a9206d00ce30e8032834f1c2c0d342f387223eba178c4bd0acd07de1f4873b0e6101de0fb807685b3031c20142cd8de64c5a165c6a10e3d0b162cd8a4485830e2c9718fce8483165c9a64239912214c48888f6d1c81014e8e4805280d7165c21e80f480a701ac1fb805282d34ab457d405380a600dc160806b28964114a5d86432196112443a4053858201ac097855f058201ac7b3805300b63b6a029c2c100d63d9c2a18053029b0fc4163405388760b140a682c100d63d9c02983f100b605a4097880508a253d442f861d05361bb411c82a3048105a62a1870510a61f340b442c5858201ac7b38037216248a4384805b04e50536160806b1ece150c029805b002e0fc476d814d058d0b063218037216210ec035805305820fc49978ec3215a1bc407a8be285830b049e182c304620b12163cec321590b061f88ec308760b0411887a3058b4cec0af909b033600f47af801d1cd10b0e2cb8e30858303d4718426f88220a9c9fd4239877a3be411c91e30d4e03841178d00829b1874743814b0d22568433a871d08160534aa441b38caa06cc43484112139096e02c8c00830f25749b481078cfe4a32035c053006e01ac0c3944b208a0b0c7dc825b0582078c378812304de041c7618798858700dc0c39045289601ac029825f0a86269412d82c1095e048a160d5690c3a1144224885f0f4214d4376425b806e061c029806b04be26942a190b104d5061e0358053030e42c412d81e50a860404761845c82030e2c205950120620efc080928884b707942a18edb04d505a685692330e1a05a20c3c18700d6014c01b825f2162096c14acab10a860a5442387330b1e2fcc5fa8bf116ae2f2a14acab1215909b653b83cd15f1096e858818700a6096c52e84af0521096e0c390b1006e014c035825f052a096c383870904d9096e423873304b64f4214ac053006e42c4035825f0a8609ae85692330e12307a0f4d233256d061e035805303ca150c1358edb030e42c40f4812284e750bc4d0895e830f01ac02981e504d63b6c858818700a601ac448810084d7014c03581e5006e09ac8588ab104e60a52152c8e3079a233214ac2950f4509ce07b83f884d7014c1c5826b1df2331a135c03700a601ac0f2864304d6114422490b117fe38340318543215a0a548658e6324ea020405c80bb04e617e435c86671586158c48a42958b1e50ba135d0b1112209aa083c40b071636cc21b8107296d04061c5810085230e2c205871f1d82324c0ac834f065d0a062318d6884e7163c4a641018a624b24948810108a24442137d62d0bc60be487791c7253d09b62c78c8684d7114416c81c10f39097e8ad81c884b7163c5fa8bf10c062f2a0a3c2a32bb101ae0298037216201ac0a393c30a8642b404284af17fd09665c3922884a74f8c57e4147a16201ac2a193c3215a4ecc07a8c39028d03d607a884d0e0a1b4499b40f58fc203d2035c00700d5068e33f929e81fb57a457f406b81fa01ac9e6803700d638c485881a281fb01ac85880371c6203f44e881a383461c2450481ee834742b46ba86f112f503f603580371c62165c0358037216203f49198b7327e903f6035803700a603f4a2590451d464fd438389d1246103f603590b1006e014c07e8bff289638c48229547032e4fd42cb9230832f074417640fd8b9e57ec8494085a15a1c14384884d15f61f845148b17135901ae03590b1006e014c07e8197265e068cae98543215a1c143848cb3109a2bec1cd808483472ffc85686f10346305a0cbc4af032e09165ff85431165065e64f85d922624a3a07ec06b2162065c07e851c843b330c85640fd80a600dc26d815f29ca03f44af942d245208743848641087627e20cbd0b100d6014c01b8a5d095e549c09280fd044e061e2a1812397fe42b207ed0c9032e002c4cb406b8c8600dc07c805301fa061c985806b219200f416f8123033901ae21d806a830f034c31f41478e0a21348568147087a4eca07ec0fd0c8502d637483bd043a056405a40fd9e7a4cec01b80f90876014c07e815f10ca061a035d3c300d5090630e94f5060212ec1374239a072053433a4237879a2a6a113d42d0b0e50ba07ed3c315ae1c1442687e101fa1b6c856406ba85a50bc03592b6843b1b9c755421b8a5e11244a9820d88a211244f04205a7ee155a0f4d4cb21fe444421488c283cb14bca4d94a9288e11242ab41dfa5520eca0ebc2f51b5907561c6960c83570a547a48307060a3bd4669825b018e))))) (q (q (q (ReplayFast.packedGroup 6 0x48d454f8035158e2a6c03ac08707c25724165834500ea17f420784b087c309846e9861519564b7a1c2d03d1fad0c5e383803b04c20e1201dc05300760c5c5e8434f9f122a0a18bc05300760d3c0018317092e0f7600a8c150e0e1f544268bef24663f147b18b2313790d3e18b803b00a60f741a78a2517de2bdc60286f30b1a268491987050e161c343848c15109a21545fd8b7f18221f1c3f0880f081656847ea83ef18262f8455f92070a62397c26143dd869e0c5c029803b079b2fbc37983c5182a0f34856870b0e1a2fec4058b7e879b163c5f743c582a62fba1dac70719d10d3e029803b273d0c5e1a78003062e00ec02983b51646125a1dac05300760d3c1d7c003074329d41e889bc87130a8c7be434f80a600ec18b834f08424e7a1a7c0530076570a18bc0530076023e0358be0808f001c1fc403b811e011c01d8003069e2c8c8738113002a0c5c5e58bd91f122f2218bc08f008e00ec18b434fa6b629aa18bc015062e2f3c9628bd8862f0e0c029831719c20ed4052408f8076023c1a78edb15da2f2c3798705109a3adcae28267231e2dd21a7c047007655141a7949b011e0e242f185bf1ffa286c5e78bcd0b361c2c85686d50de228445e994cd16e90e26aa289051ffa249c8ad434f8076023c9978bc9065f110407a408f8076023c197868917962f34379858f06771c2c856432f8076023c5e58bd902a7163c91940ab97920d2c5e5408f807655140238053084200ec04785971791023e01d80472a8a057c4f38ffd011e1764947857b22623bac092408f94362f245768bd9179a048402fc153235d00ee02f8047011e02ac001801516460fcc197932106fe48cc01d8eb6865f565c1f68015000643ccab7942706a24fac036909a8157017c055831d9db60dc2055c0ab011e017c023831d070e303448e919f17f21c2c3d68971180d0c7699783708157017c91980ab1db505e657a89a115e102ae023808f00be05e4a4d85bf10ae0fec9fd80ab070e257a055d4a908be1c1c3ea8823052e02ac1558387180d05e602f9642811f017c023831d00060e0c05287072466211440889d102f211bc1e8808f13750c7602f8387041d0bb617690ac841f4b5457a408f934226da02fc053008e023c18e8b230842108c023805f011e0c740298421065e083c19d94cd2b921ac46a88845074257b44088a1f17d62de42df91b10dbe28421a4c411054e1c7c1a482da86770e845f5838917e10cbe1d08bf6863b023c02f80a527ea0edc4d2837085db1c2c08c408f811e0c7402f804705da005418b8be910e20dfa176c06b2859023e18e805f011e011a0b5ca5d01c21c7438f85dd1b3d023e04793c306e1023e0af8c5f011e05ac77590cd087e176498c8c1e82d7279c19d843f02d5023e4f3833b065e023c17683451262249a19dc70b0d621ffc60142ed98362494176432f97d22434176ca5d01c20bb218ec05f014a01ac71841659c0a25ca02fc04700be0e0c0b28707108a20440bc9233164626920bcd07f02f246ea0b2c04700be439c383884510220d3c0b29597024e0c5c38388450fc6204491990e702260fcc1f6838300060cec18e81d5075e344425f83c5065e2adca6b8be4878b29e4a768a6c875f24542c3890c82cb000c0b283d1138253b44da416580a629e430b8164869f017c02383f307da439c1c18711076a565c093834f0c46375c39a80d1004a10d4440434f808e017c1da831707e6000c19dc707108a204420a8ab714da3f645f14317a1e60c5c1a8956e865f110c2a8416ba6324a0460b405f8e0e2114408804702d6017c029832f08420e849948bf2865f1c1c4228811265205a20b5c04700be1c1c422881102d60cec197923307160f341f4838b21be0fec42b85bf219a14e494790810c110ceea1694ed24510cbe023805f0e0e2114408816b24661c4419782ab079a1bac1ee93c2865f011c02f8707108a20440b592330e224f0c0af83e118be1bac6bc80df294e16fc2eb83ff2ad905ae71894ed02d1017e02f944b0676011c029842480bf011c19d805f065e0d3c383805305562b6c21083fb02d50d3e12f84168677100c023805f07de0e2c0239233075e0ed41e683c482d70d3c0b5405f80be011c029833b289610962108423874250ba19dc70710b61fcc38787bf0ee6211440887d510da011c02f86ef0bf6014c197817108f2108421f83a123623ca45788b79143e244c4878beb0dbe0e6c0d68a1113ea42bc6e381db0b5a080419d80ce8843109ca5444178e0e1eb41d08bf0865f011c02984170c460aaca6786eb065d105e38387ad03c5017e201804724661c441da805f1bae249c9e1405f876a1c441f489e702be0f8462f86eb0dd2037ca53896d00bd105638388450fc6023c7e54403a45e50b21ffc857054e1db21f0c15f1efa437c1f083510546027447b94af27d615fc0cf80650ed10fa69e1923287c3057c7be90df03360d449f543dd81be249c08e93fa878b1c1c1e28ab7011e2b021e6c2ab1efa4f0a1e2c707108a3d441e68267078a2a7496f43cd95de023c57c43c58e0e0484a748be2876b275c91943af8e0e21144088a1d140628042219192873f1a841558726811729743488d8d0115083e2988f071a51022e74387650e390026004820e808f022c02392348117000c854808b030f0e1c433408b8116000c1cf90a9030e) (ReplayFast.packedGroup 6 0x11be13083e112be50bc2c68eb68433135424f821888db3ff4382961310990f8628e83f707c10fa6382884d102e44742be8bd287c33b6c2a183e1071a0a8c138817307820b7c799855f1b62393421d839b29f22bea1f0c3e90076012c1f0407380e61e6c14d8ef90191012e032804a88cb20ec1e0445d88de0f442cd89ba88971bbc97d411d869650b206ac3c1077a198c0ae80d481bf0aac0af93fb22263bac2bd80df0bb20474493444381860574aac83c08873375c3a38726886f4fd44d29232886b000c1078435258a4fd221ac9a5299a0e7c761927d13424b0a213c9a506e25512212d3c319122134916826a82db4f0c644884d01862e6c0ae83c3240605b4211c1db0fa9108615583452b9228c416dc50d01922ba40498364837b144c1b581bd08460fbc06c83c302b2108416d819321c1108e06180c50d7110860a8832b19fe134a20cc15d1c1106f60de869302160bae1758b0c881f00ec1308403a7863ada179c305055608a46c181510806105c207838b05e63614376440f88364fac0ae840e882f031c1aa9246882b106ca578a06881f0aac1e0819f081b019442f440385563f949fb838d1aed10061f7917d1db608a40d683ff83b608867f58c8880af0aac1a2839f00ae10c4ae48a31060a12d420c8161087624a44f2891480af5334001839f1d86015c0bc41ad8a6252447b689ef15d5015e76d94cd1d86211c75b90ad103606b436980570c6506b676182bd108e048c39986d50de62fb45f98bf5143e243c5bc8beb0a0e49f427f81ad142244240fa82211f3242ba102c2ab0c5e0ffc20080b701720fbc0a7841b0409100601d827d04e2098415582290c5e0544400855725d210ec23c81f687ff00ec13092e11d6e163c1cf8bf287d3098476d8eb68097025c099844d00950f864008d8687b7200401286e5088a388c251914514b50de634891652b421c7410a8dec868b104c6d2433b99ca0c7c2ac85570252518c0a7899286533b6c17fc03b05eb098475b42d588362192159cbe3098a2f6a154d0ad1d6e0e6c0f74269988e340a12ec40b206108ae00f838d056507de79481db8e0e1c2c60141bb81de0b520bec22b046607b42698083093e05f20d7c1bb1b99061e37386e3037243920b3c6ff0ce904e66e6876f29ba14bc8ac813710e903ee2988a3b094a04dc87281b90dc61682073c24b0e7e40145ac40afa8fa0bc204fc30510e901ce29885e718ad018649d82a8801301cc03d8015015e219c2cd807300f60054057886700c21bd43828855101e213407d803500121f54b07870b08764e14298826880c3002407d807300f602bc04f83ef002a219c01a8047072e1bcc382884d0fea0184298837921ae35042df8f42813f01cc03d8015001202bc4338aa1013e059c6a080fb153e00d475b826104ce237c09c839715ca2684382960f0e16214c21d80e6827314bc8748f7f1ab60a7c17f83911f0604e20b3c015246a00d46c688a903ee0d149c2870b16cd027e039807b002a03ec0578867153e002401a809f02ce1e644d08dd3072e375ca6e852f22b23dfa073d3850e66039a07dc07300f600541979308815f01cc03d8015001202bc07d83b704b903ee00a80352612461c2c38d35072d02be039807b002a002401a8589270a1c2c05783b7276a0e5a057c009006a01cc03d8589002a4e148c38d35072e1bcc19d407b80f6000c9c4409f8012164c25281872bce206c5af921a80e701cc0ed800301f60fb404f83c91f520bd4538409f80e6076c1f6800326b203ec3778707013e06bcb0b80ae835f00fc0d78595167906be8d7884d0fea2cec59781af1679027e0ed800326b2027c0019617026a319a18bc7072159076e0399385153e002401a87072466076c1e38a0311c6165c9848305107a2b9c12e90e927260c5a0edd23303b609762c7839683b7002401a8a9f03b6097418290e927262b8c58e8317853e0e4c8dd425d9c6e48ca100c51321c22c2c104825c83b701cc9c28707141a2cbc2958047072d033e38388610ff61c3c3df87730faa21b40d68a1113ea0f6c2d681db0402100406741af835a45ea039c0090c5e01cc01a83e100060ca454f88910a620fbc87281af062e0704099914b0e810f861f6923486531bbc383800326120ca4ad688668653000c98480350dde1c1c00490fd1a4e0e5a039c009006a1294a6580350dde1c1c0048073000600fc856858709ba43f429b9539231a435a039c0350dde1c1c00493092b5a219c87e8073072d085e419821703cd06be519853121f2566438940e7894a3d148d4816109fa039c35f867f0b463bb433c85e7035d018659d8061141906f66c58513094a3d14269804301260ca419186cd25d6264c0de8766868b1a44ad094e51bc610341fe41f79b1a1a441bc8cc90dce07dcad043178a621d2c7a241878a621294abc93270876007c3a88632820f1f546bf810304ce11ea03ad4a3020e4682004c0750012000c0c0ce2b1669028622080a080eb002400a8003007609849ac807b0e0e3ca421d8443030200fa004d0a9030e0d141e38317271200d401d826100ea00246e9861525be1c341f78b2e80eb49041a2803b078e0c5c58e9389246a2a7c01a8ac700ea2a821a2c187062e238c91a9389006a00ec130834504fa09c40048dd30c2a4b7c385870d270a12245734345a4820c5c01d938911c6)) (q (ReplayFast.packedGroup 6 0x25e018804f0156016ca17858f0de61c1442688170c5e0a3409781910c723bc421d922921f206ac88e809704d906ae2f782fd1c9d064631782648157016c76d8eb70156013c02d812f032210ec31890f9034e2bd45788af303562bf20d3c26707322b0455c8abd034e2aea055c04f00620bd405541ab8a0e27a20c8c031009e098405585430e0a213440b8d4f1582099c57c40ab825e28cc0c882ab089a08a4480892f10be07547f283c102ba02ac1f881aa815707541a68147073e106a018c03127860dc405541c58dbe099c1cd854f156d00c6027862f0062000c5918135034b3fa42af4031809e00c402d83f9007618bc1c285570abe444429989ef24ea09341279203031e184430581a5195a4eea0d2c05b0c5e013c01d83852222157c13083f9034a071489a83fb0816076c1988c32834b013c02d83f9071618bc01d828d04c20aac1e094cd1a3249d40ed8f290876157c0c78f748063013c3178031002a2c8c1f6813504c210cc0b9cbb7191900c60188173065106769ab871e82e7150c76d804f025e0fc40b94031833a3b6c17a803b025e0aac018419d92be0e1c7fe4191825e157a0b9c705109a041c87c843b2c1d05b600a844a809f0fcc0274027859e009a08fc55f1c8e1e7a08ec297272103a60af8f7d240635e4a53944708ce55b2027c007009d031603c80c4809f013ca25862f023a0aac4d280e91c621104756852d04fa496c80186250cbd03a6027944b023a0aac26680e90a5a0b7c6d789f281d3013ca25811d084e03a4822843714ba5724518876b06561434574888f0e521d4c434411d81d2013c0f18615134a0474027904528960dacb1b86cf0d92551428c81d1087e4bfc9fa411d809e26940f186150a8603a4822944b06c23de431a884d10a6098440b88270e66047c6a781f108760e5456e954527ea05a452e816b0a1a4af2074c04f2896028c07482ab023a0d841fb8434823b4114a25836b115233dc16e93f502d209843778ef081d3013c051820f03c63de442687e1023a38c492580e8823b083c0f180a31ef2213440b86152362551418284711d72118c074c3f704764b0c71740a38b36083a02bc0e90339013e0038057285e0a9402780a3023a053e1828d83164a0abc6c440a38b1e1bcc7fe857d04c20fdc01d409789e22b8202bc007009e0aac02b836b1aa21b2434d8097003a02dc1f78191047d025e027805706d60aac1148cf705ba098413e82e11aa2025c364869b0d9e144403380c902ba2e6c20a83c2812f3b6c644884d1096205c63a8d7d17e630244948c1f034a3c7a02bc04f055608a415e81710c5e015c0af80df1f2e4fec7be81fb014611ac04b807f0102002c03e8083015a375c290942b293605cc26889050f22122c72e8e6d205a380204bc1510431015e1fb8097009e0aac317814f05ee015c0ad842102da10e42124057829e0aac02b830505e608fc05b80b907de064620d818c829f0814207409787ee013c15582290c8a0c2c1d48edb012e0bd473082bd05be39340328243028a0a746d887890f023e8a04bc329009e0aac02b8400809f001c027826d285e025c15c858f26c1013e1fb804f012e0dacb1b803b04c2100c027809706d658dc01d827d04e21b3c28886c90c5e0fbc23c833b029e1ae4a2480b929c60a9c5b181910785053e3178f15120a053c48a858f087e3ab204bc3f7012d0766153836305c1025e2a181d9285e163c382884d0fc209cc1368463012e0c14aff4273807609841f441d98a8605c418582bd04e612dc0ec807d01060584269843b09fa24542c78d710e0a009c8a841d984e6150c0ec93c305b6322442988270e660accb07863108822fa45f1839517cd0ace2a1894517d20acc5f342db809e09cc52e82ef023e0b6c2ee83d685df098417742f78a2a024c1b4836485df09cc20181d983b2012e13e804a83b3013c14a830508e2398c42f82a304e2076416e82df0d5e0d5c15b843b05de163c4f2913d182d0bbe5f991b7102e20dc5fa8aa50d810ade2ab8e530abd0a561828a5d07ae177416d829b023e09f442f42738c5e00ec138827d052a09cc00e80ad0176053c23a851f09290a5601d82610a864f0c3c888ac84e7013c4008b631cc6155c09488af085a00ec177838b052a0c7c33d404f800e013a10ccf7d081a0b7a105c4d11209047e1538858818b106ca5780c5023d05ce8018459085643d2027c3f7009e0fbc2a181731a62062c0b9804f054a0dac36784fd1122247448a89e9123105ce0278edb22fa0bfa027c3f707c2013c4af942f0b1a150c066c705109a1f8404bd24b2859013e1f0895f285e16342a1870505fe013c42587eb18ea025c914870904e5025e04b8e872b421de42098dec809f0fdc2a183e112be50bc2c68705109a1f8412c804f285a446c75b839b2b8a0fbc573404f8a860f844af942f0b1a11b4382884b0fd631d40278097a56e0df438c85c50cfe0fec19a8e23248627bcacc802502b252dc714404f87c2150c4af942f0b1a11b4382884d0fea11bc04b84452772113442f8ef904320adc196804f004a0334114404f8c5605cc027820b049508668ae82f701c308a4012409787de55e407080970d621802070c0e1012640a41bb840517a9038610c84d6812f025c1c682f7066a3be4196809301c1025e193809707b604a43e94327819a13546a68491064d) (q (ReplayFast.packedGroup 6 0x13c4c48889110a260c1318139027a26d41f689a924663ca496f85490a8a184c370947b019e26e209ecc5520fd04e60528153136d04ae018809f014a1c1c001804f02561f5442691af027227444c489830a5e098c96f8613288104e61e8859d14e504ae018809f014a1c1c001845d2461046e1fa809e81ff102c3ee40ab8a32406a04fc031289602ac04f80ff1c62275c19740ffa72643a409e838f02c60f0415581c8813f00c4055963b013e03fc71893cd04d22654578811b03de073a07fc9a5009e0f3ca25862f1d6e0e04919826115e24fd401d86f305da14c42e88a5d057e202c2c4865525723d4c84c86972c160f02071c3c101fe5152055c09f0062013c1e78139015638c407185991a6a26549fa82670e0e211496f8f291ea21b842a4839c81c700c407180ab8272013c01883cf013e0edc83f93f508761c1c055882b0b3e2652055c031013e04e41db93f50dde41fc21d90e902564e4c297804f079e46bc055884d02aa1b94011838b1ca2041a09cc031134a013c1e78381132a2bc47e2884d2b8a028e1f88ae6813f00c404f80a3041e166c02783cf2c760e049198eb7132a4fd4130821f0076051c08c82ed0e161bc48ca927d0271051e2f182f90b2612440b4921911ca0b9c33f929f15cd04e60f185bf237a0d82051c031014638c44e8832e814700c4107859b0062028c08c870b013e14bc02783cf289648cc9fa8381108a1e6485683711022078c36995450c66533409c8f6d026e10ec57381690fa60b9c095921912560094248846914b5028e0278031079e027c107859b070e48cc75b954527ea099c05183f105f22b9c0b4849105ce4862051c52f026e43940d781b902a9027e018820f009e028c04f823b2c760f3c75b8267132a05e410f8cae813f00c4051809f01c70cbc718409f809e00c41f880a3079e027c3588eb704ce05e204fc031289608ac298831d2a8a04dc04f40318062038c00a90f32ade0d441f6841b29ce18bc02780e30062025c0a38015265e48cc75b82631589051e00183f52ade43cc00a815f028e0fb4873914728da3bcc1d88176828f18bcac6901281c718bc0278031012e038ca1681471a6a2c4c95b414f846e2932071c62f009e00c404b815713ce037c69a81db108e206c0718597029e2bba0b9c2010ef5055e0278157006218bc04b8103809e4cbc07181730fa21ac4507810282e7574c8fe82ab299a08a41a281c282af00c4317804f028e03340af80df18be08c469a95bb2136500403285db0526032415393fb22263fcc16e4147806218bc0278097265e0cbc081caef07022ada071d2331d6e545c919832f163103361c68388812f025c8ad8f7f071a0abc7be40978a5e3d9c0af803b2b1a02a2038c3ed0a260fd40018b2319aa56a487080e302160c6a018c03100e205b49e18705109a013c04b80cd04c63ada066d1ab156d025e00a8003215a48cc38683ed14d101c6018801516460fb409a826119aa05ca018c071006250bc11386f3019900c6038804f278600c42a18705109a205c3f0809702ae2be204bc14f0882025a018c1030bf601c49e18031009e051c34294cd020e213438286f32b264df45ed414785564f0c644884d028e46ac5774147809e4f0c644884d0fc2205c04b844108964f0c644884b18ea013c5f48ab717b6099c7788be50e4e19fc6188ccf0e2e2f742df83fb094a39ca04bc0970c71040e038804f0206051a0abc15715dd051e9e185430e0a21343f08817028e2bd48d68aee828f051c2a3814f97c64dcc55b4103a786040c6449233105211045f4414797be2af413389448207013c9e194cd0ede3b0c9da8a0f17b502ae382884d102e53e48c98afa812f07143194071812e01c4018804f0156039e78a85131b1243845858209046a07e4279893b0bf243fc1fc818f254d02ae05585431db61c14426804f00e220a421d911108460fe420592ed24ea0672055c14f0061025e04b942f009e163c0c88eb6812f0af402780710062025c6c483050546053c23881470206098412780e7034e02ac0fb843b056e2d0a055cd8905460e3452e829b0782143405541a78abe156421d852527ee07dc1eb840b0b1e16fc5bc8a1f14222faa073c30508e2150c027817107521c147308e75109a403440b8fb50c721ce421d82b701cd040e16e82df0206019c2ac908d27ed051e151804f21fe1a24888843b0206098412786392b56205440d8817100e214c41b8c8927a2163c5f88bf517e6561423e861523a9040e16e82df1e66019c84683c28157063c30840979db6025c2a18705109a0af4027803102e20ea475b8261034e02ac09981290246041c1ed829f0716051a055c04f00e200c40b883a9034e04cc3cd82bb0206099c57c8af501562bc2081cac115722af4055c463197e268204bcedb009e01c401882ab0452025c0818381015605e2081cab9157a2aec38589a08157076ca668102812f14c40d6809725d23db44f740978a6206b4acc838b0e6901c6018804f0c5e04bc519809700b63b6c055828d285e1bcc0c88ef1245201c4136847108c63912038c3f100e2519a055c03100b63b6c0978171009e0ea415e80ab1d6e069e76d85430e0a214c413884d102e069c57c8af107a6185423182cd0f62193419f8fb50531069e1338ac10c2a353c6a381a6815704bc51982ab099a08fc11486271441) (ReplayFast.packedGroup 6 0xfc40808084819f04b45fa80cf0207166c0968bf50de61c1442781470356040c5f3819f0481040e081825a828f06ac09680312b86304c10881470fa2303c3788204842300c40968c130356166c6a887c1181e1c144298827040a102c12e871f2b420a5c33f94390c96186463d42058b361c1442a880f109a00c40968c130356081476187d4840b3a1c01886912b421c746e484130b7e13cc1fe82c517a106ae0d592b70356084438386ef2896055cad6942c835708442cd82052196080410c8c1b0de206aa10cc211040a432c2cd86ef035708641c581ab0c3a09aa100c201239108661088205044608dc10c423ba196107c6ff4237a19642c46b7944307aa41ba111c12d18420844102812d06c2068c38386ef22b656b45f342198b3609aa100c285040108462cd820503622b5c10e420995ae1c14211884c840b166c0188aa284030aac7cb885f0bfe39920d8d1d9040247648e48a4300923f42075ce8729ca136c06487d101d5050ead0814b08163d2a081c5310c3a0e7c0a18db30e862e441c7838b10be040c0d840b18c3a02c209dc58b0a0204ea100c2ab148507ee4cb86c8833f10ec83740eb8bca0de4075909a80cf136ca72815f132e032436786c900ce23240cf41f5848e18fa096c12d057a257c2cd8507025a0af40a7835b0d8620e442787050da24cd20e4c0450c8505ee150805282af25c48ad412d82ae257c0ab820f039200c460281a3180e1bc40968c0d0fa22df4386817b215904b6919812d265e140c0b18bce83933b6c5f686f3215a48cc38286d90e1a30344298b7d104e533412e8c07052e118c4ed41afa4662b5c63b8c9b215a118c3848cbd172232720d1d1c905560a144914157835e512c0d1942f149a4b1495b87d102ae166c0b8850722123f248b890ad24fa0d641ae8a571196231c2df84e70daa07d43a6949b0eea50b4b1282228347166c28386f31e861c142df85c5109a214c95b87332b8a1afc0d18a62812f00c4ae1809717c1071630d8a37047d06be0e2859b0a0e07240d786d10dae1bc40fb81e30a861c3c8b88fc90fa209bc06687bf0cfe16fc5c083010e4a01441fd8ca307b107dea60923a835f166c2838f430e0a16fc42987330d7e19fc94f90ad1d8606bc35841c9838a00c4ae181c90fa209bc0af80cd012e0c040fb82ab1dd24fec1bd83fb29ba2afc6088d4b16fd07de01895c30fa2166c60786f12ba60ce20e4c031039253341cf8ec3039f26845f741c98b36141c6078543215a33046bd8cbf08c62fba0e2c59b0a0e00c455180210c3648ec8e482ab0cbe19fc13a828526921afc012883908d2213c64440218062166c55180210b3648cc9fa8c1b0de23d0c85685bf236a076a010c59b0a0e1aec56b8c891e86214c2df87330d7e19fc0109233215a09ac60d8bf71722168c231851b197506e66e680251cca113cab4416f8716102c0b741af8c3a0144664943f1de64d2473295690e4a4f947a585312675058e18281a91cfe52ca010c50700422fdc4f48c02818b58749dc863c8043141c383812d18ba3f22006c00d0042058c29d80c511e906b61c581ab8c7a18fc02481e0833b067415a41a795322a5c54a8a891d762a320cec75d2ad50656223844f10bd056e1c190b502b506468a3946d076233ba0c7d46d077905e6aa681790779062615883bb295505e6ad48dd1202624bc1e08211082e106a0bbc7670d8d058639b87de82b70e0c23284d882af1c34531411d87f604720a1c38d05463c8c8ac814282ab2974518850d2b920324048888e82a310fc3e781f0828f0aac78d84db237a1a5c74389970bd61b2c0768728824b057c3b4812505aa529a09ec2ab160258dc34c899702ba08b41e18215161904ee3839470827336ac1be41338082452a096c7070d0e45c2058c4a50b41020604080b10ab104ae0ca83330c21041e52e83d70bba156437585350a660a6c0a88efb0191040e21485a0816304cc00189ef10be0a8c16f8f33078101ce03980b1012653da058c04b10be14c403981891df5020613882a316ba01761518a3527ee02c4901404fa1ae12940b34031809e00c402e8103020e18bc005801b051e01f4040947f19dd041e46283d110f5040e02e80310006411202ec0310016006c027862f00ba0a3c15283f51646056c01d405d8c5e013c018800b0036000c149805d020624342cb890d0c5e056c1bf89048207040c06f915a820701f446c808100b600ec6c58d451aa6163c48a405d800600c448e805d121a1654018800300ba041c081891d121a1eac482808300fa03d421d84d109fa245437989e9055202148d488e8820f00c4001891d00ba24343d58905020e04ac48a812d0fa223e4507412d82be020c05b80bb017202b403f906b0f864fec43290f5055655b2095c6f30e0a213487d811b88760582083c91d0106020403f879525d624541f880cf9d86268202ec031123a02dc0568891019e08f408387cb109a166c38286f3122a41fca54909b0876117c02e848c820f013c01884232a02041a067cf671db63d9c48a86f311220fc447c90ac813f167c09d40318062027c00180a5019e0f4408d834714d9046e04f8003019e0f441c1811b0a5e4e4c874907f025a10ec372931914f1046e04f8003019e0f4401880a50dde1c1c53785912159033e018809f0006046c0b2812b0bf6029437787070706)))) (q (q (ReplayFast.packedGroup 6 0x3624138830500960a54040405f87ee00ea023c031180a2fbc2c58c130a0e011c0268c15009f53341cf8bbb2769013637c85c51e85011e2c58c0f1d92118c6bd8eb8805f17045fd40278076011c13f805300760fdc027804700760d840c1827f2c76017c9e6814100ca29741f7868907ae08ac0e380630bba2ba40138309065a024c81383490191009e3448a5d096e0c2c30e816b006609ec28a8d2d1c720134017874f062605fc0138d1b0d7a348a032d3cd27ea1c1c11040619d9a1bb202fc03b04fe06a2027c03b07ee013c023803b04fe014a027c03b008e060c989963b02c6083c2a183610e0a38c4283884d10aa1f8440782252586087c7ea8994808f00c4ae1403b8062011c027803b245627b48e4816e8077011c027815f00ce279c01880df18be01840cb830f007608c400b819b012e2fec60a81130b2e017a01dc0cd02be05cc01d80651f490186033804f008e057c030811500c2019c023804f02be00ec0668fa501be055a032c0d300c90186033804f008e037c187806101a6052a030c04f0062025c60785970de20872027c04700ce00c4027922b285e1bcc04380611ffa023c00b805b15521f14a16822704da16fc23180f2811f013c018922b00c2014c0338087011e4adc5548e871e3204b2047c153285d018603380870062013c91580470a260184118801700b618343448a5d1d0e549c04880ab0191021e027814f04a650bc37980312456011c033858f0e0a213442987e10e66023c7fe80530a064d2c361942d06b6016c56389ff010e32a4856408f809e094ca1786f30b1e1c144298827006248ac023806700c2016c04780910d1248a40aa81fd04d90186018804f2456011c033809500c21a140c64095809e023ea17858f03d1013e033804f008e023c05e81b1002e432c04a8053050a336c9e1854324662fa407a819f04d5023e027804700ce00c45f7858f015e2f440478031008e019c01d8ac715463a1c16b40af80622fbc2c786f300ce013c023813d181e1c1442587eb015e2f8482985bf161502be02d80e6809f042c027805304ea0a140338047017e08c405780c10ba61954434947d05e250f427783330e5206ca060c10b1cee019c02380bf00b64f0c1f88543018102be085804f00a6019c02380bf00b64f0c07e8e770a86053413a8285097218740578167095616cc732885f1ff503f69e183fe809f019c023810b017e016c0e2804f0d120244122404f80ce011c08580bf00b64f0c0e285430412013c13540bf8216011c033810500760a1413a8cdb01fa04649e180bf023a050c85686f300d62c0a0a1c70b00d62c1208ec0f527624ce438590ad2c4a4b3a05fcbdd0e1602fa08ccf07057e12ea07ed3c31912213491987d517d203f40f741058216011c03381c50a86058c9e1814304d642b408281da811f016c047410b80ce00c41e641018de6163c382884b0fd6214c413846325161a1c2b6811d0c9d011e033810114ba042c1db90750ffe38c4208804700d65512085c0670062570c4d28101289602f41b0810b2a8a140c08c86d103ee150a08cc7050b52213c33f80590caa0462085c0670062570c4d281012896071434481190e161e8a080c0312b86040400b8361289600c4ae184370402078c0d1954527ea1a1c37785a90b2e042c7184101879e4fd438380312b86512c033963b0346551401d826124660c641ab89a503560d84367820102021b242a9851129c61ae20d5c1a32a8a4fd491989a50e0e1f5441b80312b86512c4eb895d2532097a0d1c1a324664fd20d1c0312b86512c0b182c2833b033c57d418d87f20e2c205825d05820b2c944406187f215c4205880b04ba1c7c1a9806082df057c0c24169aa3a092a030c19d031a37d41de40478bb21434023903f126608cc0f6806109a5055e069830f00c90456118909b033656ec0954065822a057c1d9948300ca009470784e08297033408a814b2906426c11883b2829701946ff410b843641fa05eca5d1bb5025666881ff160242c40858693094a0b4c175409184621a241f8816b0c3a37340488515012a3dec42f80bd0dda043c0e9414788763d520a1c3f90716102c405816f077e18740ac80bd20dd01762818012809f1874252957b009e059c16c920d0602450c02e412d84ba0fe2082c61d0209040e3f5856c81d71874ab484a50505033e38288530e661cba033c0cf12be033c096820f181603ac74380670062033c602812d181603ac10781eb1db603145f68eb908c6301a075c031019e30140968c0b041e03ac0d18157265e040408192331935040e378826a8203432c30e81ad046d03ae0678031180a3b6c0d881ae819f04b40d580cf0202512c12988a904da1bc408181e50fa250b40758ec32b5903ae3e88e870bca03ac7ac83788207166c37882590d2256840a5871d21b2104c20593e509e616bc2f84101819e03fe018922a819f06ac0a380cf1d0e22a4865814301fe539426d899701921b3c28b80ed1f5a04043848ec30fa205a2080c59b21361e640f140ff8356033c0a390cb028622a42cd85430206040407f4103828e06ac06790cb02863b0c0d580cf1152166c3d140cf828e06ac2cd812d06c2033c0d1810306c2057c75081230de23062081c0cd0fa209bc180861d1ade1d5c88694a90372440a067c12d06c2051c0d5859b17ea1bcc06781030203) (q (ReplayFast.packedGroup 6 0x7c009803b00620214013922b004a057c30d897100ca18f2012c15f0c36561c91f91c904ee05d404e802b11ae01e4a5788f4803f00c40038085004e48ac009861b007650bc00f81eb2392476495b8277050e07cc66d8ffd1e7a1154a16950d21da4d2c97494670fbe4c9c91487f305163e3200fc027000e0214a1780130076094c00f942d0b0a149c0168a5d146210c4ae48f8d01921c2c11a80250a1a024c30684d309ae16fc248843b0ebd00b6013942f0026094c00f942d0a4e161495b8707004a00c404280272456186c01d863d08764724143949f0df228dc0ca8067097605647c683bf0b9247841fd8160804b4d447fe401f8062001c04280272456186c01d8239247a33347c68cdb1ffa008c13b838d00960abc0ea810d0a06075c1de843b088648a48618b930981004e0188085004e48ac009815f01a6097c18783b300ae023a009c01f004e001c0428025285a09b4a1786fd08c600ec0098a5d2a4e022c743836d019248a411a835f0c321e5c33f8ffd0c92288c9a54013803e001c013942f004a50b42c2826d0dfa118c018922b00764adc01680331ffa10f47aa8f93002500ce23186fd285a161458685bf20a61fbc41386dd245200cc0a38aaa805b001c013858504da1bf4231802d1ffa10f40098f5509fa16fc304402d810a001c11a822d004e4adc2c2826d0dfa00c49158513161616fc82987ef104e1b74914861d292a1d9c49d90d8803f009c0428025285a09b4a178463006248ac01d8253003e527c21d808700ba3ff2012c031010a009c915803b009a527c66d401fa93e01cc321863d289a0a1c05a400780760fdc01d8007004e011c012942f2896257c76d805f285a007c0f591d90c364adc21d85c50df204e43fc8f54803f011c012805f004e3b6ca17944b02e2257c01d830b04da118c04a8e8707de025c007801f0046188413b838d00964cec0a284711df20dd46f68eb31c86369c0e1937b0a120e6c7018081005a35a204bc025004e011ca178edb00be09b404a8e870dfa118ca16944b00760ad403985270876021c79f80650fbe05240814095a85a257c95b87f110aa3de202fc0470076017c8e491d90c3609dc143809480bf011c01d949f004e009401d80971d0e011ca2582b500e61124228805e812f011c01d809704ee53cc0294097804e011c4af942f256e171413686fd08c63b6ca25803b199a3ff42808a4510e6203440483fb0fda31d42b786f7029248a470c83c2804b009401d949f008d02061c6827701260c8c06482ad2601019607c8056804b00ec003804700ca186c04280270076025c4af8edb015600947fe851b010202bc996942c815f0274008851b1ffa257c1298507210610a402b95e71d7e05749148493139e3e32012c61b247e18f4223802502b24aa402b40ab804e257c96292b6812f011c01d80650c3648f431e861b012b11246d640738c7a187c03940658076001c01d8027008e0214032895f264203141298507012e02547c58ec8812f092c27680870a3502561248642812302cc063852102d21252047c1750c81017e42f805e810f111c0ca844f00bd019602681cb004a27bc0ac8064810b009ca25404f8dce187c0274081808e077c01d802701020a1c0294081804a11540ac81750c8501ce321828701c1019ea4f8025050e1f5a032c1750309017e0128159289e08a2027c85f1c4e0092026c28708a2190a025c62104ee1902023c02701fd00be38389a0804f00ec003803b004e03dc01d8027005e00c4ae18bef008e012c78a8c1480972f442c795c306d646bc426884b0fc231d49a58be100b60fbc23c8bfb1eca30c2023c031004e2fbc01d802f0b1e1bccae1813d05ee2c04607867f03a2118c60a91af10a6209c3278297037900be01d802701ee00c45f78c05005e2f4409d8031004e30545f786f30b1a1c1442a880f109a4d1c16285bf022e3042017c031004e2fbc3798c050b1a1c1442587eb109a1f84ae1803b06d600bc60a8e8711520fdc1bc8c0f144a118c56a8bfb008e2f847ea905315f616fc9a08314808f3a1c1b583791152012c039402f8b1a2c842e2867f248a148a013c04d004e00ec017827f00a60a849e181830a86011c5c38bf2808f00ec017827f0306009c02380530542013403293c30a86017c5f38c21009e10ec120404f830609fc32086e9009d017e13f80530542060c033805f058d019e382884d0fc22fa460d8f3f0876033c60f4065a786150c388826a80bf29744058290809f0bdc52e83f70536032428683ef099e0f2c2ee93790e39011e0278047264200ec0178183142a2fcc2a18b86809f011c99086f3007600bc50a83f70109013601d8a15005d011e01d802f04fe05ec013402f808e00bc0188bef17c212cc5e8402f8062009c017803b008e013460a8a5d020e0f5c09485dd02562ba43948a5d0bba2ba488f82e103b20b8c27680c90f3e0ee462f404d80620f12017c02f008e00c428d9321009a1bcc382884d0fc231045f0404d88a631c4621932d185500be01880470a36304c5f78c050622162c0268c15009e2fbc60784631d6a4b2c88f90bd005e3b2a023c05f0062009c01d804705ee01947b1806708422a8a033c03117de3d8c6098c0f0dfa019c0b58a2517c2149c120916f087604840ce4067806230546098c0f17de00c45f085270201019601d8027008e) (ReplayFast.packedGroup 6 0xb201ec3ed03b900b618192e5243d00a61f883e307be0f942dc87950b7614c429e802909a61354289850f0a2e341c21d899b08b2003c01e80650cfe0ba410985e9264234b40cc91cd005900a61f783f107ca16e43ca85bb0a7a41247e380290136010c27640658b761b9c2dc8cc90e3e25ac06187c280530f942dd853107c600a2026c04d003d00360068320800f14a40034063800a3502011c18719910046011801105250186004849680bf13ec38d944880bb17dc2f74057800a4c24001803e80ab0704065404f800a125a026c0030049012e0029308808f00149cf4045800a0e5a01dc26123f100e604f8b108067001491a403187260faa016c97912ee25fc09c89748003000404186cf0d8e49a427a91c70c7a18fc3468049006200b449a8610806316cc0dd860c805b0c9430685b71eb209d425c402b84a20422000d2d709d241bc346861d2a1a43fc2148083000242c2013c005002a48d2012c00526b1008600e83f107ee360200fc005153d00760028034803700146e94019849e0a4c00191ee8027163438a400d87e2129404c80ea800f213442587f518ea01d2002c005000e003400990f3002a13aa009c005001a00542758031124224541c1808300fe006400993c309b23f3c0a485250a9a465c06b4019801a0014018800712420fcca7a83f507da2244037400d800e007c0068005054a037c0188921017602e405b80ad003a0064005801b024a1da406980e907e252a40a281f52905003600282a5006224840af80b9016e003401082ab03d64c14a844021800a0094002932f121a01ac07a811b120900360028031124253d4152815f017602e400682ab24763bac9fd86b50e3615ea006c005004a00c449094f5017602b429080212a0223fc48e890d010601f400689f880430014012891d265e0084919896e804b0074a4d94472951007e00282a50062248400e8a390027004c002808300fa4f0c2a18915121a1c1442688530fc21f349a5890522da135427e843b1daa2492009c00500622484a7a88910a8624542c78122801b10ec21e820a800f0014003800311160f444664007a08a00160068005000e253c0028007070600349c3803b21e655bc15782c907da00541d38247031100360028007002600341838036801b001c0028013001a007c00180450049003600380050026007c1f680150c8600343eb820d26fd009613c804f10f9007e1c18003074e09e4144804f03c1004e0028007000600c401d83f5061a0c1c879956f04aa0fb487383f3157e00540c840058026007c30d8007070600148e491d9009209e425d8e1307e600540018fcf122239041f3934900c2043c1fa83ed048e509c9f594af0312026c30593211a5a059200fc0250062001c0018005074200541c183ed07e6007c1e083bd02ba509c06c946d1a3d007e0038383002600141f983ed1b020e9c0018031002a2f141d08027003d0096018800700060e8409a80150049009e12395a9023d001600380150026001c1c1802b000a3f3c013861b070609e41f680d0804f001c002802700560e0c1648fd3074a190a015c0070706004c01380e3000a0abc30d8fcf25523f6c01583f5039204fa015c3f516d5009e0038015004e001c1c18005074e0a2413c83ed0026186c0159349168e0352015c027002600140038383074e186c1f68279048e06240308032804f001c0028383007100160038015000e0fcc0188007000600ec00281350226009c55f837300260e0c016802b078100b60938131125e0fd41c18003055e404c16483ed168e123c779865b0cf633bc0db83b0800b001c00a8007070600ec1f68013000a0f041de815d0836031c1aa87af0cc10016003803b008e0e0c00183f3074e0fb4009954d048e3bcc020818900060fcc1c183a72b520fd41f6802d0832070c0188373000900b601883ed076a36a40164047800e000c1f98383074e0fb4009845b02f100ee01883af000d004e00383f5002500ae034913e802700ac00383a5000e00dc009402b800e004c1f98383074e00ac01d8047158e09e41448cdb00c64f0c00a923318362fdc51592130501011e1c183a7000605d40ac8c608077001c1c1801300730e9c144827916c6001c9e69233014900ae009802b000e0e0c1d3800302ea056414488e104f200ce3b1863c805b05b4856402b800e004c015932107060e9c13c83ed002a0fcc00195a7005a325c1d1818f05a100b6ad38373018a0e8c16880911e3100ae1c180a7074d009608980310049004e0188007002600541f683b5003f05b47b190ac8027007c00380150026000c1f68b23026a0fcc0158071034900ae01883b5039e301200fc00707e6007a012cc1517de3e245f0401f800e000c00a801300620dcc00f80250056044c098802720263d8c629402b800600946e88031002a004c1f683b50056496c238817509da064c82b80ed0c2100167b18004805705b40c5402795120d3c54c402580620f7200fc0070706004c09a800316463744ad483ed06e600540188471003e33542ac855f0dce1d8c3cf80390092093c1de815b284e031c1aa806d0bf219dc89f81a6803f001c00981351646000c0d28007026a2c8c1f68003002a0e0c6c4800f049a0ef40ad942715be01b40d04013800600c41d0400780760fdc04280070026007c0af80250bb201546bc8f7c804b))) (q (ReplayFast.packedGroup 6 0xd40058003001253d430e801500a600640138063005a003c02b86ef087a140c2cb856b268a16a422f801b0cfe196a00cc2750046336c0264015801600240188009004e00b4919859700ad004e2cd80188023187434780f10cb9002e0198003802a00b4377800300ae165c18b400380060094004803704f20a240468cda801300a40048013002200a400580130d12002401a80570b2e1104010802d245e46bc4268817001e0fc410b941100064f548c983f72a69003e00780030081004e014801f0026003402b859701421f9c42a91af0059004e014800b00260022014c0470006013a00fc02900060084538401d941a0484571400d803a003400f80278072005401380190096006c2ca8f79033e21343f085950ec2005403191e101ca3cfc014800f0b260112011c2850045009e01e801d0d4243642ad87490c360054019883103064724142842f1e4211fc12788d6803f00540028054801b0fc400a80390016011c01f8039000a00d41fb801f0f72164c00680b116be10ec29293210e0a21343f0854b00ad007e002803f07ee00d4a7a861d00a60a0c25584a9004e399413a83ab255200ac00f898108ad007e00a803529ea014435484cb003e08bc987403f87ee00e40058015008e00e40028035002a00640258595002a00a4837847f0876313400d403d8072002c01e40398d1200540148039007e4eb4026403f80ae010c00a870b007d010e00a86f3008900fe01f90ac8073010c00a8005009600d40049187008e34d430e804500720902021c0150d12012c014800f00b21f8c798403f8b0e011201ec015008d00e621d863c805700540159428805f1d8400e40238686014a010c3c900420af4019402180421c1c15e804d0dde0fd400288ef008600dc144827919b61ff401f4021857a00cc00a802c8027016c0264011a9160132005c011002a00cc15e8019000a0024026802f0026012c7b380450016008c031400b800a166c00a8009009a004c0258f67008a1bcc382884d102e00d401083f7003607c4231800f15aa002c01440238b361bcc3828855101e214c39980050012073402681711e86141c2e386c30d7e181419b8fbf01b641843d240138b36005400280350f5611041a5800f008a164c01487e523c10046009802d0dde004402580190b2a497c3824013800a0fd40044011800a00241fa8005001201347b3802d006a19940b88019008a16342e28b21235e19fc42a880f00220b140078137002600a40da8022802716348d78855101e1714162884b0fd62c840f383410dde2b640098f711e86118404440118b1a46bc42a880f10961fac42687f5164217140f383410dde1494298801101ae15a401484e51fea27a40249100805f00e4016803d000a01340048f6707ea00640178044807b001400483f5265e00e4919803c80730014004804d002a017401c805f00963d9c1e38ed90701017e2ca83808073017400a8005009a00d4004806100c6017c00d86a10c4601943dc90a3005212443858013008a3d9c0258039141d01960028009009a18bc00787ab0a0a012c0978f67008a27a401490f91b664bdc1f8833c80bf00540028009009a017402f800f0f56012c7b381510089017e03080050012017400a830b00ca017c0254065800a00d402680151ece01148be846301f62b54014405f8de20014004805d0b2a1c1442695c500bd01860028009006a005402e830b1b1a22a400d8061001600a401c849880c300541c3800e80bf0054051405d802a006202ac009008d012606e80768087001403040138de6004a020c005030100fe002803e8017002c3e4403d800a4e22018d50502c500b6002807a805300149c24019800a219a008c0d7075a079a000c005000200d2007c0052151000600096370002144c30e800f249e0042007c00f01de000430e8513292a53d47ac80030c7a107c363817d088e05dc02f83f9040e080c3398030802307cc000400fa1c20006ad1861d2162000433d910f252a0f8c3768ce521d9002e1f683f10066003c1f683ef00161294021872b0032004433480668017019401e94d3001e0fbc1f680290022342424e800b005a02a4020804909ae145c01a8407226900b6127802c807b01941f780290016003c1f6801103fe017c28780550a6219a4aba803d2636017443f803480cf015492d84ce80cb003c1f783ed005200440ee825700be015692d813309a900a601484bd25e208ea014c3ef001e09d401682850052534c25c81ff036a540401a4029946e003c1428eef072608ec0e085bb07d6127410a899705f63752007c00f0e56003c014807f03821f5a014c00f000a0fb4695863f0c861b9c01485bb25b61b1a014c41d0f0d003e0148043001e0fb40194043894a458497595ab0cf201540df86950ece37b43a2400f87de003c1f880430d3e194402f8ded0017002c44884de80bf04443674043801e0fbc01483f103fe06d4021836f06ce07e46f6850f037e017c2dc87952b01010e1f7802907e2003c0ff81b50d921b3c021805f0aca37b202fc1bf160e34e2021c517103e0d542dc81bf1bd9003e01483ed0106127425081dd0b66010c0078391218e00c402f821503f5010e1f681dd093a020c0218065081200d2032cdd5132e5382021d2f907da0774a6986ed071600d201ec5e90d3e3752014c3ef0052129401e94d322b2) (q (ReplayFast.packedGroup 2 0x2dbc18b802c800f003401680570e0e00240018015001603dc00680170036006457d906f0876000485880112256212c63a884d0fc2098430e8af5000e152c00f852521e2440c3ab800f14060b9454d401b801a00b40048015001a005c1e38003235e21343d487e1006a015c00e803b216100663328034802b) (ReplayFast.packedGroup 0 0x28003001200540008013006a002400a800b000e00bc026817b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37248 : (runProg 6 (evenMask 217) (s37248,get4 s37248 0) p37248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h60 h64 h94 h96 h100 h108 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s37248 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R (R Z4924 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1568,(R (R Z5629 u32 32) u96 96),Z1568,Z1568⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7375 u52 52) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3992,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z904,Z5150,Z904,Z904⟩,⟨(R u36 Z1827 36),Z5808,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2826,(R Z7714 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),Z4412,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1070,Z5363,Z1070,Z1070⟩,⟨(R u36 Z2041 36),Z6848,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u28 Z558 28),Z4751,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u57 Z1248 57),(R (R Z5516 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2241 u123 123),Z7060,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z773,(R (R Z4983 u32 32) u96 96),Z773,Z773⟩,⟨(R u1 Z1663 1),(R (R Z5651 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z7461,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z298,Z4036,Z298,Z298⟩,⟨Z943,(R (R Z5209 u32 32) u96 96),Z943,Z943⟩,⟨Z1902,Z5859,Z1902,Z1902⟩,⟨Z2862,Z7798,Z2862,Z2862⟩⟩,⟨⟨Z459,(R (R Z4448 u32 32) u96 96),Z459,Z459⟩,⟨Z1108,Z5393,Z1108,Z1108⟩,⟨(R Z2081 u100 100),(R (R (R Z6879 u52 52) u108 108) u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4803,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u94 Z1320 94),Z5547,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2306,(R Z7141 u108 108),Z2306,Z2306⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z810 u96 96),Z5050,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1726 36),Z5754,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7535 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4108,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z972 28),(R (R Z5242 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6683 u52 52) u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7837 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z489,Z4572,Z489,Z489⟩,⟨(R u7 Z1149 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,Z6925,Z2131,Z2131⟩,Z3372⟩,⟨⟨Z644,(R (R Z4834 u32 32) u96 96),Z644,Z644⟩,⟨(R (R Z1391 u92 92) u123 123),Z5580,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2402,(R Z7211 u108 108),Z2402,Z2402⟩,Z3606⟩⟩,⟨⟨⟨Z178,Z3876,Z178,Z178⟩,⟨Z864,Z5097,Z864,Z864⟩,⟨(R u36 Z1767 36),Z5779,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R (R Z7628 u52 52) u108 108) u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4262 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5309,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z6764,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z532,Z4672,Z532,Z532⟩,⟨Z1205,Z5478,Z1205,Z1205⟩,⟨Z2189,(R (R Z6990 u52 52) u116 116),Z2189,Z2189⟩,Z3428⟩,⟨⟨Z680,Z4870,Z680,Z680⟩,⟨(R u94 Z1476 94),(R (R Z5611 u32 32) u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2438,(R Z7289 u108 108),Z2438,Z2438⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z740 71),Z4948,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R (R Z5634 u32 32) u96 96),Z1591,Z1591⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7392 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z268,(R (R Z3999 u32 32) u96 96),Z268,Z268⟩,⟨Z910,Z5159,Z910,Z910⟩,⟨(R u36 Z1836 36),Z5815,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2834,(R (R (R Z7728 u52 52) u108 108) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4430 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1075,Z5368,Z1075,Z1075⟩,⟨(R u36 Z2048 36),Z6856,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z564,(R (R Z4771 u32 32) u96 96),Z564,Z564⟩,⟨(R u121 Z1271 121),Z5532,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,Z7069,Z2246,Z2246⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z785,(R (R Z4987 u32 32) u96 96),Z785,Z785⟩,⟨(R u65 Z1692 65),Z5716,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z7470 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4058,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z950,Z5216,Z950,Z950⟩,⟨Z1911,(R Z6087 u108 108),Z1911,Z1911⟩,⟨Z2866,(R (R Z7810 u52 52) u116 116),Z2866,Z2866⟩⟩,⟨⟨Z470,(R (R Z4456 u32 32) u96 96),Z470,Z470⟩,⟨(R u94 Z1116 94),Z5407,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨Z605,(R (R Z4813 u32 32) u96 96),Z605,Z605⟩,⟨Z1341,Z5552,Z1341,Z1341⟩,⟨(R Z2319 u46 46),Z7155,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z825 1),Z5058,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,Z5758,Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R Z7557 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4138 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z978 28),Z5268,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1954,Z6716,Z1954,Z1954⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z7844 u52 52) u108 108) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z493,Z4596,Z493,Z493⟩,⟨(R u71 Z1165 71),Z5454,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z6934,Z2151,Z2151⟩,Z3378⟩,⟨⟨Z650,Z4850,Z650,Z650⟩,⟨(R u60 (R u28 Z1403 28) 60),(R (R Z5598 u32 32) u96 96),(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩,⟨Z2413,(R Z7234 u108 108),Z2413,Z2413⟩,Z3651⟩⟩,⟨⟨⟨Z188,Z3880,Z188,Z188⟩,⟨Z884,Z5114,Z884,Z884⟩,⟨Z1805,Z5785,Z1805,Z1805⟩,⟨(R Z2740 u54 54),(R Z7656 u108 108),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4284,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1041,Z5330,Z1041,Z1041⟩,⟨(R u71 Z2007 71),Z6786,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z541,Z4700,Z541,Z541⟩,⟨Z1220,Z5493,Z1220,Z1220⟩,⟨Z2210,(R Z7018 u108 108),Z2210,Z2210⟩,Z3447⟩,⟨⟨Z689,Z4875,Z689,Z689⟩,⟨Z1487,(R (R Z5616 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2443,Z7299,Z2443,Z2443⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z748 71),Z4965,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1597,(R (R Z5639 u32 32) u96 96),Z1597,Z1597⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7407 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z288,Z4012,Z288,Z288⟩,⟨Z914,Z5172,Z914,Z914⟩,⟨Z1871,Z5832,Z1871,Z1871⟩,⟨Z2853,Z7775,Z2853,Z2853⟩⟩,⟨⟨Z436,(R (R Z4434 u32 32) u96 96),Z436,Z436⟩,⟨Z1082,Z5375,Z1082,Z1082⟩,⟨Z2064,Z6864,Z2064,Z2064⟩,Z3211⟩,⟨⟨Z574,Z4783,Z574,Z574⟩,⟨(R u121 Z1279 121),Z5538,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u60 Z2252 60),Z7075,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z797,Z5016,Z797,Z797⟩,⟨(R u65 Z1700 65),Z5734,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,(R Z7485 u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4072 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z961,Z5231,Z961,Z961⟩,⟨Z1921,(R (R Z6343 u52 52) u116 116),Z1921,Z1921⟩,⟨Z2873,(R (R Z7821 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨Z480,(R (R Z4468 u32 32) u96 96),Z480,Z480⟩,⟨(R u7 Z1132 7),Z5423,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z6909,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨Z621,Z4822,Z621,Z621⟩,⟨Z1355,Z5559,Z1355,Z1355⟩,⟨Z2334,(R (R (R Z7168 u52 52) u108 108) u116 116),Z2334,Z2334⟩,Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z845 65),Z5064,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5767,Z1758,Z1758⟩,⟨Z2639,(R Z7584 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u7 Z337 7),Z4172,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z987 28),Z5276,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1973 u118 118),Z6733,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2938 57),(R (R (R Z7851 u52 52) u108 108) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z517,Z4620,Z517,Z517⟩,⟨(R u71 Z1172 71),Z5466,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6942 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z654,Z4861,Z654,Z654⟩,⟨(R u60 (R u28 Z1414 28) 60),(R (R Z5602 u32 32) u96 96),(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩,⟨Z2429,Z7262,Z2429,Z2429⟩,Z3663⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3884,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z891,(R (R Z5119 u32 32) u96 96),Z891,Z891⟩,⟨(R Z1815 u100 100),Z5796,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2758,(R Z7674 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),Z4336,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1049,(R (R Z5343 u32 32) u96 96),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z6802 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u60 (R u57 Z3020 57) 60)⟩,⟨⟨Z546,Z4737,Z546,Z546⟩,⟨(R Z1229 u96 96),Z5505,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2226,(R (R (R Z7032 u52 52) u108 108) u116 116),Z2226,Z2226⟩,Z3456⟩,⟨⟨(R u7 Z707 7),Z4883,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5620 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2449,(R Z7328 u108 108),Z2449,Z2449⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,Z4978,Z758,Z758⟩,⟨(R Z1602 u96 96),(R (R Z5644 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 Z2518 57),(R (R Z7442 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,Z4020,Z293,Z293⟩,⟨Z938,Z5182,Z938,Z938⟩,⟨Z1894,Z5842,Z1894,Z1894⟩,⟨Z2857,(R Z7787 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z452,(R (R Z4440 u32 32) u96 96),Z452,Z452⟩,⟨(R (R Z1102 u30 30) u54 54),Z5381,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2076,(R Z6870 u108 108),Z2076,Z2076⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z594 u108 108),Z4792,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u28 Z1290 28),Z5543,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u60 Z2258 60),(R Z7091 u108 108),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z806,Z5032,Z806,Z806⟩,⟨Z1706,Z5746,Z1706,Z1706⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7510 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),Z4092,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z968,(R (R Z5238 u32 32) u96 96),Z968,Z968⟩,⟨Z1925,(R (R Z6623 u52 52) u116 116),Z1925,Z1925⟩,⟨Z2877,(R (R (R Z7828 u52 52) u108 108) u116 116),Z2877,Z2877⟩⟩,⟨⟨Z485,Z4556,Z485,Z485⟩,⟨(R u7 Z1141 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z6919,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3351⟩,⟨⟨Z632,(R (R Z4830 u32 32) u96 96),Z632,Z632⟩,⟨Z1381,Z5571,Z1381,Z1381⟩,⟨(R (R Z2345 u110 110) u125 125),Z7185,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),Z5088,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u100 100),Z5771,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2658,(R Z7601 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4204 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1008,Z5282,Z1008,Z1008⟩,⟨(R u7 Z1981 7),Z6755,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2942 57)⟩,⟨⟨Z522,Z4640,Z522,Z522⟩,⟨Z1186,Z5470,Z1186,Z1186⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6976,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3422⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4865,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1469 u30 30),(R (R Z5607 u32 32) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2433,Z7278,Z2433,Z2433⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3980,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z899,(R (R Z5123 u32 32) u96 96),Z899,Z899⟩,⟨(R u36 Z1820 36),Z5802,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7685 u52 52) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4392,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1058,(R (R Z5347 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u71 Z2022 71),Z6830,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u28 Z552 28),Z4744,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1234 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2236 u108 108) u123 123),Z7050,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),Z4888,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5625 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2453,Z7362,Z2453,Z2453⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R (R Z4939 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u32 32),(R (R Z5631 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7379 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3996,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z905,Z5151,Z905,Z905⟩,⟨(R u36 Z1829 36),Z5810,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2827,(R Z7719 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z421 65),Z4420,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1072,Z5364,Z1072,Z1072⟩,⟨(R u36 Z2042 36),(R Z6852 u108 108),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u60 (R u28 Z3081 28) 60)⟩,⟨⟨(R u28 Z560 28),(R (R Z4755 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1265 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,Z7061,Z2243,Z2243⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z779 u32 32),(R (R Z4984 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1666 1),Z5708,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),Z7463,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4046,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z945,Z5211,Z945,Z945⟩,⟨Z1903,Z5863,Z1903,Z1903⟩,⟨Z2863,(R Z7799 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z461,(R (R Z4450 u32 32) u96 96),Z461,Z461⟩,⟨(R u94 Z1110 94),Z5397,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2082 u100 100),(R Z6880 u108 108),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z599,Z4804,Z599,Z599⟩,⟨Z1322,Z5548,Z1322,Z1322⟩,⟨Z2310,(R (R Z7143 u52 52) u116 116),Z2310,Z2310⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z814 1),Z5051,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5755,Z1729,Z1729⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7548 u108 108),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z4112,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z973,(R (R Z5243 u32 32) u96 96),Z973,Z973⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z6695 u52 52) u108 108) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7838 u52 52) u108 108) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z490,Z4580,Z490,Z490⟩,⟨(R u71 Z1158 71),(R (R Z5439 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6927,Z2136,Z2136⟩,Z3373⟩,⟨⟨Z646,(R (R Z4835 u32 32) u96 96),Z646,Z646⟩,⟨(R (R Z1392 u92 92) u123 123),Z5581,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2404,Z7215,Z2404,Z2404⟩,Z3609⟩⟩,⟨⟨⟨Z179,Z3877,Z179,Z179⟩,⟨Z877,(R (R Z5102 u32 32) u96 96),Z877,Z877⟩,⟨(R u36 Z1773 36),Z5780,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2665 u123 123),(R Z7639 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4264 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z5314 u32 32) u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1993 7),(R Z6775 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z535,Z4680,Z535,Z535⟩,⟨Z1209,Z5480,Z1209,Z1209⟩,⟨Z2194,Z7001,Z2194,Z2194⟩,Z3430⟩,⟨⟨(R u94 Z681 94),Z4871,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1478 94),(R (R Z5612 u32 32) u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2439,Z7294,Z2439,Z2439⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z742 71),Z4951,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1592,(R (R Z5635 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z7393 u52 52) u108 108) u116 116),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4000 u32 32) u96 96),Z269,Z269⟩,⟨Z911,Z5162,Z911,Z911⟩,⟨(R (R u36 Z1839 36) u52 52),Z5817,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2836,Z7769,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4431 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1076,Z5369,Z1076,Z1076⟩,⟨Z2054,Z6858,Z2054,Z2054⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u28 Z565 28),Z4774,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1274 121),Z5534,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2247 36),Z7070,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z788,(R (R Z4990 u32 32) u96 96),Z788,Z788⟩,⟨(R u65 Z1694 65),Z5719,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R Z7475 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4060,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z952,Z5221,Z952,Z952⟩,⟨Z1914,(R (R Z6095 u52 52) u116 116),Z1914,Z1914⟩,⟨Z2868,(R Z7812 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z473,(R (R Z4458 u32 32) u96 96),Z473,Z473⟩,⟨(R u94 Z1119 94),Z5408,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2095 57),Z6894,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨Z606,Z4816,Z606,Z606⟩,⟨(R u28 Z1346 28),Z5553,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2320 u46 46),(R Z7159 u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3566⟩⟩,⟨⟨⟨Z87,Z3858,Z87,Z87⟩,⟨(R u1 Z827 1),Z5059,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,Z5760,Z1755,Z1755⟩,⟨(R Z2635 u52 52),(R Z7561 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z334,(R (R Z4139 u32 32) u96 96),Z334,Z334⟩,⟨(R u28 Z981 28),Z5270,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1957,(R Z6727 u108 108),Z1957,Z1957⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z7846 u52 52) u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z503,Z4604,Z503,Z503⟩,⟨(R u71 Z1167 71),Z5459,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6937,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3380⟩,⟨⟨Z651,Z4852,Z651,Z651⟩,⟨(R u60 (R u28 Z1404 28) 60),(R (R Z5599 u32 32) u96 96),(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩,⟨Z2415,(R Z7244 u108 108),Z2415,Z2415⟩,Z3653⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3881,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z885,(R (R Z5116 u32 32) u96 96),Z885,Z885⟩,⟨Z1808,Z5787,Z1808,Z1808⟩,⟨(R Z2741 u54 54),(R (R Z7658 u52 52) u116 116),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z366 71),Z4300,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1044,Z5332,Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z6788,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z543,Z4710,Z543,Z543⟩,⟨Z1221,Z5494,Z1221,Z1221⟩,⟨Z2212,(R Z7023 u108 108),Z2212,Z2212⟩,Z3451⟩,⟨⟨(R u94 Z690 94),Z4876,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1499 u125 125),(R (R Z5617 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2444,Z7300,Z2444,Z2444⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z749 71),(R (R Z4966 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1598,(R (R Z5640 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2507,(R Z7419 u108 108),Z2507,Z2507⟩⟩,⟨⟨Z289,Z4014,Z289,Z289⟩,⟨Z915,Z5175,Z915,Z915⟩,⟨Z1879,Z5834,Z1879,Z1879⟩,⟨Z2854,(R Z7778 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z440,(R (R Z4435 u32 32) u96 96),Z440,Z440⟩,⟨Z1088,Z5376,Z1088,Z1088⟩,⟨Z2070,(R Z6865 u108 108),Z2070,Z2070⟩,Z3231⟩,⟨⟨Z577,Z4785,Z577,Z577⟩,⟨(R u121 Z1280 121),Z5539,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2253 36),(R Z7078 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z799,Z5017,Z799,Z799⟩,⟨(R u65 Z1701 65),Z5740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7497 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z4082,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z964,Z5234,Z964,Z964⟩,⟨Z1922,(R Z6387 u108 108),Z1922,Z1922⟩,⟨Z2874,(R Z7823 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z481,Z4542,Z481,Z481⟩,⟨(R u7 Z1135 7),Z5430,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z6911,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3335⟩,⟨⟨Z625,(R (R Z4827 u32 32) u96 96),Z625,Z625⟩,⟨Z1358,Z5560,Z1358,Z1358⟩,⟨Z2336,(R Z7169 u108 108),Z2336,Z2336⟩,Z3585⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z847 65),Z5065,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u100 100),Z5768,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2651,(R (R Z7586 u52 52) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),Z4176,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z997,Z5278,Z997,Z997⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6744 u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R (R Z7852 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z518,Z4624,Z518,Z518⟩,⟨(R u71 Z1174 71),Z5467,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6955 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z657,Z4862,Z657,Z657⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5603 u32 32) u96 96),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2430,(R (R Z7263 u52 52) u116 116),Z2430,Z2430⟩,Z3668⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z892,(R (R Z5120 u32 32) u96 96),Z892,Z892⟩,⟨(R Z1816 u100 100),Z5797,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2761,(R Z7682 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),Z4348,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1053,(R (R Z5344 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R (R Z6804 u52 52) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u60 (R u57 Z3021 57) 60)⟩,⟨⟨Z547,(R (R Z4738 u32 32) u96 96),Z547,Z547⟩,⟨(R Z1230 u96 96),Z5507,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2228,(R Z7033 u108 108),Z2228,Z2228⟩,Z3458⟩,⟨⟨(R u7 Z710 7),Z4884,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5621 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2450,(R Z7339 u108 108),Z2450,Z2450⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z759,(R (R Z4980 u32 32) u96 96),Z759,Z759⟩,⟨(R Z1603 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2535 121),Z7453,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z4024,Z294,Z294⟩,⟨Z940,(R (R Z5195 u32 32) u96 96),Z940,Z940⟩,⟨Z1898,Z5846,Z1898,Z1898⟩,⟨Z2858,(R (R Z7789 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z453,(R (R Z4442 u32 32) u96 96),Z453,Z453⟩,⟨Z1103,Z5383,Z1103,Z1103⟩,⟨(R Z2077 u100 100),(R Z6874 u108 108),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3257⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4794,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1302 28),Z5544,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u60 (R u36 Z2259 36) 60),(R Z7103 u108 108),(R u60 (R u36 Z2259 36) 60),(R u60 (R u36 Z2259 36) 60)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z807 u96 96),Z5036,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨Z2596,(R Z7518 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z4096,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z969,(R (R Z5239 u32 32) u96 96),Z969,Z969⟩,⟨Z1928,Z6635,Z1928,Z1928⟩,⟨Z2878,Z7831,Z2878,Z2878⟩⟩,⟨⟨Z486,Z4560,Z486,Z486⟩,⟨(R u7 Z1143 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2125 121),Z6920,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨Z635,(R (R Z4831 u32 32) u96 96),Z635,Z635⟩,⟨Z1384,Z5573,Z1384,Z1384⟩,⟨(R (R Z2346 u110 110) u125 125),Z7193,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z854 65),(R (R Z5089 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5773,Z1763,Z1763⟩,⟨(R (R Z2660 u116 116) u123 123),(R (R Z7603 u52 52) u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),Z4216,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1017 u92 92),Z5288,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1984 7),Z6757,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2943 57)⟩,⟨⟨Z523,Z4646,Z523,Z523⟩,⟨Z1195,Z5472,Z1195,Z1195⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6978 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3424⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4867,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),(R (R Z5608 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2434,(R Z7279 u108 108),Z2434,Z2434⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3984,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z901,(R (R Z5124 u32 32) u96 96),Z901,Z901⟩,⟨(R u36 Z1822 36),Z5803,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7701 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4396,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1062,(R (R Z5348 u32 32) u96 96),Z1062,Z1062⟩,⟨(R u71 Z2023 71),(R Z6835 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3031 57)⟩,⟨⟨Z553,Z4746,Z553,Z553⟩,⟨Z1235,(R (R Z5513 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R Z2238 u108 108) u123 123),Z7055,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3472⟩,⟨⟨(R u7 Z720 7),Z4897,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R (R Z5626 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2454,(R Z7366 u108 108),Z2454,Z2454⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z736 71),Z4944,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u32 32),(R (R Z5632 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7384 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z247,(R (R Z3997 u32 32) u96 96),Z247,Z247⟩,⟨Z906,Z5156,Z906,Z906⟩,⟨(R u36 Z1831 36),Z5811,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2828,(R Z7723 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4428 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1073,Z5365,Z1073,Z1073⟩,⟨Z2044,(R (R Z6854 u52 52) u116 116),Z2044,Z2044⟩,(R (R u60 (R (R Z3092 u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R u28 Z562 28),Z4759,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1268 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2244 36),(R Z7064 u108 108),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z780,(R (R Z4985 u32 32) u96 96),Z780,Z780⟩,⟨(R u1 Z1672 1),Z5713,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z7464 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4048,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z947,Z5212,Z947,Z947⟩,⟨Z1905,Z5870,Z1905,Z1905⟩,⟨Z2864,(R (R Z7801 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z467,(R (R Z4452 u32 32) u96 96),Z467,Z467⟩,⟨(R u94 Z1113 94),Z5399,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z602,Z4807,Z602,Z602⟩,⟨(R u94 Z1331 94),Z5550,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2316 u46 46),(R Z7148 u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z817 1),Z5053,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,Z5756,Z1743,Z1743⟩,⟨Z2613,(R (R Z7550 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z4124,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z975 28),(R (R Z5246 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6713,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2914,(R Z7839 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z491,Z4590,Z491,Z491⟩,⟨(R u71 Z1161 71),(R (R Z5440 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2138,(R Z6928 u108 108),Z2138,Z2138⟩,Z3375⟩,⟨⟨Z647,(R (R Z4837 u32 32) u96 96),Z647,Z647⟩,⟨(R Z1393 u123 123),Z5583,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2407,(R Z7223 u108 108),Z2407,Z2407⟩,Z3613⟩⟩,⟨⟨⟨Z181,Z3878,Z181,Z181⟩,⟨Z879,Z5107,Z879,Z879⟩,⟨Z1791,Z5782,Z1791,Z1791⟩,⟨Z2719,(R (R Z7641 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z363 71),Z4274,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,Z5318,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨Z538,Z4684,Z538,Z538⟩,⟨Z1212,Z5487,Z1212,Z1212⟩,⟨Z2198,(R Z7005 u108 108),Z2198,Z2198⟩,Z3443⟩,⟨⟨Z683,Z4872,Z683,Z683⟩,⟨(R u94 Z1481 94),(R (R Z5613 u32 32) u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2440,Z7295,Z2440,Z2440⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R (R Z4953 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1594,(R (R Z5637 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7394 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z270,Z4008,Z270,Z270⟩,⟨Z912,Z5166,Z912,Z912⟩,⟨(R (R u36 Z1842 36) u52 52),Z5829,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2848,(R Z7772 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4432 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1077,Z5372,Z1077,Z1077⟩,⟨Z2058,(R Z6859 u108 108),Z2058,Z2058⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u28 Z566 28),Z4775,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1276 121),Z5535,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u60 Z2248 60),Z7073,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z791,Z5013,Z791,Z791⟩,⟨(R u65 Z1695 65),Z5728,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z7483 u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z318 71),Z4062,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z954,(R (R Z5222 u32 32) u96 96),Z954,Z954⟩,⟨Z1919,Z6175,Z1919,Z1919⟩,⟨Z2869,(R (R (R Z7813 u52 52) u108 108) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z476,(R (R Z4460 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1125 u118 118),Z5414,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2100 57),(R Z6897 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323⟩,⟨⟨Z609,Z4817,Z609,Z609⟩,⟨(R u28 Z1347 28),Z5556,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2321,(R Z7163 u108 108),Z2321,Z2321⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),(R (R Z5060 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5761,Z1756,Z1756⟩,⟨(R Z2637 u52 52),(R (R (R Z7562 u52 52) u108 108) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4140 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z982,Z5272,Z982,Z982⟩,⟨Z1963,Z6731,Z1963,Z1963⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R (R Z7849 u52 52) u108 108) u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z514,Z4608,Z514,Z514⟩,⟨(R u71 Z1169 71),Z5463,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6938,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3382⟩,⟨⟨Z652,Z4856,Z652,Z652⟩,⟨(R u60 (R u28 Z1409 28) 60),(R (R Z5600 u32 32) u96 96),(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,⟨Z2423,Z7258,Z2423,Z2423⟩,Z3656⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3882,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z887,(R (R Z5117 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1813 u100 100),Z5790,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2744 u54 54),(R (R Z7665 u52 52) u116 116),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4318 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1046,(R (R Z5341 u32 32) u96 96),Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z6789 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z544,Z4712,Z544,Z544⟩,⟨Z1224,Z5498,Z1224,Z1224⟩,⟨Z2213,(R Z7027 u108 108),Z2213,Z2213⟩,Z3452⟩,⟨⟨(R u94 Z692 94),Z4879,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5618 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2446,(R Z7303 u108 108),Z2446,Z2446⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z4969,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u96 96),(R (R Z5642 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2509 57),(R Z7430 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z291,Z4016,Z291,Z291⟩,⟨Z916,Z5178,Z916,Z916⟩,⟨Z1885,Z5836,Z1885,Z1885⟩,⟨Z2855,(R (R Z7780 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z441,(R (R Z4436 u32 32) u96 96),Z441,Z441⟩,⟨(R (R Z1098 u30 30) u54 54),Z5377,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2071,Z6866,Z2071,Z2071⟩,(R Z3232 u64 64)⟩,⟨⟨Z583,(R (R Z4786 u32 32) u96 96),Z583,Z583⟩,⟨Z1282,Z5541,Z1282,Z1282⟩,⟨(R u60 Z2254 60),Z7087,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z802,Z5023,Z802,Z802⟩,⟨(R u65 Z1703 65),Z5743,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7499 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z966,(R (R Z5236 u32 32) u96 96),Z966,Z966⟩,⟨Z1923,(R Z6587 u108 108),Z1923,Z1923⟩,⟨Z2875,(R (R Z7825 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z482,Z4544,Z482,Z482⟩,⟨(R u7 Z1137 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6912,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨Z626,(R (R Z4828 u32 32) u96 96),Z626,Z626⟩,⟨Z1378,Z5562,Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),Z7179,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z849 65),Z5066,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),Z5769,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2652,Z7597,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),Z4196,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z999,Z5279,Z999,Z999⟩,⟨(R (R Z1975 u110 110) u118 118),Z6748,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2940 57)⟩,⟨⟨Z519,Z4628,Z519,Z519⟩,⟨(R u71 Z1175 71),Z5468,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R (R Z6957 u52 52) u116 116),Z2171,Z2171⟩,Z3388⟩,⟨⟨Z663,Z4863,Z663,Z663⟩,⟨Z1447,(R (R Z5604 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2431,Z7266,Z2431,Z2431⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3974,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z894,(R (R Z5121 u32 32) u96 96),Z894,Z894⟩,⟨Z1817,Z5799,Z1817,Z1817⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R (R Z7683 u52 52) u108 108) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z386,(R (R Z4370 u32 32) u96 96),Z386,Z386⟩,⟨Z1054,(R (R Z5345 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z6814 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u60 (R u57 Z3022 57) 60)⟩,⟨⟨(R u28 Z549 28),Z4741,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1232 u96 96),(R (R Z5510 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,Z7038,Z2230,Z2230⟩,Z3469⟩,⟨⟨(R u7 Z714 7),Z4885,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5622 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2451,(R Z7349 u108 108),Z2451,Z2451⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z762,(R (R Z4981 u32 32) u96 96),Z762,Z762⟩,⟨(R Z1604 u96 96),(R (R Z5647 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2538 121),(R Z7457 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z295,Z4028,Z295,Z295⟩,⟨Z941,Z5202,Z941,Z941⟩,⟨Z1899,Z5849,Z1899,Z1899⟩,⟨Z2859,(R Z7791 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z456,(R (R Z4444 u32 32) u96 96),Z456,Z456⟩,⟨(R u94 Z1104 94),Z5389,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2078 u100 100),(R (R Z6876 u52 52) u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4795,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5545,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u60 Z2261 60),(R Z7114 u108 108),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z808 u96 96),Z5038,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1723 36),Z5751,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7520 u52 52) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z4100,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z970,(R (R Z5240 u32 32) u96 96),Z970,Z970⟩,⟨Z1931,(R Z6639 u108 108),Z1931,Z1931⟩,⟨Z2888,(R (R Z7832 u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨Z487,Z4562,Z487,Z487⟩,⟨(R u7 Z1146 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6923,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨Z638,(R (R Z4832 u32 32) u96 96),Z638,Z638⟩,⟨(R (R Z1389 u92 92) u123 123),Z5576,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2347 u125 125),(R Z7198 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u65 Z856 65),Z5092,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),Z5776,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7610 u52 52) u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z343 7),Z4244,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5294,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6760 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2944 57)⟩,⟨⟨Z525,Z4648,Z525,Z525⟩,⟨Z1198,Z5475,Z1198,Z1198⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6980 u52 52) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4868,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1472 u30 30),(R (R Z5609 u32 32) u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,(R Z7287 u108 108),Z2435,Z2435⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3986,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z902,(R (R Z5126 u32 32) u96 96),Z902,Z902⟩,⟨(R u36 Z1823 36),Z5804,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2771 u125 125),(R (R Z7703 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1064,(R (R Z5349 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2030,(R (R Z6837 u52 52) u116 116),Z2030,Z2030⟩,(R u57 Z3032 57)⟩,⟨⟨(R u28 Z554 28),Z4747,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u57 Z1239 57),(R (R Z5514 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2239 u108 108) u123 123),Z7056,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3473⟩,⟨⟨(R u7 Z722 7),Z4904,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1565,(R (R Z5627 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2461,Z7367,Z2461,Z2461⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z739 71),Z4947,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R (R Z5633 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2489,(R Z7388 u108 108),Z2489,Z2489⟩⟩,⟨⟨Z267,(R (R Z3998 u32 32) u96 96),Z267,Z267⟩,⟨Z909,Z5158,Z909,Z909⟩,⟨(R u36 Z1833 36),Z5813,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2830,(R Z7727 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4429 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1074,Z5367,Z1074,Z1074⟩,⟨(R u36 Z2047 36),Z6855,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u28 Z563 28),Z4761,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1270 121),(R (R Z5520 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u60 Z2245 60),(R (R Z7066 u52 52) u116 116),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z783 u32 32),(R (R Z4986 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1689 65),Z5714,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7469,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4056,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z948,Z5215,Z948,Z948⟩,⟨Z1909,Z6067,Z1909,Z1909⟩,⟨Z2865,(R Z7808 u108 108),Z2865,Z2865⟩⟩,⟨⟨Z469,(R (R Z4454 u32 32) u96 96),Z469,Z469⟩,⟨Z1114,Z5404,Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6889,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317⟩,⟨⟨Z603,Z4812,Z603,Z603⟩,⟨(R (R Z1338 u92 92) u122 122),Z5551,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2318 u46 46),(R Z7154 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z823 1),Z5055,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5757,Z1744,Z1744⟩,⟨Z2632,(R Z7553 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4137 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z976,Z5264,Z976,Z976⟩,⟨Z1951,Z6715,Z1951,Z1951⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z7840 u52 52) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z492,Z4594,Z492,Z492⟩,⟨(R u71 Z1163 71),(R (R Z5442 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,Z6933,Z2145,Z2145⟩,Z3376⟩,⟨⟨Z649,Z4849,Z649,Z649⟩,⟨(R u60 (R u28 Z1398 28) 60),Z5585,(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩,⟨Z2408,Z7224,Z2408,Z2408⟩,Z3620⟩⟩,⟨⟨⟨Z184,Z3879,Z184,Z184⟩,⟨Z882,Z5111,Z882,Z882⟩,⟨Z1802,Z5783,Z1802,Z1802⟩,⟨Z2735,Z7652,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z364 71),Z4276,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1032,(R (R Z5327 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6785,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z540,Z4698,Z540,Z540⟩,⟨Z1215,Z5488,Z1215,Z1215⟩,⟨Z2204,(R (R Z7007 u52 52) u116 116),Z2204,Z2204⟩,Z3446⟩,⟨⟨(R u94 Z684 94),Z4873,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1485,(R (R Z5614 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2441,Z7298,Z2441,Z2441⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z4960,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1595,(R (R Z5638 u32 32) u96 96),Z1595,Z1595⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7397 u52 52) u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z286,Z4010,Z286,Z286⟩,⟨Z913,Z5169,Z913,Z913⟩,⟨(R (R u36 Z1844 36) u52 52),Z5831,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2852,(R (R Z7774 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4433 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1079,Z5374,Z1079,Z1079⟩,⟨Z2059,(R (R Z6861 u52 52) u116 116),Z2059,Z2059⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z573,Z4777,Z573,Z573⟩,⟨(R u121 Z1277 121),Z5536,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u60 (R u36 Z2250 36) 60),Z7074,(R u60 (R u36 Z2250 36) 60),(R u60 (R u36 Z2250 36) 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z795,Z5015,Z795,Z795⟩,⟨(R u65 Z1698 65),Z5732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R (R (R Z7484 u52 52) u108 108) u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4070 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z958,Z5227,Z958,Z958⟩,⟨Z1920,(R Z6335 u108 108),Z1920,Z1920⟩,⟨Z2872,(R (R Z7817 u52 52) u116 116),Z2872,Z2872⟩⟩,⟨⟨Z479,(R (R Z4466 u32 32) u96 96),Z479,Z479⟩,⟨Z1129,(R (R Z5418 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2112 121),(R (R Z6899 u52 52) u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3325⟩,⟨⟨Z620,Z4818,Z620,Z620⟩,⟨(R u28 Z1349 28),Z5558,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2332,(R Z7167 u108 108),Z2332,Z2332⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z843 65),Z5063,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5762,Z1757,Z1757⟩,⟨(R Z2638 u52 52),(R (R Z7564 u52 52) u116 116),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4156,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z984 28),Z5274,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6732,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7850 u108 108),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z515,Z4618,Z515,Z515⟩,⟨(R u71 Z1171 71),Z5464,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2160 u58 58),Z6939,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3384⟩,⟨⟨Z653,Z4860,Z653,Z653⟩,⟨(R u60 (R u28 Z1410 28) 60),(R (R Z5601 u32 32) u96 96),(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩,⟨Z2428,(R Z7261 u108 108),Z2428,Z2428⟩,Z3658⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3883,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z888,(R (R Z5118 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1814 u100 100),Z5795,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2757,(R (R Z7671 u52 52) u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4320 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1047,(R (R Z5342 u32 32) u96 96),Z1047,Z1047⟩,⟨(R u71 Z2013 71),Z6790,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u60 (R u57 Z3019 57) 60)⟩,⟨⟨Z545,Z4728,Z545,Z545⟩,⟨Z1227,Z5502,Z1227,Z1227⟩,⟨Z2214,(R Z7031 u108 108),Z2214,Z2214⟩,Z3454⟩,⟨⟨(R Z700 u110 110),Z4882,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5619 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2448,(R Z7316 u108 108),Z2448,Z2448⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z754,Z4975,Z754,Z754⟩,⟨(R Z1601 u96 96),(R (R Z5643 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 Z2512 57),(R Z7440 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z292,Z4018,Z292,Z292⟩,⟨Z917,Z5179,Z917,Z917⟩,⟨Z1893,Z5838,Z1893,Z1893⟩,⟨Z2856,(R Z7783 u108 108),Z2856,Z2856⟩⟩,⟨⟨Z446,(R (R Z4438 u32 32) u96 96),Z446,Z446⟩,⟨(R (R Z1101 u30 30) u54 54),Z5378,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2072,(R (R Z6867 u52 52) u116 116),Z2072,Z2072⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z593 u92 92),Z4791,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1288,Z5542,Z1288,Z1288⟩,⟨(R u60 (R u36 Z2256 36) 60),Z7088,(R u60 (R u36 Z2256 36) 60),(R u60 (R u36 Z2256 36) 60)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z805 u96 96),Z5025,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1704 65),Z5744,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7508 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z324 71),Z4088,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z967,(R (R Z5237 u32 32) u96 96),Z967,Z967⟩,⟨Z1924,Z6611,Z1924,Z1924⟩,⟨Z2876,(R Z7827 u108 108),Z2876,Z2876⟩⟩,⟨⟨Z484,Z4554,Z484,Z484⟩,⟨(R u7 Z1139 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2121 121),(R Z6913 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341⟩,⟨⟨Z629,(R (R Z4829 u32 32) u96 96),Z629,Z629⟩,⟨Z1379,Z5565,Z1379,Z1379⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7184 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z851 65),(R (R Z5075 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u100 100),Z5770,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2655,Z7598,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4202 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1002,Z5281,Z1002,Z1002⟩,⟨(R (R Z1976 u110 110) u118 118),Z6749,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2941 57)⟩,⟨⟨Z520,Z4638,Z520,Z520⟩,⟨Z1182,Z5469,Z1182,Z1182⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6967 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3415⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4864,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1461,(R (R Z5605 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2432,Z7267,Z2432,Z2432⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3976,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z897,(R (R Z5122 u32 32) u96 96),Z897,Z897⟩,⟨(R u36 Z1819 36),Z5801,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7684 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4372 u32 32) u96 96),Z387,Z387⟩,⟨Z1056,(R (R Z5346 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R (R Z6816 u52 52) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z551,Z4742,Z551,Z551⟩,⟨(R Z1233 u96 96),(R (R Z5511 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2233,(R Z7049 u108 108),Z2233,Z2233⟩,Z3470⟩,⟨⟨(R u7 Z716 7),Z4886,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5624 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2452,(R (R Z7351 u52 52) u116 116),Z2452,Z2452⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z771,(R (R Z4982 u32 32) u96 96),Z771,Z771⟩,⟨Z1605,(R (R Z5649 u32 32) u96 96),Z1605,Z1605⟩,⟨(R u121 Z2541 121),(R (R Z7459 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z296,Z4032,Z296,Z296⟩,⟨Z942,Z5204,Z942,Z942⟩,⟨Z1900,Z5856,Z1900,Z1900⟩,⟨Z2860,(R (R (R Z7792 u52 52) u108 108) u116 116),Z2860,Z2860⟩⟩,⟨⟨Z457,(R (R Z4446 u32 32) u96 96),Z457,Z457⟩,⟨(R u94 Z1107 94),Z5391,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2079 u100 100),(R Z6878 u108 108),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z4800 u32 32) u96 96),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u94 Z1319 94),Z5546,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u60 (R u36 Z2262 36) 60),(R Z7124 u108 108),(R u60 (R u36 Z2262 36) 60),(R u60 (R u36 Z2262 36) 60)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z809 u96 96),Z5048,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1724 36),Z5753,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7531,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z971,(R (R Z5241 u32 32) u96 96),Z971,Z971⟩,⟨Z1937,(R (R Z6647 u52 52) u116 116),Z1937,Z1937⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7833 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z488,Z4564,Z488,Z488⟩,⟨(R u7 Z1148 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6924,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357⟩,⟨⟨Z641,(R (R Z4833 u32 32) u96 96),Z641,Z641⟩,⟨(R (R Z1390 u92 92) u123 123),Z5577,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨Z2401,Z7199,Z2401,Z2401⟩,Z3596⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,⟨Z859,Z5095,Z859,Z859⟩,⟨Z1765,Z5778,Z1765,Z1765⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7627 u108 108),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z344 7),Z4256,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5299,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z6761,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z529,Z4670,Z529,Z529⟩,⟨(R Z1203 u32 32),Z5476,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6988 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z679,Z4869,Z679,Z679⟩,⟨(R u94 Z1475 94),(R (R Z5610 u32 32) u96 96),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2437,(R (R (R Z7288 u52 52) u108 108) u116 116),Z2437,Z2437⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3988,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z903,Z5148,Z903,Z903⟩,⟨(R u36 Z1825 36),Z5807,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2825,(R Z7708 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),Z4408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1067,(R (R Z5351 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u36 Z2036 36),Z6838,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z556 28),Z4750,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u57 Z1242 57),(R (R Z5515 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2240 u108 108) u123 123),Z7059,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3488⟩,⟨⟨(R u7 Z723 7),(R (R Z4908 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,(R (R Z5628 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2463,(R Z7373 u108 108),Z2463,Z2463⟩,Z3752⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37248 ok37248)
