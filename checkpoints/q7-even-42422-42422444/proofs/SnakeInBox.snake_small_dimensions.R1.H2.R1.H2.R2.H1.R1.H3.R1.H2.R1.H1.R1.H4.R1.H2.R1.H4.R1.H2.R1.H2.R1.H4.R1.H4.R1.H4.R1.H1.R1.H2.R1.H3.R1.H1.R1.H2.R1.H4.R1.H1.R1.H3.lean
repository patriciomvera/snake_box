import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s24151 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371864818334892130348) (lf 90117) (lf 90117)) (node (lf 129205167038635) (lf 8781505939988143390732) (lf 129205167038635) (lf 129205167038635)) (lf 14430150867) (lf 1108019663920054450)) (node (node (lf 385055) (lf 9150548930943806783542) (lf 385055) (lf 385055)) (lf 12148170899) (lf 1843417) (lf 1157564758855909600)) (node (node (lf 12282159251) (lf 139654620758136) (lf 12282159251) (lf 12282159251)) (lf 1597507) (lf 8634112179769926238370) (lf 3359079)) (node (node (lf 15100813469) (lf 1103486371706159116) (lf 15100813469) (lf 15100813469)) (lf 129206509461699) (lf 69826572574827) (lf 15704580202))) (node (node (node (lf 1597587) (lf 112162266251316) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 792723701350400036) (lf 3288703013) (lf 3288703013)) (lf 1531270608053633044) (lf 17114800375)) (node (node (lf 5435957261) (lf 139650460008506) (lf 5435957261) (lf 5435957261)) (lf 134152566751380) (lf 17114603743) (lf 3162391)) (node (node (lf 14496825494) (lf 9371981933915436531796) (lf 14496825494) (lf 14496825494)) (lf 55531042086981) (lf 57731273482311) (lf 3482023)) (node (node (lf 1351717) (lf 1103503965234642976) (lf 1351717) (lf 1351717)) (lf 1062963875027697860) (lf 140203907735727) (lf 7822230220953321111580))) (node (node (node (lf 73735) (lf 9371900851529957670964) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 972870984980430890) (lf 7449485359) (lf 7449485359)) (lf 103367511432038939215151174) (lf 140754200477940)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 8120623157) (lf 53332690018385) (lf 3227973)) (node (node (lf 88521223397525) (lf 9150621011627589025888) (lf 88521223397525) (lf 88521223397525)) (lf 125908377182341) (lf 66527500755045) (lf 3359103)) (node (node (lf 15369281669) (lf 134702925938750) (lf 15369281669) (lf 15369281669)) (lf 14027448519) (lf 62129856716849) (lf 131951865233436))) (node (node (node (lf 80999653353768227677749252) (lf 116560447045686) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11216124826914795126800) (lf 66526426882133) (lf 141304358756543)) (node (node (lf 117108525670547) (lf 128657893703776) (lf 117108525670547) (lf 117108525670547)) (lf 368669) (lf 1153045214564909216) (lf 3473749)) (node (node (lf 10805829783) (lf 134700106678280) (lf 10805829783) (lf 10805829783)) (lf 118761216065732) (lf 1071986469458493610) (lf 954862086109429812)) (node (node (lf 8486322024707295297670) (lf 1103512764549021776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 132505178595533) (lf 1153054011731607728) (lf 100067101294636)))) (node (node (node (node (lf 548875) (lf 9150548925446248644652) (lf 548875) (lf 548875)) (node (lf 837765199746654370) (lf 7969849205141493235732) (lf 837765199746654370) (lf 837765199746654370)) (lf 1761491) (lf 2007221)) (node (node (lf 1433745) (lf 9371981917422762115126) (lf 1433745) (lf 1433745)) (lf 12550824099) (lf 14966939803) (lf 3514795)) (node (node (lf 14429905047) (lf 9150621000632472748108) (lf 14429905047) (lf 14429905047)) (lf 13356277955) (lf 1603338648727339044) (lf 3309929)) (node (node (lf 2617548835) (lf 1103500665357533196) (lf 2617548835) (lf 2617548835)) (lf 1679437) (lf 62129856897103) (lf 963886877550231636))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 7453340380972290916390) (lf 97318390292621) (lf 97318390292621)) (lf 1098997070630109332) (lf 17114783975)) (node (node (lf 5436088337) (lf 9150620990736868098106) (lf 5436088337) (lf 5436088337)) (lf 4228309043) (lf 123710025162911) (lf 3195173)) (node (node (lf 10671595675) (lf 9150666041026793046100) (lf 10671595675) (lf 10671595675)) (lf 14295802051) (lf 61029808136231) (lf 3473779)) (node (node (lf 10773348923200854310916) (lf 1103500667102363686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1062963875027648652) (lf 140203773485263) (lf 6863008536317934354460))) (node (node (node (lf 1237127) (lf 9150593965840568942644) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 8781560010671462629438) (lf 11879702699) (lf 11879702699)) (lf 122610110881943) (lf 2105589)) (node (node (lf 12013723795) (lf 131955623329876) (lf 12013723795) (lf 12013723795)) (lf 105015911211163) (lf 1585320401457315920) (lf 3260743)) (node (node (lf 720662262378037388) (lf 9150621013826612281444) (lf 720662262378037388) (lf 720662262378037388)) (lf 12027736546106338197510) (lf 1925227) (lf 3473791)) (node (node (lf 125906229436549) (lf 1103496271069052996) (lf 125906229436549) (lf 125906229436549)) (lf 14966972619) (lf 1657386792661942320) (lf 8412670146501176623132))) (node (node (node (lf 112709673787525) (lf 126456051843126) (lf 112709673787525) (lf 112709673787525)) (lf 11879686289) (lf 123709622509781) (lf 140203773386943)) (node (node (lf 14295474325) (lf 128658162139236) (lf 14295474325) (lf 14295474325)) (lf 105015911309471) (lf 6913040483) (lf 3490135)) (node (node (lf 12819095707) (lf 134703328296968) (lf 12819095707) (lf 12819095707)) (lf 14497218758) (lf 15906726117) (lf 1116991672695062580)) (node (node (lf 11812520100) (lf 134705073422430) (lf 11812520100) (lf 11812520100)) (lf 16174948557) (lf 811091) (lf 9150422824656682041388)))) (node (node (node (node (lf 1106053) (lf 9150620983040286703660) (lf 1106053) (lf 1106053)) (node (lf 1053944579064422562) (lf 747680008495218710) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1728659) (lf 8121147479)) (node (node (lf 1695879) (lf 116560715481146) (lf 1695879) (lf 1695879)) (lf 3557187621) (lf 14899822746) (lf 3260681)) (node (node (lf 10805764245) (lf 8486466160781729382484) (lf 10805764245) (lf 10805764245)) (lf 13624729795) (lf 125909316706469) (lf 3457387)) (node (node (lf 12013838499) (lf 1103489670912180246) (lf 12013838499) (lf 12013838499)) (lf 1495239061920104516) (lf 132507192090855) (lf 1117015861950873696))) (node (node (node (lf 4630683653) (lf 136351522422836) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 8191246172719034187814) (lf 792728653582860428) (lf 792728653582860428)) (lf 1761367) (lf 16577781943)) (node (node (lf 14026940557) (lf 116561923440716) (lf 14026940557) (lf 14026940557)) (lf 3691307031) (lf 17114587351) (lf 3244331)) (node (node (lf 102815008776339) (lf 8855446079352376918102) (lf 102815008776339) (lf 102815008776339)) (lf 14295867589) (lf 131407143297191) (lf 3408249)) (node (node (lf 99517413499043) (lf 1103489672657010736) (lf 99517413499043) (lf 99517413499043)) (lf 6376005711) (lf 9372026984762366017742) (lf 9150422815860589019164))) (node (node (node (lf 1188959098322862084) (lf 8634112153373526245428) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452199) (lf 8191327255104513048646) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061571270) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 104466155389082) (lf 123710025179297) (lf 3391821)) (node (node (lf 87971467526284) (lf 9372063007504822370404) (lf 87971467526284) (lf 87971467526284)) (lf 14430101703) (lf 1630363545428901930) (lf 963856091224653852)) (node (node (lf 11745419427) (lf 1103512763743715396) (lf 11745419427) (lf 11745419427)) (lf 16040845519) (lf 141303419363505) (lf 9150666010240467468316))) (node (node (node (lf 95118293049477) (lf 139650191573046) (lf 95118293049477) (lf 95118293049477)) (lf 1080961229026328720) (lf 15101272279) (lf 1153061708313116862)) (node (node (lf 99516339626117) (lf 128658296356966) (lf 99516339626117) (lf 99516339626117)) (lf 140200551833775) (lf 15772459235) (lf 3440993)) (node (node (lf 14966841503) (lf 134704670638088) (lf 14966841503) (lf 14966841503)) (lf 99740291179273090748661770) (lf 16175177933) (lf 12483354682)) (node (node (lf 1400875) (lf 1071961172301299720) (lf 1400875) (lf 1400875)) (lf 132505178579089) (lf 2007251) (lf 123156845821996)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 891795196571336726) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 8523800631)) (node (node (lf 927837191354318982) (lf 126456320278586) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557072917) (lf 69825498701911) (lf 3326221)) (node (node (lf 10738647188) (lf 9150611997831264501844) (lf 10738647188) (lf 10738647188)) (lf 15235375299) (lf 9003074083391570215076) (lf 3375473)) (node (node (lf 15235080355) (lf 134700241584150) (lf 15235080355) (lf 15235080355)) (lf 114912724082829) (lf 140203907735783) (lf 8633850931400998748188))) (node (node (node (lf 13221601413) (lf 9371864822732938641460) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 8781650069469870669862) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 52232775720983) (lf 8121147497)) (node (node (lf 936845490254913676) (lf 128656551526476) (lf 936845490254913676) (lf 936845490254913676)) (lf 1107989974220161174) (lf 140202699579599) (lf 3309873)) (node (node (lf 837756402579759250) (lf 9150666042126304673878) (lf 837756402579759250) (lf 837756402579759250)) (lf 14295801989) (lf 1108012517094375590) (lf 3506553)) (node (node (lf 11611185285) (lf 1103500667773452336) (lf 11611185285) (lf 11611185285)) (lf 6375989319) (lf 9372026984762097385646) (lf 123155772080156))) (node (node (node (lf 352267) (lf 9150639001836842729524) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 8191291228506517274698) (lf 16040452263) (lf 16040452263)) (lf 9076798002144061472918) (lf 1720444884026638398)) (node (node (lf 10537312403) (lf 136353804124246) (lf 10537312403) (lf 10537312403)) (lf 483373) (lf 123709622460577) (lf 3342673)) (node (node (lf 4228112407) (lf 9372063008604333998182) (lf 4228112407) (lf 4228112407)) (lf 8486466157489704943750) (lf 131407411962027) (lf 819754097288069172)) (node (node (lf 15503581351) (lf 134703462809670) (lf 15503581351) (lf 15503581351)) (lf 62128917192721) (lf 1153054011731837136) (lf 8412526040109193527340))) (node (node (node (lf 774704907479523460) (lf 9150539923744552026166) (lf 774704907479523460) (lf 774704907479523460)) (lf 3691405347) (lf 15101272277) (lf 17249067233)) (node (node (lf 7822230220957683957892) (lf 136355146301546) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1144019321196298398) (lf 15504007363) (lf 3391845)) (node (node (lf 10805829789) (lf 1103464381473275916) (lf 10805829789) (lf 10805829789)) (lf 13758980291) (lf 15906480301) (lf 15033491552)) (node (node (lf 102816082665643) (lf 738667311682322444) (lf 102816082665643) (lf 102816082665643)) (lf 8855446076609906966672) (lf 2023603) (lf 131952938975276))))) (node (node (node (node (node (lf 155653) (lf 8412670155297269645356) (lf 155653) (lf 155653)) (node (lf 102816082649251) (lf 882782499758440460) (lf 102816082649251) (lf 102816082649251)) (lf 1745107) (lf 2040053)) (node (node (lf 81605370723245044590002182) (lf 9150593966940080570422) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12550856883) (lf 16711950553) (lf 3195139)) (node (node (lf 14429642899) (lf 9150539935839179931724) (lf 14429642899) (lf 14429642899)) (lf 4765294659) (lf 1876069) (lf 3408231)) (node (node (lf 123705863938193) (lf 1103489670241091596) (lf 123705863938193) (lf 123705863938193)) (lf 15772278987) (lf 62129856929871) (lf 16107233392))) (node (node (node (lf 1597603) (lf 116560312827956) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8781505953182282924068) (lf 26941055082509) (lf 26941055082509)) (lf 1531272257522401300) (lf 16712130791)) (node (node (lf 3288473609) (lf 9150539925943575281722) (lf 3288473609) (lf 3288473609)) (lf 1098977826827436180) (lf 15101321375) (lf 3293463)) (node (node (lf 14496825492) (lf 8855491114249139077204) (lf 14496825492) (lf 14496825492)) (lf 55530505150469) (lf 61029942616135) (lf 3359091)) (node (node (lf 55528357404707) (lf 1103475378200330276) (lf 55528357404707) (lf 55528357404707)) (lf 936861435992506508) (lf 140203773485287) (lf 8412526031313100505116))) (node (node (node (lf 188423) (lf 8265105214304626065460) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 7969849220534656024624) (lf 7449468971) (lf 7449468971)) (lf 103367511432038939215151126) (lf 1153058410315284696)) (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (lf 20938407988) (lf 53332690018337) (lf 3162439)) (node (node (lf 88521223397517) (lf 9371981940512506298464) (lf 88521223397517) (lf 88521223397517)) (lf 8412670172895966150788) (lf 66528037642343) (lf 3383707)) (node (node (lf 99517413499013) (lf 1103512763341062206) (lf 99517413499013) (lf 99517413499013)) (lf 14966989007) (lf 62129454063665) (lf 136349911810076))) (node (node (node (lf 81000833945388945089052676) (lf 117659958689846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 11879702701) (lf 66526963769431) (lf 140204310388959)) (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (lf 1564735) (lf 1153045214564843680) (lf 3490133)) (node (node (lf 12819112095) (lf 134700240912392) (lf 12819112095) (lf 12819112095)) (lf 118761216065732) (lf 1062978719843958954) (lf 963869285364187188)) (node (node (lf 11879637157) (lf 1103503968992739416) (lf 11879637157) (lf 11879637157)) (lf 15101206735) (lf 1153054011597390000) (lf 9150404810258172526636)))) (node (node (node (node (lf 286739) (lf 9150593961442522431532) (lf 286739) (lf 286739)) (node (lf 1053937981860438178) (lf 882786897804951572) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430134467) (lf 2023543)) (node (node (lf 1695889) (lf 8855491097756464660534) (lf 1695889) (lf 1695889)) (lf 12550824083) (lf 14161633435) (lf 3178761)) (node (node (lf 118209782145171) (lf 9371981929517390020684) (lf 118209782145171) (lf 118209782145171)) (lf 13624713411) (lf 1603336999258325028) (lf 3359083)) (node (node (lf 2885984291) (lf 134699570495500) (lf 2885984291) (lf 2885984291)) (lf 44535388921925) (lf 62129856897071) (lf 1008922873824018516))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 8191210143922015158310) (lf 95119232770189) (lf 95119232770189)) (lf 9002984002601856041108) (lf 17114783959)) (node (node (lf 5436219409) (lf 9150639005135377612858) (lf 5436219409) (lf 5436219409)) (lf 3691405335) (lf 140202833862863) (lf 3309863)) (node (node (lf 102814874558611) (lf 9372026969911710318676) (lf 102814874558611) (lf 102814874558611)) (lf 15369543875) (lf 108203214782563847118798918) (lf 3506547)) (node (node (lf 11611185315) (lf 134701315325990) (lf 11611185315) (lf 11611185315)) (lf 1695823) (lf 140203773485231) (lf 100066027552796))) (node (node (node (lf 1368199) (lf 9371954894725486215220) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 1071961172301643838) (lf 11879702695) (lf 11879702695)) (lf 122609976631495) (lf 2105581)) (node (node (lf 14161207443) (lf 136353669906516) (lf 14161207443) (lf 14161207443)) (lf 102816351084699) (lf 1585320401457315872) (lf 3293511)) (node (node (lf 87971467575444) (lf 9371981942711529554020) (lf 87971467575444) (lf 87971467575444)) (lf 13893165251) (lf 61030076604459) (lf 3506559)) (node (node (lf 8412526040113556504708) (lf 1103500669115629636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040714443) (lf 1657386792259289136) (lf 9150539909450900865052))) (node (node (node (lf 95118293082253) (lf 128655075131446) (lf 95118293082253) (lf 95118293082253)) (lf 16174686381) (lf 14564384981) (lf 1153061708850118878)) (node (node (lf 12147925125) (lf 131956697071716) (lf 12147925125) (lf 12147925125)) (lf 140200551866551) (lf 7181475939) (lf 3277145)) (node (node (lf 14966579355) (lf 134703462531080) (lf 14966579355) (lf 14966579355)) (lf 14497218756) (lf 15906726093) (lf 1144013270459334708)) (node (node (lf 1360036) (lf 134706147213416) (lf 1360036) (lf 1360036)) (lf 14027432081) (lf 1666396739890462770) (lf 112161729380396)))) (node (node (node (node (lf 1204357) (lf 9150638997438796218412) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 7453340372176197894166) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 8121147447)) (node (node (lf 1433759) (lf 117660227125306) (lf 1433759) (lf 1433759)) (lf 3557187621) (lf 14094516378) (lf 3293449)) (node (node (lf 14563860629) (lf 8855401042256591503444) (lf 14563860629) (lf 14563860629)) (lf 14161600707) (lf 1099008066820260036) (lf 3506539)) (node (node (lf 15235063971) (lf 1103490770423824406) (lf 15235063971) (lf 15235063971)) (lf 1495239061920104460) (lf 140203907735787) (lf 94568469331996))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 8191327237512327004198) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232775721043) (lf 16577650871)) (node (node (lf 11879587985) (lf 117661435084876) (lf 11879587985) (lf 11879587985)) (lf 135801968320663) (lf 14967038111) (lf 3178801)) (node (node (lf 10671579283) (lf 9150611998930776129622) (lf 10671579283) (lf 10671579283)) (lf 15369609413) (lf 1108016365720846534) (lf 3424633)) (node (node (lf 125905692565667) (lf 1103490772168654896) (lf 125905692565667) (lf 125905692565667)) (lf 7449747535) (lf 9372026984762366017710) (lf 112160655638556))) (node (node (node (lf 145136138895364) (lf 8855473082258443518004) (lf 145136138895364) (lf 145136138895364)) (node (lf 12819226795) (lf 972886378143219782) (lf 12819226795) (lf 12819226795)) (lf 8191327264458147414166) (lf 1720444884563640414)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 102816283967642) (lf 141302345490641) (lf 3440973)) (node (node (lf 6375612447) (lf 9150639029324633423974) (lf 6375612447) (lf 6375612447)) (lf 15503843527) (lf 1630361895557480490) (lf 1035913685262712860)) (node (node (lf 12282290339) (lf 1103496271203270726) (lf 12282290339) (lf 12282290339)) (lf 8781650092566125297862) (lf 132507191877809) (lf 6715425585324827770924))) (node (node (node (lf 112710479093893) (lf 7896161326730020814902) (lf 112710479093893) (lf 112710479093893)) (lf 1466419) (lf 16711885015) (lf 1148553160883421374)) (node (node (lf 117108525670533) (lf 131956831289446) (lf 117108525670533) (lf 117108525670533)) (lf 140200551833759) (lf 15369789635) (lf 3490145)) (node (node (lf 1318945) (lf 134705073340424) (lf 1318945) (lf 1318945)) (lf 12175328513094792527882) (lf 16175177901) (lf 13691314252)) (node (node (lf 58827831877675) (lf 999907975236206600) (lf 58827831877675) (lf 58827831877675)) (lf 16175079633) (lf 2007219) (lf 125355869110316)))) (node (node (node (node (lf 1335431) (lf 7896026217641687826484) (lf 1335431) (lf 1335431)) (node (lf 3020251173) (lf 8191327228716233981974) (lf 3020251173) (lf 3020251173)) (lf 1531272257522516036) (lf 7986798679)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 3557072917) (lf 53332690001951) (lf 3162383)) (node (node (lf 118757994446996) (lf 8634112170965712289876) (lf 118757994446996) (lf 118757994446996)) (lf 8338874188302428700867) (lf 1099008066820014244) (lf 3408241)) (node (node (lf 12013887651) (lf 134700510019610) (lf 12013887651) (lf 12013887651)) (lf 112713566560397) (lf 132507192058063) (lf 8855211860285916020764))) (node (node (node (lf 11074183301) (lf 7896161325630509187124) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 792726999885283370) (lf 1433647) (lf 1433647)) (lf 48934106488855) (lf 8121032793)) (node (node (lf 1543675923) (lf 136353133035596) (lf 1543675923) (lf 1543675923)) (lf 1107986125593821334) (lf 140202699579551) (lf 3326257)) (node (node (lf 1286173) (lf 9372026971011221946454) (lf 1286173) (lf 1286173)) (lf 15369543813) (lf 1108016365720617126) (lf 3187075)) (node (node (lf 15369347237) (lf 134701986414640) (lf 15369347237) (lf 15369347237)) (lf 7449731143) (lf 9372022478413690945710) (lf 125354795368476))) (node (node (node (lf 614411) (lf 9150666023434607001652) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 1071975465952804952) (lf 16040583343) (lf 16040583343)) (lf 9076798001593970114710) (lf 141304358953199)) (node (node (lf 12147925139) (lf 139652339056726) (lf 12147925139) (lf 12147925139)) (lf 483357) (lf 141302345375905) (lf 3375445)) (node (node (lf 6375596055) (lf 9150666053121420951658) (lf 6375596055) (lf 6375596055)) (lf 14027382981) (lf 131407411765419) (lf 12080021511)) (node (node (lf 15503646887) (lf 1103496271471706186) (lf 15503646887) (lf 15503646887)) (lf 12396716465226540220432) (lf 1153054011731837104) (lf 8633886968994110799916))) (node (node (node (lf 918820095555379332) (lf 8265105215404137693238) (lf 918820095555379332) (lf 918820095555379332)) (lf 12282405043) (lf 1777877) (lf 17249018097)) (node (node (lf 1237015) (lf 139653681234026) (lf 1237015) (lf 1237015)) (lf 1144019321196232862) (lf 15504007331) (lf 3424613)) (node (node (lf 123705863954589) (lf 1103472078054785036) (lf 123705863954589) (lf 123705863954589)) (lf 129206375243971) (lf 8855504637150434525356) (lf 15301640199)) (node (node (lf 129204361732267) (lf 765688909446594572) (lf 129204361732267) (lf 129204361732267)) (lf 1728595) (lf 1859795) (lf 136350985551916))))) (node (node (node (node (node (lf 286725) (lf 9150539918246993887276) (lf 286725) (lf 286725)) (node (lf 129205167055019) (lf 8191327223218675843084) (lf 129205167055019) (lf 129205167055019)) (lf 14295916739) (lf 2007269)) (node (node (lf 1187975) (lf 8486529194683838267446) (lf 1187975) (lf 1187975)) (lf 12282388643) (lf 2040025) (lf 3318163)) (node (node (lf 12282224791) (lf 9150611993433217990732) (lf 12282224791) (lf 12282224791)) (lf 5033730115) (lf 57731139018789) (lf 3424615)) (node (node (lf 15100813457) (lf 1103492968776024076) (lf 15100813457) (lf 15100813457)) (lf 15772246211) (lf 62129856929839) (lf 16644104312))) (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020201997) (lf 972867686445547556) (lf 3020201997) (lf 3020201997)) (lf 117112149942421) (lf 16712130775)) (node (node (lf 5435957257) (lf 9150548933142830039098) (lf 5435957257) (lf 5435957257)) (lf 134152566636692) (lf 123710025162959) (lf 3178785)) (node (node (lf 87421711769747) (lf 9150639019429028773972) (lf 87421711769747) (lf 87421711769747)) (lf 11953868503918561476612) (lf 61029942616103) (lf 3391859)) (node (node (lf 55528894341157) (lf 1103478676735262756) (lf 55528894341157) (lf 55528894341157)) (lf 1062963875027697804) (lf 131407411994831) (lf 8633886960198017777692))) (node (node (node (lf 319495) (lf 8634040095779488186420) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 8781532989073698357310) (lf 4228243495) (lf 4228243495)) (lf 103367511405016791359471638) (lf 136905708437720)) (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (lf 105015911276715) (lf 53332689952801) (lf 3211591)) (node (node (lf 86322065875085) (lf 9150666047623862812768) (lf 86322065875085) (lf 86322065875085)) (lf 1630279) (lf 66528037642341) (lf 3408255)) (node (node (lf 125906229502117) (lf 1103490773510832196) (lf 125906229502117) (lf 125906229502117)) (lf 16040730831) (lf 1657386792662138960) (lf 139648446742556))) (node (node (node (lf 81000834017446539126980612) (lf 123157516910646) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 132503030849709) (lf 66526963769429) (lf 140204310388927)) (node (node (lf 10537312389) (lf 136354475212896) (lf 10537312389) (lf 10537312389)) (lf 69823216705591) (lf 1153045214162190496) (lf 3359063)) (node (node (lf 14966595743) (lf 134700912082952) (lf 14966595743) (lf 14966595743)) (lf 13960265924) (lf 1071985919098699946) (lf 1026919680147488820)) (node (node (lf 11812520100) (lf 134704670769240) (lf 11812520100) (lf 11812520100)) (lf 16174948559) (lf 974947) (lf 102266124582956)))) (node (node (node (node (lf 548899) (lf 9371954890327439704108) (lf 548899) (lf 548899)) (node (lf 1053944579064430763) (lf 7453232285785140805654) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14430134419) (lf 8523817079)) (node (node (lf 1302663) (lf 9372062982216054931510) (lf 1302663) (lf 1302663)) (lf 1482805) (lf 14899888330) (lf 3211529)) (node (node (lf 118209782210711) (lf 9372062994310682837068) (lf 118209782210711) (lf 118209782210711)) (lf 14161584323) (lf 1603338648727093284) (lf 3391851)) (node (node (lf 11208532131) (lf 134700107366420) (lf 11208532131) (lf 11208532131)) (lf 44535388921869) (lf 69826438324327) (lf 1117009264881107028))) (node (node (node (lf 1409392645) (lf 128654940913716) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 855775195645329446) (lf 130303739125901) (lf 130303739125901)) (lf 1098995421161226388) (lf 17114783927)) (node (node (lf 10805715085) (lf 9150666026733141884986) (lf 10805715085) (lf 10805715085)) (lf 4228309031) (lf 140202833862815) (lf 3162411)) (node (node (lf 10537361555) (lf 9372062998708729348180) (lf 10537361555) (lf 10537361555)) (lf 125907840311491) (lf 108203214782563847118798886) (lf 3252619)) (node (node (lf 12148056227) (lf 1103478677137915946) (lf 12148056227) (lf 12148056227)) (lf 5436465227) (lf 140203773452495) (lf 7822239228152575868956))) (node (node (node (lf 1630343) (lf 8634103146174271488052) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 7674755370644922777670) (lf 12819243183) (lf 12819243183)) (lf 135804653068487) (lf 2007277)) (node (node (lf 12013756563) (lf 139652204838996) (lf 12013756563) (lf 12013756563)) (lf 104466155454634) (lf 1585320401457250336) (lf 3195211)) (node (node (lf 87971467575436) (lf 9150639028225121796196) (lf 87971467575436) (lf 87971467575436)) (lf 14430036163) (lf 1630363545429098570) (lf 819740903148535836)) (node (node (lf 1368103) (lf 1103503967650562116) (lf 1368103) (lf 1368103)) (lf 14966972615) (lf 132507192107185) (lf 9150611967044938924060))) (node (node (node (lf 112710479126669) (lf 131953610063926) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 14564384981) (lf 1153061708850118846)) (node (node (lf 14295408773) (lf 136354743648356) (lf 14295408773) (lf 14295408773)) (lf 140200551866543) (lf 7181492323) (lf 3318163)) (node (node (lf 12819095703) (lf 134703730999304) (lf 12819095703) (lf 12819095703)) (lf 1663051) (lf 15906726061) (lf 12214255623)) (node (node (lf 1441958) (lf 891795194289242120) (lf 1441958) (lf 1441958)) (lf 132506252353741) (lf 2023669) (lf 116559775957036)))) (node (node (node (node (lf 1335429) (lf 9150666019036560490540) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 8191210135125922136086) (lf 26941055131685) (lf 26941055131685)) (lf 48933972369477) (lf 8523800679)) (node (node (lf 1695903) (lf 123157785346106) (lf 1695903) (lf 1695903)) (lf 434213) (lf 122059885199514) (lf 3195149)) (node (node (lf 14563942551) (lf 8412724220483030745172) (lf 14563942551) (lf 14563942551)) (lf 15235342531) (lf 1099008066820260004) (lf 3260783)) (node (node (lf 11476983971) (lf 1103500666028621846) (lf 11476983971) (lf 11476983971)) (lf 1495237412451287052) (lf 132507192090831) (lf 7822194192156302082076))) (node (node (node (lf 10000375941) (lf 8633995059783214399540) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 972868785957175334) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 48934106587207) (lf 9372063017957162926262)) (node (node (lf 14027071633) (lf 125358016593996) (lf 14027071633) (lf 14027071633)) (lf 855784546461073558) (lf 17114587343) (lf 3211569)) (node (node (lf 12550660251) (lf 8634112172065223917654) (lf 12550660251) (lf 12550660251)) (lf 13758931077) (lf 1108016365720846502) (lf 3449251)) (node (node (lf 125906229436579) (lf 1103492971191943216) (lf 125906229436579) (lf 125906229436579)) (lf 5302214727) (lf 8855513644349823500462) (lf 116558702215196))) (node (node (node (lf 145136608681990) (lf 9150620987438333214772) (lf 145136608681990) (lf 145136608681990)) (node (lf 16040452267) (lf 999907975907491910) (lf 16040452267) (lf 16040452267)) (lf 9076798002144061571222) (lf 1720444884563640382)) (node (node (lf 46731190509587) (lf 128657222615126) (lf 46731190509587) (lf 46731190509587)) (lf 855786745484361882) (lf 123710025113761) (lf 3457357)) (node (node (lf 2080595991) (lf 9150666050922397696102) (lf 2080595991) (lf 2080595991)) (lf 15503909063) (lf 130307900137643) (lf 1116978478555529244)) (node (node (lf 15503515811) (lf 1103500669249847366) (lf 15503515811) (lf 15503515811)) (lf 1712209) (lf 132507057660081) (lf 98967589650476))) (node (node (node (lf 112711552835717) (lf 8265096208204882935862) (lf 112711552835717) (lf 112711552835717)) (lf 3691421747) (lf 1777879) (lf 17249067257)) (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 860289795624386718) (lf 15369789603) (lf 3514795)) (node (node (lf 53328528793629) (lf 16442523656) (lf 53328528793629) (lf 53328528793629)) (lf 13893214411) (lf 15906676941) (lf 14228185172)) (node (node (lf 90067113590792198824411146) (lf 999917870841004040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101206673) (lf 2023651) (lf 126455380754476)))) (node (node (node (node (lf 1597575) (lf 102266661453876) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 8191327230915257237530) (lf 24741897609229) (lf 24741897609229)) (lf 1531272257522515988) (lf 7986798647)) (node (node (lf 1140957193) (lf 131953878499386) (lf 1140957193) (lf 1140957193)) (lf 99517816152213) (lf 15101321431) (lf 3211535)) (node (node (lf 118757994446996) (lf 8855473099850629562452) (lf 118757994446996) (lf 118757994446996)) (lf 1613893) (lf 1892455) (lf 3441009)) (node (node (lf 15235113123) (lf 1103490771094913056) (lf 15235113123) (lf 15235113123)) (lf 130305886871693) (lf 132507192058031) (lf 9150359765465805717532))) (node (node (node (lf 13221666949) (lf 8265096207105371308084) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 7969849217236121141290) (lf 3288719403) (lf 3288719403)) (lf 47834326425623) (lf 1693419988264484952)) (node (node (lf 1812127763) (lf 139651667968076) (lf 1812127763) (lf 1812127763)) (lf 1107989974220062870) (lf 9371954918370892693662) (lf 3211577)) (node (node (lf 2214830101) (lf 9150612004428334268512) (lf 2214830101) (lf 2214830101)) (lf 125908377247941) (lf 9076870067985174806694) (lf 3219847)) (node (node (lf 12148056197) (lf 1103512762401538096) (lf 12148056197) (lf 12148056197)) (lf 7449862223) (lf 62129856913489) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1071978764487688286) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 141304358887647)) (node (node (lf 14295408787) (lf 125359358771296) (lf 14295408787) (lf 14295408787)) (lf 434221) (lf 1153045214564909264) (lf 3391829)) (node (node (lf 6375858207) (lf 9372063010803357253738) (lf 6375858207) (lf 6375858207)) (lf 14564335815) (lf 1071986469458690250) (lf 12080701492)) (node (node (lf 127005875298467) (lf 134703731245130) (lf 127005875298467) (lf 127005875298467)) (lf 14027448525) (lf 1085498367919390896) (lf 8855247897879028072492))) (node (node (node (lf 918828891648401540) (lf 8412679167994082541622) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 16711885013) (lf 17249018081)) (node (node (lf 10256632915856606773254) (lf 136355548954736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1144019320927797406) (lf 15772442819) (lf 3457381)) (node (node (lf 15100813471) (lf 1103475376589717516) (lf 15100813471) (lf 15100813471)) (lf 15772262603) (lf 1957999) (lf 15301927012)) (node (node (lf 102815948431523) (lf 792710507210866700) (lf 102815948431523) (lf 102815948431523)) (lf 5839167571) (lf 1859763) (lf 139649520484396))))) (node (node (node (node (node (lf 548869) (lf 9371900847131911159852) (lf 548869) (lf 548869)) (node (lf 129205167022243) (lf 972854492306014220) (lf 129205167022243) (lf 129205167022243)) (lf 14295916691) (lf 2007253)) (node (node (lf 1302673) (lf 8855473083357955145782) (lf 1302673) (lf 1302673)) (lf 12282388627) (lf 14967005387) (lf 3482023)) (node (node (lf 14429708439) (lf 8634112166567665778764) (lf 14429708439) (lf 14429708439)) (lf 5033746499) (lf 1603338648727339076) (lf 3457383)) (node (node (lf 1008894837821505680) (lf 1103496267310956556) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1053955576194228418) (lf 69826572574823) (lf 17046757502))) (node (node (node (lf 872488965) (lf 123157382692916) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 7305766428382346068006) (lf 97318390292645) (lf 97318390292645)) (lf 1098997070630109380) (lf 16712130743)) (node (node (lf 3288604689) (lf 9150611983537613340730) (lf 3288604689) (lf 3288604689)) (lf 1499191) (lf 140202833862871) (lf 3277089)) (node (node (lf 102815008792731) (lf 9371999948313946046548) (lf 102815008792731) (lf 102815008792731)) (lf 13758931139) (lf 57731273252903) (lf 3424627)) (node (node (lf 10773132750418740527108) (lf 134701181108260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1062962225558880396) (lf 131407411994799) (lf 9150395794262824747036))) (node (node (node (lf 581639) (lf 9150548929844295155764) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 8781541996272953114686) (lf 7449600047) (lf 7449600047)) (lf 122610110881991) (lf 140754200461528)) (node (node (lf 10403111059) (lf 128657088397396) (lf 10403111059) (lf 10403111059)) (lf 105015911276699) (lf 53332287299617) (lf 3227975)) (node (node (lf 88521223348365) (lf 9372063005305799114848) (lf 88521223348365) (lf 88521223348365)) (lf 12027664488512300269574) (lf 1621361844068098150) (lf 3441023)) (node (node (lf 125905692565637) (lf 1103492972534120516) (lf 125905692565637) (lf 125905692565637)) (lf 13893198023) (lf 1657386792662138928) (lf 9150503880653881835548))) (node (node (node (lf 86321394720901) (lf 125356540198966) (lf 86321394720901) (lf 86321394720901)) (lf 16174686383) (lf 1549291054346977364) (lf 140204310257855)) (node (node (lf 12147990677) (lf 126459138850916) (lf 12147990677) (lf 12147990677)) (lf 105015911309487) (lf 1859683) (lf 3424599)) (node (node (lf 10671579287) (lf 134701985955848) (lf 10671579287) (lf 10671579287)) (lf 14497136836) (lf 16175177963) (lf 1053941277911760948)) (node (node (lf 11812520100) (lf 1103512765085892696) (lf 11812520100) (lf 11812520100)) (lf 15101206733) (lf 974931) (lf 8855274919476792344620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150611975841031946284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578930204834) (lf 8191102048734865047574) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1728707) (lf 8121147495)) (node (node (lf 1433735) (lf 112162668904506) (lf 1433735) (lf 1433735)) (lf 434227) (lf 14899888282) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 8412679184486756958292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 15235326147) (lf 130307497681093) (lf 3441003)) (node (node (lf 11476967587) (lf 1103486372377247766) (lf 11476967587) (lf 11476967587)) (lf 44535388872717) (lf 110620845065368920025317422) (lf 1008923973335646294))) (node (node (node (lf 2483200005) (lf 131953475846196) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 8781505954281794551846) (lf 97318390243469) (lf 97318390243469)) (lf 1098997070629994644) (lf 16577781975)) (node (node (lf 11879456909) (lf 9372062984415078187066) (lf 11879456909) (lf 11879456909)) (lf 4228309015) (lf 14967038159) (lf 3195179)) (node (node (lf 12550643867) (lf 8412724221582542372950) (lf 12550643867) (lf 12550643867)) (lf 125908377182403) (lf 135805726941351) (lf 3375481)) (node (node (lf 15369281699) (lf 134701583761450) (lf 15369281699) (lf 15369281699)) (lf 5436465223) (lf 140203773452463) (lf 102265050841116))) (node (node (node (lf 1188959098322862084) (lf 9150611980239078457396) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040468655) (lf 8191264204709729747014) (lf 16040468655) (lf 16040468655)) (lf 122609976533143) (lf 17181868268)) (node (node (lf 14161240211) (lf 123159664394326) (lf 14161240211) (lf 14161240211)) (lf 104466155454618) (lf 1585320401054597152) (lf 3244363)) (node (node (lf 86321998758028) (lf 9372026978707803340900) (lf 86321998758028) (lf 86321998758028)) (lf 15503777987) (lf 1630363545429098538) (lf 10470088732)) (node (node (lf 10846928735012479320070) (lf 134703328591940) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 16040714439) (lf 141303419363537) (lf 9150620974244193681436))) (node (node (node (lf 112711552868493) (lf 136351656640566) (lf 112711552868493) (lf 112711552868493)) (lf 16174686353) (lf 15101272279) (lf 1153061708849987774)) (node (node (lf 14295670933) (lf 139653278580836) (lf 14295670933) (lf 14295670933)) (lf 140200551866527) (lf 15504023779) (lf 3408225)) (node (node (lf 14966579351) (lf 134704133701640) (lf 14966579351) (lf 14966579351)) (lf 12175202411205714526218) (lf 16175177957) (lf 12214919222)) (node (node (lf 1441956) (lf 999881586956746760) (lf 1441956) (lf 1441956)) (lf 123709085556881) (lf 2007267) (lf 117659287601196)))) (node (node (node (node (lf 1597573) (lf 9372062976718496792620) (lf 1597573) (lf 1597573)) (node (lf 3288703019) (lf 855766399552307222) (lf 3288703019) (lf 3288703019)) (lf 48933972369429) (lf 8523800663)) (node (node (lf 1695919) (lf 125356808634426) (lf 1695919) (lf 1695919)) (lf 434197) (lf 1826911) (lf 3244301)) (node (node (lf 14563942549) (lf 8855446078252865290324) (lf 14563942549) (lf 14563942549)) (lf 14161633475) (lf 1099004218327990436) (lf 3285391)) (node (node (lf 12013854883) (lf 1103503964563554326) (lf 12013854883) (lf 12013854883)) (lf 114912724082885) (lf 132507192090799) (lf 8412490002516081475612))) (node (node (node (lf 11074117765) (lf 9150503893848021368884) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 999890383721447462) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 52232775721031) (lf 2039929)) (node (node (lf 14027202705) (lf 126457528238156) (lf 14027202705) (lf 14027202705)) (lf 1107989974220161190) (lf 17114587295) (lf 3244337)) (node (node (lf 12550627475) (lf 9371981935014948159574) (lf 12550627475) (lf 12550627475)) (lf 15369674949) (lf 1071983720075411622) (lf 3473785)) (node (node (lf 12148121765) (lf 1103496269726875696) (lf 12148121765) (lf 12148121765)) (lf 6375989323) (lf 9372026984762365821102) (lf 117658213859356))) (node (node (node (lf 106507) (lf 8855491096656953032756) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 8781650087062056714310) (lf 12819226791) (lf 12819226791)) (lf 9076770979996205891734) (lf 1720444884563509310)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 483381) (lf 141302345490593) (lf 3490125)) (node (node (lf 6375596059) (lf 9372026979807314968678) (lf 6375596059) (lf 6375596059)) (lf 127008023044291) (lf 131407411962059) (lf 11543830572)) (node (node (lf 12282355879) (lf 1103503967784779846) (lf 12282355879) (lf 12282355879)) (lf 62128917192781) (lf 141303419117745) (lf 7822230229749414133804))) (node (node (node (lf 112711552966797) (lf 8412670160794827784246) (lf 112711552966797) (lf 112711552966797)) (lf 3959857203) (lf 15101272277) (lf 17249067249)) (node (node (lf 117110136283269) (lf 139653412798566) (lf 117110136283269) (lf 117110136283269)) (lf 1144019321196298414) (lf 15772475619) (lf 3375461)) (node (node (lf 1297054836638056464) (lf 134706147213320) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 129206509478091) (lf 15906676909) (lf 14362402902)) (node (node (lf 90068884478223274941366282) (lf 118754235842568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16174948497) (lf 2023635) (lf 128654404042796)))) (node (node (node (node (lf 1335443) (lf 9150422829054728552500) (lf 1335443) (lf 1335443)) (node (lf 3020251149) (lf 765702103586127908) (lf 3020251149) (lf 3020251149)) (lf 12544182333624451366932) (lf 7986667575)) (node (node (lf 3288473613) (lf 136351925076026) (lf 3288473613) (lf 3288473613)) (lf 134152566751396) (lf 15101321423) (lf 3244303)) (node (node (lf 14496743572) (lf 9150621005030519259220) (lf 14496743572) (lf 14496743572)) (lf 55531042021443) (lf 61029942616163) (lf 3457393)) (node (node (lf 8338730055520019054755) (lf 1103500666699710496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912724033677) (lf 140203907735759) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 9150539922645040398388) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 8781505956480817807402) (lf 3288719399) (lf 3288719399)) (lf 52232641372183) (lf 1153058410315284696)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 9076653868811560468630) (lf 1843297) (lf 3350935)) (node (node (lf 1946329101) (lf 8634112177562782056544) (lf 1946329101) (lf 1946329101)) (lf 125907840311429) (lf 62129454243941) (lf 3416479)) (node (node (lf 15369412773) (lf 1103490773108179006) (lf 15369412773) (lf 15369412773)) (lf 14027448523) (lf 62129856913457) (lf 128653330300956))) (node (node (node (lf 42334217805837) (lf 112162400469046) (lf 42334217805837) (lf 42334217805837)) (lf 1369121227842879504) (lf 53332287348821) (lf 141304358887615)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 434205) (lf 1013431976446263456) (lf 3424597)) (node (node (lf 10805829787) (lf 9372063014101892137072) (lf 10805829787) (lf 10805829787)) (lf 14564335813) (lf 1071986469458690218) (lf 12080021515)) (node (node (lf 127005875364007) (lf 134704133898320) (lf 127005875364007) (lf 127005875364007)) (lf 123709085573325) (lf 9445818464107209818288) (lf 9150395803058917769260))) (node (node (node (lf 918828892453707908) (lf 8486466144289054965814) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170915) (lf 16711950553) (lf 17248952545)) (node (node (lf 10671546515) (lf 139654083887216) (lf 10671546515) (lf 10671546515)) (lf 9371806279240076607646) (lf 15772442787) (lf 3506533)) (node (node (lf 10805813393) (lf 1103478675124649996) (lf 10805813393) (lf 10805813393)) (lf 13893198019) (lf 62129856929895) (lf 15436144742)) (node (node (lf 129204227498147) (lf 7969849200743446724620) (lf 129204227498147) (lf 129204227498147)) (lf 5839151123) (lf 1728691) (lf 9150503889449974857772))))))
set_option maxRecDepth 524288 in
private def p24151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33c2464a4f8cf22d32526c4ff16550ec652783b107722932527ca59075e293a5a9c5010c012d461ac8364969f09341384b4d88de129c26e4b4b862a0c4c3004b498b3e19aa5a3c27b053d2d161e68358968701240b68098968318ac33c84a70cdd2cfe34b8062967b15ac2b14b3b89e2144a59cc5670b261582598c2fb16620bf258ec0491639175e2eb85d50c9d2cde04e802700152cd62b8864e966705c417a4b3185060b4a588c24d02e22c42543c171150d2cb62dc85b709ee158a57ec46b08022aea181c303068d2bee2ca809895d302fc0874ad782da01245964a6387a2298a543c25b150d29ee2b3856294c719a412d85b88e87037c0d680248e7b1cf417a473f86120d6239ec25b0cd50f061e083588e6b0fa42f1472b8ad6193a394c66904b60bf2064c01f01920a840e546e98dd217aa393c68f0e491c8e0588ae88e4315b411a46b18d62002a350c30f061a1802021c00b0d42010a38bc25b0cbe0bf2321c6750c850af633c862b094e19aa15ac67b1501015615a85f90579010602080548e23015c56b470b81d629ea030c05700c107de1d78afa839f015c57e40538082014a022c045039d019602b806480b301640fb4349808e0d221b8c05b06e10d1e023834686df016c1b7406380ae018a1c8c3d707210dce02d83728e13298c3e0463f8c0618fa382c7350e4d1bee39a87048dcf1cd437346f58e6a1bea368c73f0da11bce37a86f28dd31bd437446e38dea1b8a36bc6f50dad1c1e39087108e031c8438346d58e421b5237ec7210df902f63a180bc8ddb1d0c38546d98e861c0235fc6bf0db11bae37687088d531c5c37546a78e2e1a9a007c73d001d1a0e39e86a88bd71cac2f541558e5217aa05ec7230bd5003e341800e808702f40218154952f180c54b46478c06191a542c603150914563028514854718241514a6b809629aa0f0c04b03c110a63038428821f012408745138c0a144a28dc6050a35145e30285168a33181428c442f8c0e10ba215c6070855109e3038426885b181c21642a18c120a82152c60905490a7e304829e8c83180c32046458c061912547c609151d297e0258a5e965f19e43274b2d84b62b9a595c4fd00492ca62bc82328c7f11cc312863e8d6b029c12f46af8d6a1aba593c57907410156051805486b301341ac4b25897a2c8e20484929643164c33b86708007028c0014a0d855a0abc5064b1f80420d0a58ec16101312c6e01183429633041c22b4b1786aa115a58ac2550b752c4e24084e4962302dc587c3c301312c361f984e496170fcc2f14b098d861a2a583c48109b91cee05880788e5b1b14366c73d0d991b1e12480988d3f09b404c469b807201ea041c0b716090146041869b0d3e1cec396868b0d8e01440038346960b012c125809896070fb42f14b01806e01fa57fc3eb01312bf601380648d631a3c3584afb80820d2257cc25504212b3601c80788e4b010402a46ab8e7e1c942f546a38d1e1ada005c04100a1000e02080030dda1aac0e7800b000a2b32001c0410d261a8c0014af7849e16ea360c72d0d811a7634e808280c3010404e806100a21a5e347869695eb05a456241f580b207d234cc6d90d7e1a6256ec0af045e2b72579c19504a20842578c46f09c11a2634486e28e671cd43994aef8dd21bd43a546dd8e7e1b72576c1d7056d2bae30b84990cad2ba61cf807c8e831d0c3a08ab695cf0f1404c46ad8e761ab2572c17101311a3e396868e95c7025417f46958e7a1a52570c9170ded2b7e2848acb8bd62b2c37b4add806e01e256dc03900f92b6639686c681fb1aac37686ca809f094c1084003809e000c07e4ad780c2097c34a86b58e7a1ad256ac16305f52b4e1df80988d73029c35946858d0a1ae2568c16905f52b3e12982fa82ab055407e4ac3810e2b0a361c73b0d852b1612682fa8d4b029c0bb8083158a1a92566c0fd009e1a86350873b0d152b2e3a187229593095c15d4ac78e8a1c3639f870c815302a40bb420d84a60832359c25f01061acc562c73b0d351c7e043808905fd1a1e343871e9587022417d4ac18c1a1954498c9310c792afe23087ee85f30f3426e42f785f2024c17b4abd8cee16643364abb8c0e0cc42134197832e066430046898d121ce255cc10905752ade3068656956b039c559c60904f60a82558ca8b00492abe303840108da03a42144aad8c0e09f407782a08e4f1c9c2f546df8e6a1b7a555c6030c461902554c6030c7d2a9e22086db0dcb1d0c3724aa5859e0b44144820a9547007c0108500954301b40c1814c953f094410547198ca617143a087430e312a762648a9b8e661cd43784a998c0a109a54bc6750c812a560c8818f05a52a4e16782d3031e2a46129820a8c8f19f43234a8f84fa0a7a546c09100492a2e0c881930c012a262ec85e3049e2a1e1e88098950b188c3224a83810a02340c34a818c06191a321c6030c42190a53fc093030d29f6059827094f7036c0d8802488b3093c2dc445388b217dc22944db89b6193a269c4d30c9d29e630481bf0a3529de0e481b5004929d62bc8a738be2193a538c255041929be0ca820894db1cc437cc73f0df129ae2988a5e94d30314067814a94cf0f8c1fa809892631cbc48bc7430e81244e489891708c224c2489c46308ca244a532c7c105b62272531c2e10ff1298620284070049297e0ca825103c1) (q (ReplayFast.packedGroup 6 0x32e60978cb7891e17fc1694cb58112022c1058023070d32ce1e88255013132c620180e9085932be1eb84c8995b100c23d842699570a0c15b4a81890a2a025b1c46b084d0146386871b0b8d002623a845280030144000800916c532a62fe8538994f13c42b48514994b17fc15d4ca384fa0b3a650cae90245327e1e582550ab616d264ec62b081212c42284c9b89622f3264cc6790cdd325e01d80f8992b224416d87b499270b6c3db4c0186423002222c46107fa1112648c2df05c21f7a484c61b0c22185c4ac4245816e02cc26f422f815e08bc1384189923e0c844844061804e0182022c189048a0112647c403091d32360b58bca953f13ec01249318c1a24c43294195832a2a7a645c56b09fa0dec2ae4c898cfe31e2159c5370a660acc317810e990f321c460846111c9321e22f8463119516ce0c681e08b6316c404b85b2990b08041194bdb89d22f7c2c38bda8f1f08a4566478b8f1e1e2c23187888f1f1194230878e990717c42f6845a9903050c03d4c7f809a012c317853898fb161c29541cf8712073a63dc4db024131e62b9864e98ef04bc3604c738c5a31ca63ac0bd0e5d2ece277851496cb17ec2fa845695531824327453b89d2141a29bc53b0bea14da52ec60d0ca5295e1be855c94ab15e403b83a886df18a463a400d860e0dba002c00d000a2d9251cc0d302e6046251bc56f0a2528c62bb864e93eb0ff420d46a38d4609824f9c091011a01340248a37097927be026804913ea27bc21d89f28a4b12143228485146218843118a810cf614943bf4a31812202340268049146219d425e8625146f102422b4a31812202345548bb30c4212f2292c091011e0134025851d0b72149451b8a310a4628e2292ca5d14aa149452b4a5d8a4e14a452e4c75809a012c2cc853a98e7012c02482eb05060afa54bc621152d2ed62bb81c5176a0a7a638c04b009209ec15d4c6f809a012c636c4ef0a7131ae2fd85ff033d1b0614182ce875b005c00e802314c210aa192c3ad07160dbc19286c10d9d2d2633b8b4898d3169427b853298cf18b43364c658816178618c86008bbb177432585e096c30dd45b04af196820af412d84a70cf22bc40b18c6388de13745fc8a6698c30f2c2ab8319070d2dc6253867908d213742008b7108a1317e1f78b7709c531762cc8c5b8c5219aa62cc60f0c79315e319860087830d9c1e0836a98ab13ac2834c5382c62fca628c60d0c79313e0a6814b006a01f2626c37d074d312e277851298931b5c37f4c478c661142622c581177f13ac5df854c98870a0407182a2988315fc276854c987f15e403b8234987b0cac19d8024963f004c58f4c3b88f22ec261cc6f50e3930de18e842a957b1b942214a2b8c522af250aca15056228aa23fc47f155130d61908c338bd630c6371841a985f11ec2144c2d8afa1952615c47506aa0d9a614c469172d309e2758508899b1d2c37984cc984b0f541b44c238dc61072610c4a709c11a5e013800b0d2e073a344c6890839307e2f285e9088130760cd819d0c01306e300819d05a5306625e808707f1305e05b83f8982b06240d34c1381d60a92608c169059204e2607c6150ca930360598c0b82c60262604c0b3180f059404c42278492089c529c18f04111d063a0872e946b296c51a852914a53016205844d062a18025fcc04917f1300e2048b82980313ac2854bff8b8e2ff6343873697f71b7c3874b6396c60d1a5fcc04d08a52fde1e7866a97eb14c40f04bf384a602625f8c56b0abd1abe01f802484bf19e4335423d80de08d20fac23d04be1abc0fa4bef847a062c10a805897db059c063810e97d705a4164825305e92fa62a78be785c62f960f882cc97c70bec1638b3097c301dc0a842ff849a0bfa241c4830c8d2f7e274850897bb0ff422f841c97b714b436c86f697ab0ff45ea4adf89d22b7a5ecc45f09322bac5ebc4cb0de61d2a5eac45f15d6107436f874697a7039c1504bd18c4e2f3e33d8640979b10242474bcb818204e25e4c5810ca92f1e12982fc978b100c2134bc38ace193a5e0c0b107f12efe2838bbd8dea1c3a5ddc67b0c9d2ee62b785e2976f02c403e4bb58bfa14625d9c62515512ec62018428975f1b7437c85070bd2106a5d6c40308592eae0e282a2975309f41504ba780ee04bc0a74ba58afa194a5d1c63308b52e8613d8b92973f18cc15c4b9d816613740b28a88973719fc3274b0d8cfe2c325ccc6df08352e5e2008428972b11dc2134b938c66042415c4b91838a2a3a5c7c20105a515462c08550971b13c42ae4b8b86fa12325c4c63302122e1e23a8454970b18cc084846d08a92e0e097848e970313d40124b7f89ea13cc0124b7d88ca107420d80d3063a05441d4817307aa133a5bdc40309191a7e132869e96f3168404c4b77830605ec04c4b7581d210a25b9c25b0b692dc61ad842696df08042af439384020b3202dc18f0415015e02d8057072528a62a9863d14271ccc387439387ae0e4a333c667059d28365098a0d056228a25b6c4eb0aa52dae0568098961f059405a8b0e96d3028c0054b6789ee15725b2c34916c72c240054a13941a284a5b0c4af16bf10242464b5d82ce031c09c4b5b8af20e9a5acc48109bd2d5e066827d02712d563238186969b1804545802509e6072a595c409093a1232224c10f0892048a52cc0c102be050409c40cf8272) (ReplayFast.packedGroup 6 0xb3411e80490096023c3b0423d8d3e08f412d85de9a73096c2ee4bfb8d3e00943acc07504691d3e1ba824517f61d64176874f047b1a7c11e80989a6f04442294d358c561802699c09505f934c61e585dc9537132c54d863c9a5f33944164d2d880634a2695c2c10edd34a623d8aba9a4f0b5c44f4d2585ae2282691c2c110c1348620580249a3f04240044d1d82f2026268dc1db0a6d2df639887390dba1bcc5be4d198dc61bfa68bc3190616144a66ec24919b928a60ce8a289a2b0f2c2ec4d139a0e20c2688c40d0049343e2a18c589a1b17ec2fa84509a170ccc6254d098b0e150c5604d0785be1f0a682c5450b8d340e36f8297083934060dd851a99ff1c3467ec71b0b8933c630a85870ca5248e678892299f70ba415c4cf98c4614ca679c2df0f8133c62c3891a99d30b7c3e2491d8b02163448e48538b0216344294cd9881a1802669c621169132863e187c50f7a16345604c5f975e1cc2608c3e907512fee17787589777180c5dd4a758cfe138a3acc6770cde17b432742458eb209124c7c25318be2fca3acc37906ea01dc3ac8bfb029e0534247841114ea08e40c7803b131d29d653a80b302f21b1a5fdc75906ea0de4096812900ee30445fd8238982329d413486c697f7063c0dc898e974f32840904a758036023c10847598eb201dc1ba837906da04bc0fe8ba71806053424780d3018a04442fb85fb0bfe29d416781631822012c026818105761c5c29e87750f021de43bb8cd317f62f72669c78318821dfa608c025181a00ec11c475986ea0de4669875900ee053c0a6848f018a03944c781791821334e1bc83750eb201dc0968129182208444c78249047200fc1f48a549823006c0c7869f04711d6603b81f9025e07f45d3814d091e031408885f70bfe29d43ac82cf0cee314c0b1804b0ec115462bf8920848b09142a84bd98932132a3a1c6170afa2c5432985390e8e0d1437384408aa3154466c85510e8528a60c78514933f1b8c39c8c50931f084404780248e0b1b9407d84428aa3123c20885ff0bf617c45e681fd059e193c17187050aa219fc33c867d19c60de4672874f004a131416f87bb0f8a1f0c3e087b70a8a11843b4c581158115460f88769131e0b7c3df836d0f720b8c3e287c10f6e2bac5638550931f19d417587a985be1f0c3b5c2c10f551da6171867719c60b7c3dc87c50f6e0a5c5ea476791f623843df80d717aa23523b0c2bb05f91c1624785f10c9e17fc16782e303fa10442fd8bcd06f207c41b687050ec21d9c33e882d106620bc2a885810e0e1d2432a860d0c2e211a3b3c3790ec2131e17184c68ecb1d24575476186da19e433a8ce3105a1d3c01284c5104e33444148831105e209427585450c2228a2382c48f0be2193c2ff82cf05c62f3433f8677098f338c41988270f3e20945ea813d17b1131619f81c70a310afe5418cf285570fa41998364848b131c67a82ab0cfa19e433f837506f20db412282df0e9e1f143df87c10f8613141f7806f19e20ea43dd831d19d109160fe8137055619f433c867f06ea0de40f8836d0e9e131401283ef00de0ea4678803f0472091422e899e85570aac3828b5d15e60dd46698c110c9e17cc2f682bf0c060b5c16f87a88e0b0dd41bc874f03fa04dc3824759810a01bc67d802485570aac3a1448b8b0e303a155c48b06ea0de40f8836d026e0b2c16481fd0c9e17b433782ab0e0b131401283ef00de138c1d480b319f10aae30285ed0c060124025804d0eca1d9c3b487610ed60afc22d84eb0c1a1d643b1855307fa1c3c38282ab0552263a678c1fd026e33c4012833f075133ee1f8826d075233e601f823899ef209c667c2df0f71131e2638cce8a4f149c4984ccf999e33d666c874299e7012408c4cf183fa04dc2628025016e071c11c4ccf826a333c1ba83eb098a00443e58049030e0462677cbbd0a11339616f87be999f33946674cdb8e6218f2667ccdb0f96334c5ae8ccf023133b616d879e99d709542ee4ce98a8a3112673c45d023933960fe813707520de419a874f0049338e41182df0f691d3e3a7875c99c323b466fc2c110cd337612a85da99b700540098211012604e2669c089010e084400f81389733188433747cb818203e23d6c7cb05821eb24d0c3eb066a0ea23d8cb990e1d131e1ba837900ea01bc3d844c583f204d404c44c1898a130426389a09823094c6088169003202623d8ccdb19a51ea63d882c10f51336e66c81f9026a1d3c04c4cd985ae0b7c3d7474f85be1d3a66bc2c110d5335612a85b699a7334c09b874299a71d7401281fd0e853346232845f108d267e418882918fa151441744c5933e13144f14ccf82be061a63ec831105a20a44198c5109d6284c2a947438f3e0b6c40e444982de1122388c1bd0e85032605f80c8813f027c3884bdb8a7e2f6a192c61518f90c161828324983310245c4423f87863062001c23f000511163088444990b15b46424c1580523052606c24d1819308633c8c20961719fc58547358ae21cd23c7c0af0f1d2dc63158b70999b14fc5ef4bf584b22fd2394c1710e51332e13e82cc971b15a45c64c5d8cee3172537c25114dd32d665a8cc300f9332601b81ca998f0e1c201830b085933161c38023062e2e0c1074cc3802a005c660c20b012e0e1a65fc64b0cd619c42fb82c9091d32f6097849099770e1c185831106c9))) (q (ReplayFast.packedGroup 6 0x17f41664cc189ea06bc28a4cbf8c5e180209fc13f080634a409f8403194211ec213830b070e0efc1b44c3585060b9c1664c318b1a33045638c0e953b2a746284b9999822b1c3894b4d84ea30d2514cc550faf30c437f47ad9a2e1e7a3d2c2df1ac51e861358b0a8e27163430a86528deb0c845d746d783b6356a1cac0ad00f108962f685ef0a6504fe09f864b0c9a15cc2b88225072a1d9c37a87991aee1eb43d04395827e15cc2b88a29044a0e543da463f87aa15f42ee439585be04fc2b98571145208943eb87a0844b04fc2b8856f0ae6192c1b6839518ba1e641128ce50c7e1e92112c13f0ae20e54325864d0dea1b5c11282dd0e251e6665c8cc5079632fa389c5730ff6192c3b385730e8508962b8856f0ae60db43ea8829104208943cf8b6d03e232e237ac6211732334c335838718c20c5c24782c70c011b5e09f82df05c22d321cac13f0ae215cc51483950dae1e9416e87988daf15cc68a4395872a0b7409f85730ae228a436b86f48e1f353c37f46f5827e15cc3c946d785be0e5609f85730ae228a42b7836d1ab21e8c6bd8321044a2db410f821b1a890896190870f0e261bd436b8c01044a0e526bdc57110411e8e17087a29af30ba45f94d59827e2d362b987d4957f12643294a298ec232e23cac13505de123c2fb866e8e870b043f0413f8e8604fc6ac8677157d187613a861d01791d9613785e28e8728a409f8743169a1d946ba87b48ecb2d343a1813f0eca19fc6b3879505ba1e823b2c36d0e862d3446387b5025e300c65c848f03e217fc46188c1119a22fc5b682cf0e0e0b8c3b24b818a36145419f8b809aef0b7c4114b4d85be208c3a1c13f14521d0c69d8b4c95ef2bdc2f14d7586ea04bc65c848f0bf617fc54982cf0a32094c1cd820b029a32ac00d8c529ae7144c28d812f1ae317f45494d6f850635b631882ba9ad71b6c37282af08852d3619983e90a2617f4155804d1699311e2048c46969b181419983a90a26146c2fd85f5006e2d3255fcd67157d1d0e3a1813f177635a63fd82dd10612afe6b1879e8e8704fc3a18d5d0e8635645148375027e0db44c78d63025e300c65c848f03e20fec2ff8b6d059e1c3c12986df0416006c6558c530296034c16e8abf083931f61378098931f0b743f947439ab228a41ba813f0e860fb433f8a750f3e263c2f9864e8e8720a41ba836d0c6e1e7c4198827025e300c65c8465091e20940f8819518fa0fec2fb85fb093215043a185351055263e0978cb902f60b3c3ae898e9acf04bc6674cab80da05fc0a64c498c66042422a49a187da137216ac5ff05a92166137826701312136317835508a121160ca8caa906b0fa42ec47db80d22682369c3951892142a31fc8350fb62134428832100be13a41ca86d30dea1b7c283854110b2190c31f845d13ea21126b1c2dd0f2528a609f8a29197235643cf82dd19721e4a68ac2df1a29178618b85e0998714dc0f185dc925f1184232892e998313b42c6854c985b30b42ec47619982330c65a81950ec1333e539848e8ec33314097814d012e02541bf8a8d091e053c552819b0bee04443b04a29827e333c6b18a291acb0b743f64a29827e33045148cc3196a32843d08cc5025e05341bf83bf029e0d0c08b83629ac70b7c09f8ccf0faf0b843eb4d61977a30026afc3cb0131356e3188caa9a2b0b843ed4ccf9ab204fc68a8cc1145232d40f8836d199e356c6aec2dd0fed356e16e87eb0fe6356c3c94ccf8f3e04bc601814d0302333a6adc32116da04bc0a7870f091e034c36f83fb0841345633d8d15070e008c66eccdd0415345633d8d149ab304fc6abc2df1a2f0b843ea4cc1803e00846604a299986345c1c38a2915192fee01b807a847b232c6918822827f08f45fd813f19c5355613582328ed71dac3cf4d539062209c414882110561194190854118be31626a8c3bf09b9351e0ed8538827f04fc6a38d4984d606ec1194d47847a2fec697813f047a2fec1b68d4905be1eec6a387b29a9f1b8c2114d4d8c22236a6a5c2c110e135261b688291042351e190826b046608d40d0805d1a8b300462483949a2b0efc68a4d4384d607ba09fc13f0f6309ac3d84d41837608e269fc3bf0796177a69ec1bb0a2934ee2088137091d1ec60dd81ee8f530efc1c3413f83e208f45fd836d027e19dc62e876717761ea467188311a5e20a44158b6d0a821c3c37a8c55064220823b3c2eb0c5a19ba09fc23d17f6338c09f81f1047a2fec1b68d2f05be1eec3d98b6d06421c3c38986f50dae30041ca81a100ba131e1358238827f2eec1b6823d17f607c467181f9106204fc33f84c70ece04d46318d2f104220a4412832116da0ff423087b0827f0db411e8bfb03e220c467188211052209c3cf882d06422db4232870f0e261b7c36b8423027e0e52683c62f0a65333e4108829104a20b41908b6d07fa321c3d84ca186220f1c1c34767891e17fc16744c7977608f45fd82e30592123c5e685f10bee17ec18b864f070e19fc1e383cb098e14cc6718d07199e119416f87670f7615043de476799c61d9c16f8ca0898f19fc2634bfb825e123c65b8411062e07f41c38a8d0e9f01c4122c0e5029d08f61228cb904790afe3068615129108f61228375196e04d43a7823d17f600443e582be97f709141ba8cb7026a04dc1bc869f17f606ac119423d87da19fc32785f30bda) (q (ReplayFast.packedGroup 6 0x14e26f4caef0885321e2c08c869bab118c4124db581f601526d3c12f15260b4c0ca81ea957b2af43974b9788d62e5a6a9c1ad037a00926a5c63103b613e41a785389837352c419483585fa096c12b8536895f15c441a4245825e09142ff85f9050636145c18493095e12cc6e6808f01120e741c38ca1002e36ec03e814d022e306a691c633157133be1f4881b8ae20ea2266c3210e1e3002122c245099a206c6e388290582365443342459036133412288ec99572b2c5ef4c878a8a086a40dcdb510352d3633b859918ba176c58885d8843733bc38d86f90e1a309c10d8dac90373754699812f1af6321c6d384651baa0914266881b1a4632ac16e87ef0fee1f843f5861107fa13ac5a64cab8eba354c515859918ba0bbc17684b5013231d613783f70bb9206e0978d7b08ca206c16e87ef0fee1f843fc861107fa13ac13a854518ea18f240dc12f1af620b4417881b104a13ac2a283fd0c7a35cc39888210d5609cc6554da79baa09146b44d238cee2cd42f98caa990f09146ea8c86995704bc6ed8a9305a60b3c548819505de06746558da6990f232c45f88230fda231c6438611034a29b42a08545118a232451582eb1a4529b631e8a6d184d378e37c86dd184e378c20e4de78cee2cd22f5c61f04ea17aa422c283108934ce69988269bcb01cc0a8439d825e0de41ce8d9697af2f5c32b4ac785162a4232ccdad158e19626f1c0d303420a8a6f0c1a1053d33be27585c7042e08846778dac954b18945524ddf890a1912607cc0f106536b6275854e9837044422b447398362a42122c12f152e09146d686251806102423984af092632841c38457002e0c2c6dd811106c62edc0a64dad825e13346c285ff0806103c54882d3059e005400d8253090a0d0c3b08d7f1a5212f41e683628ec304bc3b084909b0b04bc5c184931afe36aa122c485048a2eee3138644848b04bc54b839d090a09143128c03081212cc4f98493178e0de46cb439d81ca01cc0a74245952e180c2428245177604bc6f085f70bf617fc16982cf178e0654129809502f235fc2db814d092214d41cd83991b0a0d82122c12f1bbe17fc2fc85fd09262e0c1bc839d048a36b26efc12f178e05e46bf8dde9bc304bc2498b8306ea35fc25e4ddf89220e740a64daf825e36ba6eec3311961376e25a83750921376625c835108a52bfe1ee8afe9ba7374c1d14dd78842346462a4d659aca208a6d2c3651b0b2d2c1ac4d73864228a2266c4cd1ae636946ea88229a532edc587814c899b13346ea8d73104d32d604584bc899b04bc65a8dd5099a35cc6948d8508ba190a6c2cd85025e18146bd8c9b0cea193c6eb8497104220bc40c882507ae187c1fe84c90dde1bc436e86e70836110418e8345090a0d9a6eac12f1ba9375e09787990921375613e8dae9ba705141504dd1812a0fe26e7c1bf151d372e2058d349b8f09f45e94db9837e145a6c5c40b0c011b7e36f8d8b083936be5498a8e9b17034c1504d73851a35ca6c3c49919e135ce2668a971a51356e01c814e9a5313340978d5b092e35fc2928d73178e17e46944d73825e133414186271b0e36e25e3c2d3178e0b3a6b8c33b0a2d34a66c38dc6996b15d41998d70954b11cc322474b86660e82266c74b106236940978d731b961d2c6d78d29099a326c4118465154a125c417882107ae132441286ef07fa1b7420e841b01a60c746dd814f006e145a552c12f196e124466287990122371a266cd29025e35cc6e5874b1ab6125c5528173106620b4410882f07ae13346c54aa59afe0534627808901162a945988cb5164934a63a5882691170b04445474b8e9634a26e6c2fd1549372e0978dca9b870f241c3474b825e1d2c6bd8dc28e9704bc6b98da51ab6125c6e58d331b9a0b8c6b28465181e2adc16e874b0fd61fe43798cae9b9b04bc6e58d7f059e17fc144828b154a124c0478089012e328461e83f9097a11d41b14dcb9b5e15bc51b8db906760cac2ff828905162a341c384929ab704bc6ad849097fb360c5fe8d0e9b93125c2644dc79b7235c4144828b187937162cf83e50bb136f63178dbc9b870b743a14dc186aa341a6dfc6311b7b0d5429c46d58daa1b826ddc14b029e02b403e4db99b5e2a4c28a4db78382146a6dac4b1180536ce19685189b63183c2768c751a1d35ce1998d729b5f17f427a8a909b5b18044f98d969ae715d46b94dab879212f26d4cd970599369e00d819f04060262444c60d0c26183c4444da5866e32c26d1c4ed0afe153a40dc6130c22206a6d0c5390a6607642db4d9f869e14da6cecbed0231366e2c089309b330b3c6cbc289051600926cac28305d618b44224d938492082a6c8c1c10a2d363e325866c9b1b0c2c1c34d8b8b0229725b1c40116c5303e16e87fc97d313b42c68be9181d362631881db09de14d238cc5870e31361e32586409b0b15bc5dd4d718a2635c428d4d838b0e150c2e24d8191ca0b044324d7f812605c45524d0b8aea342a6bec49908c624c26bdc28305d60b3a6bbc28305d60b326bac4851509358e31286449ab732e43b085751ae91b662748ccd0dee1bf448b86d90e6e33c419284371a1d356619b8cac9a9f15bc28d4d4585ba1fd2699c2dd0fe11e7616e879c908b21141664d2985ba1fea68bc63109f61802548c2d315220b3a68ac0971a651e5e16f82dd0f2d3396536863c99a7) (ReplayFast.packedGroup 6 0x13452885270806123c046804900322dd409c87531ade1d32744ce930ef12a0e09d8049150604821ffc3ff0ef23a5423184650eba1ddc3ba86331d11199e2fc85f7025e199c5c143ff87fe3a563bc87850a4a188431287871d2712643bb43ff809601243ae82c10ede18c431680550efe1e1c1718d090f0607b413582dd0ead02ee05d83ff08853a4663c82449d1f11ec5d845278a52149a745ce8b156e0ac46f44a27855e289a746c337146d3a2e0258049141f0abc1568a0e9d130b0455782df0e993a1e02580490bfa17d415d4e8584ee02f2741c27301793a061fe86898d1218f2720c67718cd33a66d681a103e208ca5b7c6dd13e91e463188c708f1b15b45b7478b88621e2c3c6845f0f212f6e67488328c2b18545ed40038562000a1d8c497076137be2b38e4096b719dc6f747ad80ee2d6a3d2c7a50f5913162bc84c49cff15dc6804c4d8ad6313272ac5771ca9011615680449cfb2e6c1224e7b86aa11d41b44e7984d606dc0f744e38cf2138a73bc1b7053d39d631485af0cd939ce2898cc1187939c605a8ae69cdf11e42144b798b3e2de2736c1b7151d39ae1278c0889c712842714af795ee17626c8c10908ea047a637c287050a18c463784ef1a9630f46c88e0e8e831d046284e69812602542db4e6782162d9266cce0f19b1399608082ba9893042462485ff173d398e133859d0bb9398612c85da9cbf15bc19f8db6865f13cc19785129b0336044134d9d9b3a052272ec05503c6145472dc5fd0bea0ae20cfc1d3033d396631885389caf041c0904e5589ea06cc28a4e5387fa37da728c5910b3a0842727c4f51c7d3936012812b1b31392e205831a9b170a0c69149098c66362a32cc9090cb1392611b823904ca084253bc1c914ed391e0b18bc69c8b12745e64e4381d230ea720c5910abd38fe2b785149c7b38442ee4e3b82e20b3a698c3e11a6138e67078c569c6f0f0c25e4e35825a053a719c12d126d315e2048c569c630924127855e8a97063c10743b7861600921d8c3b7076101662a580589c5f17fc1504bf9827e0c6a4f9c9f317f136ae6d584929c5b096c2dd4e2b84f6315a714c37907413896208812d1c4a389e6e184929c4b12342478387025a2a3270fc129091d228616c88a094ef29dc70b8e1e9c4718c470786009c430c2470b444988920462065c2bb0196180270fc0df054133663198cd89c3b14542fe829e9c37158c2cb82089c33037c0124e1784fe0a040124e0f850a383a391c0390e4538560b781209c27040408d4e118112022c2dd4e0f850e0092706c89f05ca21ba621cc43054609fc01248ab915616344544125824a03640bc81489c1718cc20682870c01382603b83a49c0f042402a4e0581ce0a92701c5ff056d011e0c084de8003011c0004dfb8c6a18026f9c89105ca21826f8c1290925376e0868ba28187030c06286009b9b18346f94daf850e0ada6bfc165097934760bf8d1c9af3053408b814e996f27dc0308a069543012404682fb00a924de208848e8cb3183c49b439d89e215b4100855f025e32dc168825b0cd205c4598401d80220074026834306cd05ee32c845d02f60e721efc3cd06d105ee1418245025e05ec55082d315220b3c1ef801b1af105ee09782d3152205ec1018df0873b19641228d7f08ba0f9c1ce4d7f848a19e46ed439d825e05ec5e38dcd011e0e720bdc2451afe05ec26f4d4d869a0da2694cc511a9a18f249dc60d0c2224ea616c1f1185933160978492985b0db42a9488b8112021c17e4857830213923ccc4dd09ca12ac5bb47619116215a32cc6591a5237ec32c467d8c1a1d1461646598f321964122867f025e19f43b082d3198a2f1a6aec24d05f920b666b882c8cb336bc32c812f0f320b3c1718d5d1c0320bc6ffc2dd0ff135766ff8d5d105937fe2a28769181d37f66a9829e97ff16045ff8c508cb319646948dfc9beb12045864d29848a17cc33f8b350bfe34a46fa4dfd8cb237ee2f98dfb0af6193c1228679050617fc0978b830926128c24f84d7070e05346e68017011201f21cec5ff025e0e742494dfb8bfe34a414185ff048a04bc5c1849309463734047839c9a5334a41224df5850617fc122812f1706128c6e680890302313a694c4a11705300e24e8c0299fb1be467e46598f3237d46fd8245025e0b4c6628bc70cb219fc3b0c245025e2a4400a8dbb059e0b4c12981950046006c3b08181093e34a427283870226124c2fb82ba8cb323e409782d3032a07c4548819d00460b3c17182450ec2125c24f8387092617dc48086590afa16342c0853512a9331612280950946331465e4dfb890609126fcc48106d537de30b8de90ca519f62b882450cfe04bc33e801b152137d6122812f059e0b4c1298df1094605ec65e814d07322d626f9c6170c32220233ec12f1ace0b3c1698aa1093e128c5f9447f8c4611fa313c62708ff19f423f4df1848a04bc5488aa1003602641ba849f19792b2e5658ccc9bdf0bb42d0866c9bb706046d3c3e71625086e29f857f04350fbe1f783df01311e661228679025e12841678a910f2a32f46b382ed00361e645508ddb01313616497890f88c6243a66fccdf1051331e0748c2e848b369c6638aaf0489331e6d385ff025e09146c28b83092612d40748cc69bdb01f40a64cc7885a053c1cd8cc69bd718bc3008a9f89f22a7a27dc4fb03aa)))) (q (q (ReplayFast.packedGroup 6 0x6dc11949e988ea048a4e4c32118a919f637c867c938307340f2499b8bde17b41aa8d469333192432685e28f9f0b04431476586a2115a3a8c0a5014626da354cb050a6913561e483d10ab912fe135873488cf1cbc48b87370e0217b42f8832519e20d1424b8450883319243b2809880031174069800102450ee61cd834282bb0d9c1b48ef302af0e7c34d406786b6273a018c0d7106d000606980311b22000430186070c1208f4301860900ce11946c040678c06182414b88308063181c45f80010c06233c23288d8800300040c0849d1ddd000626a823b030211743c480670bda19242f884dd07ce00c41ad869b12ea27644c589e908a20ee404e800102ae056c0ae899b133227045ae82e717d900c603380310832273a018c4bf00ce119c3548691139e25d4018805289ab11740c0875102fa19243e789c909aa0daa3e7c45d030205f43e787510c92272653384dc8f9f1e240be89c909aa0da23a8c7cf0ea12726324804d06b613741e68098897312e45a44941812a192432683c31511247e2f685f102ca058422a4765894a318a033cec70bde17b4033876506aa076429c47658c061d9431d88f48ecb18ec3b2485584b207b23b2c0671de214fc32486030c9a1d9412c824b0bb623f23b2c60303da099c47e44c18b42176a033c45d1d8e02cc31d80668237192432683f70ec902ce2f685f106a211441e1836880cf117476387cf01a6181430186070c1202cc48c884f01ae1f3468e81510236041c77d8099069a02c4036806706860daa059c45d1d8e1f3c06985ed0be2130448f80b306aa115408d81650c06026468e8c751df902ce22e891f06a20d341aa87cf020e113c059809918ea215248fc7cf01a617bc2f686030be2115c2288369020e0f0c77d8d071d463bf2260c45d1d8e1f3c63f84c08f9f17b42f88049009a115a260c45d0bda192432685f11dfe0f3c1a68f0108aa041c0598855098231f42f144c187ee0262059c5ed08ba17c422a810701a6180c260853f013202cc05a80b107ee05443e840b386d61924301864d01321f3c48f8d1d0166178c3e8491f8c06054405c826f0fa11f3e30286490c06181c3268039015e0d0c2f1806d0fa113062f6845d0be2115408380d30c0a19243018607123e1f3c20c809918c634740a8806700da250426080b106862722780ceff01a6113c08f4efd9dfa215630186070c12215429f892901ae216a42ac6030c0e182448f80d710a93bfe2f685f108a20da41e185f10bda114475184b10b713bf63e7853f0fa13bee68e8efa98ff3b1c22e85f10bda0d5422b81071cf617bc63f80d31ce2048a77dc1511de60262763c6031d8d39ae13381d703d92c36324864d16192e7673585d8961b0fcc5858b9d16193be61fb85e29def16747384ef58b3a176a779c0b106d13bc6301860511d91e2632483f50ec7061427247518c0e18243c4875101ae1d8a777c6070c1222fc41280d70f6d3bb6035823894a309745284eeb85d61b5a646c493191a1232774cbaf19b53b9e0fe82d29dcb15f42e24ee38b4614ca637cc6f056d3b860dd8edf8aee145266cccd9004939ae1e88e6a9dbb0df465e4edb8c5612ec3374e3b82d638ea76cc6290b4614d276bc4011dab18cc08484569bd3181c32746578c2e37a432b4ed387fa185c575849908be37a2768c037176d2e162008b84954f27d41fe8aa68a9f16042a74def89ee37ba767c5750a353b3606080c5091d3b2e2c88b669d930de418d4e038bee380a763c63b11b13b1647b889905ca21a2761c5b10b6a0f443374ec189ba02d42704ebf84b616da75ecc1d04113aee0b482c9019d3ae618383b5069136361df8d8c9d6f05ac09c4eb58a223a820fac18b042a07d2513c2b1144d3ace2bb85129d630f1c18883589d133a24249848f0a2e3abe1858dc2877b0ef41d984c88a4f15a42934ead86fa124a755c4a1091d354624f8d5109193aa642f82c110413a9e08481208d4703bc152400b81461a8c0054ea584b216ca58dc03f1636072a751c45108ae05bc04c83f706d13a8601f81ca9d3f192c28a4e9d9c2e009406d82a09d3706fc14f4e9987fa11844cf841c9d2f0fcc6fc4e938ade06fc6608a790a2a0a8c187803d01b60092745c0f515653a262fd848f09260c646e14d6f8c5612c43354b5f8c2a0ab45af4d3f89ee14d236cc5430db134f62be8ac099ff34fc2ca855c95cb0fc45724ce98e021d2266ac1bf168d31ce1c2848c978309640f34b5f89162b846664aa194be079a541c481008d294627586fd0e0e33a42844a3399fe153250ec03f076d286e1cc8bc0940b1bbc3a284c90b7a194a4f7c4b116bd1b5622f83910daa27d23c5c20503f209123aac15f016a2b4a35fc15f02711aee055826107b61afc35d425184a202621a3c3b5060e0d1a3a9c55b19a91d362b684f11a79149e278855e8a4b164c2ed443d8b26157a00cc0430eba00643c282c10ede31cc16b877080872a5c00cc01907fe1d74047804b00920b043b780431541051e27b878c803300643c2404385060aea00cc4850092047c3c38091011a12f43bc8019002210f407c8777093227bc292878b0092286c0258a3302420ac40a08147143a281404e8027008510f6048808d097a3a243bb875d0a4a100c3bc843d15062dd43aa443d8c2e0134025804908c629445198a1b087a3a2c16f804b1466) (q (ReplayFast.packedGroup 6 0x2dc7a74eb589ee3b620c9c1931d693b5e2368ed68f1312043c44fcb849a2b5250dc3bf14351d4e1e58752887b159c21e42518096094232cc6370cb11ebe33c87ae967715a459d44b98c5612e2765c5671d95055e058815681970a1c0654e1b8ace386a724c5731c9138960098e24969b0dbc5a640c980260322715c6091c55196630686589b8b19dc6e24795896e1e526a4c5771a91345e1428d169903100424640ad815a3202558c03b15613f261258c0882cf01240b38a66994b17dc65249a18cfe26825aacb55174d2556274854108c225527e3cc5d166628aa774c32108ca3ba27e2c0ef172d3f0e2588c9d19422dea7e0c25d07aa172a7dfc4e91f1e14fc68c8f6c9bd315cc6f44fbd9e0a09123acc57905961d646cb4fbb8ade3be27dcc4b5169125564aa89f49f6f01ac05c4fb586d61cfc1b44a818cf62a027d9c403198d10ae076833908553ec619484269f5f12040914abd957a18f27d6c3d10b6d335e0dd8ece97371814518495b878a28824aacd190a0d221e6d083c51a0d21b63038b9a90a73e7c52f82cc90a320bc43682c111f91d864a987610b02161c66b88508ec31d84429858d0582221a4a9c95312aa16344ad49538b02161c4a94c1b983624024aec95912be15fc4ae4fab9d3a3ea60758ab29f4f12cc70f4fa5825e36ea51bc333146d33a62748cf119d20c9267ec58119fa31527d1c5630aba09542dc4fa18b0e30e25cecb9d0bc52a460978a909f3f095c0f04f9d82d20bf27cdc4e91ed93e6607381229e8715a47a14f97892e33c260cc4b118313e56258840917153e4e70485fb1d593e4651d85349f1f117c7ac4a7b949a29ea7c6c5d10b9a193a7c5c5fd050e0a1461e8a368f5f18a425585ad0cd51e4e3c982d90f5d3e2617087f09c4301347104b3384ae2cca7c3c5811b593e16314866e8e7b1cf43374f83829a00d40a54f81807600dc0a74dd78642375a690c0c51a413d9e58a8e2d05993d765bf81c51eb9310e0e28c42957319fc5e143578c5e076c55c8e070212362c2ff85f30bfa115422b8ac3079a05c41ab80991c4609347b381e4962f11d458b4f7f8c5619dc3364a578ad6295a7bec0230412083c12a8c8a8a47148c2204f7b89fe38227bcc56d040208da7bbc3d70b893dd623a83669ee715c45cd44c78ae606e42634e738b2619b2063c0c70571130633b8267098136de7398cc116fe30f46db4cfb820a0a0c67d4f718b22051a57dc59715f53dbe70b82a29edb0c842834d7189de35c2608c56b18213dae1aa8d1a9ed313e41ab85329ecf00ec08f4f6584f6348a5acc18516b1376e13d8e769abf11bc0848dd8980f11bc2294a1f8976376a4fec04b04b2357a4fdc3c9180d27e650f89fd13f208544fd4f6387ce0ea27b0c5f70bfe0ae261cc53f09d2171461c85069e8f012c7a34bab8502037c5d54f5f866210ba7aec5770a313d6e2308f5987fa0c8420d4f578bf22f4a7aac12909793d4e0b884bc9ea315b410085629c130df459e473b8c960e8439d83a6981715e47044a3b8bfa17d415b49f38aee06ec5d943ff80320ffc4f94a2184b6302a50fca1f147608745104a1f8446086450f4f4f849e174c1384f4d87322edc00b87a89e9716c42dc83cb0ac53d2613e82a29e8f06343574f4588c6119445f472784aa14da35bc7270d6d3d0e2788518848702dc1214f418ab62be279fc41101a12b9e33585f50ab9090e1278ae680b3090c02c4f3d983a084279dc17301f6046279cc5311e6f0f3c1ac4f3582da043a584c34916121c92357c6a10d5d3cce08282b89b1b0e5c6c64f3180d60542797c67701322de45a483c30bbd3cb613781ee9e4f18b433b82eb0cda164c422410d8a6209641e7810d1e4e0d647588023062a078453d82f30b75349669288329e570664794cf210fa92a262b9826b15113c9e086816d02c63c9623a81209e47237423288c29e43066416c881c9e3f219c17288969e3b1f843f282e50ff9065e225844d032d0436298810d1d6211d4083812102ca057c5e64e0d9c1a240278dc15f02ce04822d9c5b303dd3c6646587c301ae20c25cfce0f173d3c5e083811e9e2b19dc76d410d8a6209641e7810d06b20c5453d85bb0cee04342988259079e0d6401181e10b7618b4789c4b70cdd066616e82d70fc904362988259079e043432585671db616ea086c53104b20f3c0cc8677021906662988259079e3b6c086c5bb0ac617f40cc81e1021a2e7a0c4c18912913c4622f88ca9a7f00fc1a14697813a1a5a1dcc0390c0a181c1dc4997807a03e21dcc30b07711a66080811e887710ec21b899687b71a641ed4ca3826a328a50ac5911a7d283e5078a149e1f0b4c0b482cc89bf05f426f413982fa1382066c0cd027137d60c08df49e0f3c1c0f64f0d86663bea767c3331d9d3c2e1f483a49e130f5c2674b6387fa118420e41f5866e2d8a055c0ab03e912be33b84ae9e0f06dc1384f058af2193a781c5f90bfa14ca780c1db03d93bfe2428bba995317e4654453983b614e42fe82b69dc718a427b8ee29dfb0a0c41a4b818aea2e0256ec3330752146c56e87349df715d42894ef3836e3812778c0dd020611b408f4eef8042103c75bc4931d6e1232672cce518a93b1e114824d05a605a404c4ea387520e9418e836d1889351e63f81fd1b5131fe01281371b3131f61008c8518c708dc057807a9513) (ReplayFast.packedGroup 6 0x17f42fa8b3905a612243354acb8ae62d32560c2eb18ed2ade3048f7294a3159c5a64a4d8bea19aa51ac4fd1b9528b624b8e28943319043c646df87fa118436f4799802219e43cc47a98922103c3d44a118b2619dc590866b0bee17d4316848f17d610f2436c1a1184d1f5e13982a28f2313a430d8aca819f033c24845e58a8a0c842f287828f0f039c5f0478586423ba42f2c5e50bce1f5c28347838dea336a0fdc6771e0a17b4135801b187e063c0fd821115f2094c33641fb802219dc782826b187e17bc2f685710b2639cc67f81fb0bbe2b9433547818af201dc11b477f8d0e29442e3477d8022159c2c986770bb20ac4573855d162217d47394779802218b46338b110cd51dde0088ead026e2e2c1be8567059229ec2b08a8707e21dd603483a48ee708046698f508ee317fc662476f9c6202bc13847578eae0b24756475d87a22c923abc56b06fa38242b084f714c51c3e5c58edd0bf60df47048ebb092119f631585d08cf700447fe8c730049155665e8d670aaa32e2320c0111499174600884a112b6097a2e6c0db08fd138e0c284e28a4b168c0a3425f8942097a23fc0111bf90ffe00881ad1aa613f4800436f89121572158c5670a49064e250867909c102462b6864e811f004465c8b8303fa3ff2046c4f70b46157c3258c5a810b00440788e18809b07142bb8e1c8097071411c404997860912021c3fd1865007618e8bc4803701dc2bc8238803303d4717842c8023006c008808f010a012c78380188037006c3c284850c86120c1ff401b80221e0c00d877f0a86023c042804d009600640f681a104ba09c40dd877d199a1bf437c87370e36343c2e5845d1849006e008808f010a01340258049195200640f68271036e1d7400d8785058235b43b7401b88fe2a94021401180320684008877f0032012c02685370b221e041b7878719521904047808d003600740f68e770f2206fc2e985cd0ba2082c3b788350efa0d9466584eb063a1dc428582e50cf900763ae80110efe0064320804b009a14dc0f685d304d60d940c98e591a55006602581ea802319040258e95012200743b78e870c82012c008801b03d607b413582b103963a343ba867b0e1e120423a80188e1f01340258a348cf7013422e846506d20fcc3bc42b1809607ac0d0804900aa0b8c7438ca5009a31c471581bf0c5a1ddc3be878717be1bdc37e89170e6e2adc6288439086e286200ec0910c82023c046804b054e07ac3ab867b05620bf417a84af0ee60b043ae81bf17522ab43be80d30eea0074274845d0e1d1d5e3ab864081231904025804901220b8c02a876f03d619ec3abc541145919ee0258049055e0ab450840918afa1474026804b009219ec3b78055194a403c048875d20220b743348757174600643d0c5730f41024674380490096329402a857d0c8202440478c711c5619943bb87870b762b042b3846308c21de44368774a0230a34320804d0f0e2b0422e83ff07e60da2807c64100963a562a081eb03da1df413581bf0eae0b743ae4a2d8efa06fc160875c8cf7013402581ed0ba60da41b2831d009607ac32082c10eba06fc23a847b0efa1ddc4aa87748563012c02482b1145919063c2867b09063a54320500d94ae17ec5c54d5b88c227d23eec4e90a7e141a3ecc20705a51e8e01e8d5a8e2f15b41008b8f05a217cc2fe828302e2193c38b878c8f2f1e5c3d187d88f371e6c16f87dc9d7b15742b182551d790e2e1c585c4a01318b4804500b850e2e4a78ac2f31e29402612282eb1ce5137e23884dea00f2bcc1194cd98c22183446d4b658c66115c5b285ff12112c2e2b98b0a9213242466c5005919e1184460500395e608d273ac6791ce940063008ffd88223ff2688cb17081634427ffc18102953ff620780249ec715e47b140c5818a325a7f0cfe11f45256e33c8c9909c2256c26e4ffb9ea20f2c3c64ff990420b7c3d944ff8ada13fc0ff855e9fa306dc15240cd82d20b1c066454d89fa3f421c5c38b0a99368e6878a131b45285e09f8b7a85630ac450b414981b20522714c40908a9256627e83850ac925464ac895f0a7e25424aec2f71b2e2f1a4a9c3271c511d863b08c1a90af192c42b472d92a62572006c00d0e5a0d1a7fbc67f07da3fd62f183a5015e2b32292c6770a493f7e2bb8fdf1caa30f2387c3210e1e3db27f9c5f90bfa14d2566c3a5159a0e820cfc1ff09fe067a7f8c62d094232627f7c1d303d53d7e23d8f5e9fdb0f5c2e54feb86662cea7f4c401172e11b476b8fcf0612109a792c1091e493f9e2d18b669e870ccc7a14fe5837609ac6a78bb902ae08e239ec1630e793f7e7ef85129fc7008400b80f89fbb18cc7ee4fe18b4e2d9a7efcb7f038e146a7eec4571ec2095c6524ac99c1e2b227edc1ab03720092564c63315922e7a7ecc401084d3f5e24e89a0993710242588c9b0c562d7422a4fd59d5222ea7e9c69b04613186630848c9e3f3c7c4774d6f8b2635ba7e8c4ff1f9d37362fc85f30bfe3cf2446c5fd0bf217fc60e8af315f214d230fcdcd0c3e22327e7c0dd01da00924adc0b512b53ef63958fbc99d314fc6744b178c5e2c5a55fc617157d3bbe1bc8eee99ff159c67f4e25803e38920bdc50302f52d365a68a2a801b0ed40064fcd88f610aa5acc3f516b10c0e1d783029ed315e45544e738cee39ca7a7c62f1ed13c861098f209db3))) (q (q (ReplayFast.packedGroup 6 0x2624d0c1fd04650b9e17382e9013103de2b88ff681c703dc0714069874a12340348e1c93370214559453982fa04821f6c67f0ae20fb44d08b9d1d8d0aee064899b05760fcc73184810a720da4780835304de2ce450fcb43024123ce63a80988577352c0ed86310f323bdc064853903b6352c7358f0104d609bc15d47fd9f121ee23e2c7c505c21ff229cc1db0c620adc29c80551fe60f3c08288f29337346c51582f311e7216478042bb857609ac3d242bb8c620aec67d82450132159c59042bb9f960bec08282bb02320394606455582e202620a4c46f021237dc5a084a7057a37647538b59144103260a4855501911c4623584011dae2abc5c28ef11f9a3a9c1a8834d004a29fc5bb81d303d915562a2854111e5109608484751f522bd4782834d16c905260a484751b7e17ec0ed835519523dac4cd8d0d1cce346c2d78a1f1b3202641b48367016e311a0a4c0c90a821514479842502921c4421241498aaa0522212c0c90a82151421288f288833ac41b244258c62076c6a587991e0207ac28f8c091c1e29f413880b70882181c23d812306d6109455844418192151447180c90a8a235c064854503b6297447f84411191297673280c888830ff424c84630c6211042fe8a3b05760b8c07d8ed2888318343188e590a6a0d142be844115de2972742c1db03d5399677585451ca7227416b882e9bef11bc0848ea7030a05f46fb81d700aa362c56281ec9bef11bc533809906a20da26d7c1851441347e23781811d4d34361aa863303b6352c6df8f6b09f613dc7338d0d004a3eb41278367188f00fc0f44c3b893a311a0efc109162e0d542fd8d1f1cb212a40ef8a671cf52bd67828fa91e5e2bd40124b3189fa157257ac0db023d038e0718024819323ac0648f5c8ec7120433c8e8d14ce1d8a4adc3291c11147e318895a8193147c06487119a96076c31884811e0207ac38887991812383c64b812314fa256e126824f1f211e661438e648e23181c2018c3b01ba2ac2374c67912b5147e7b780c90a3e155671c867909021e647468a668a3f03240a4c18103b618c46a58481024604840f580e501b204146068a9f004a0adc29a818f04b605240978b308193032446e4357825a3cfa117c2770c1e0ff411780fb0232034c5ee86db122e3a1428f8a5c845f37dc221851f0dd1032647580c9045e150c5598b470e22352c473414983b6352c780814903d508be2aa85430192225c473863103b6352c0f58f01045e346c1ab8daf056e380c70785f3050a3fcc5588cc90b5e2b0e629815086af0bcc178809904d20b643f9422f9e02076c0f58d4b0c6218ec477835702920adc02a8e031fe603ec663857d11a2230c24c8e5282932b0c1268fcb15ea09c411781491c1d15561418543019218dc473863103b61b5c6a58eeb19f6362c15d82e70d023c040f581011c1e09c4122808b097a1552064c0c911d5211631682eb108918e631c863b01ae0ff45ee86db122e1b942918a5c819303247b94797953e388a064c7971eba2a3c0de8ddb0c120a0c31881db0576032423f8a9f169639623cbc54311ce0a0c31881db1a960aec08081eb1c1e1e5a1abc47506ad3dce7b987ba9a370d4c2d68d1a9e5f3ea47974f7385b6225a7b7c8eb1ebb150c4734f2f9e0a04040124f0785be20a26dfc1db1b7d3c160e981ad03d53bde60481ea8e171c2c14f4cbf9a4232fa768c40b1b3102ae05585c488930a042244b038ae22c0a234c4691fb13b1e33f83ed09c93b0e1b68b2a94eb0e142ae4449830205446448f731da2112453a4ebb80ee053274ec57115513a560778c3a9d2716043bf4b678b4a169c04c4b218b4a31a41e38b6686df164c2b38e73164217e42fa836f059d01266f4860700913a3625681389d0f3b0c33647638ec602624adc95b0cd521161ff88449ceb098c134809894ff022453f4e7183de07b45fd90028ce718a42d186729c9b3f0452a4e3985e239d2717c123023e05e40874e2b82da116a714c1d3004932ce1fe8790802300446594b6580222d92711c011200138760088ffc92b700444ad490980222422688c0111a211536008854c9c3300447f44ab180222ac270bc0111f91383e0088fda9c1300447e74dfd80223f7a564c01115912576008895c9bd700447d54b9d80222e723acc0110eb12166008885894f7004453d4c438022310a6e5c0111f1536de0088f6e9b5300447ae49fb802227ea690c0111a412a7e0088a9e9b3300446f5435780220d5a57dc01115f52b4e0088ad28d5f00443574a1d80222872121c011048528860088a20973f00445cf4d9780223cba6b3c0111d8d106600884189a8f00446a34d538022388a63fc01118fd2dfe0088b7e928300444a04d2b80223bda68ec0111b512c360088b0c99ff0044738475580221d52669c0111d2531ce0088e9c96f300445bc4c71802236da62dc0111c99314e0088d1c876f00441db4c3d802238e253bc01114ed30960088e1687df00441f74c0d8022383a57fc01115fd30260088d5297e700446cb4beb802236625c0c01117012f860088c3c9707004462946c780221b1a5bbc01118112dae0088bf296730044606469f80221a7a588c01116d52c3e0088b7695cf0044587471180221c42543c011150d1c2e008870a8133004404c4a678022299a012c011004929860088a6095cb164c33b878d0402) (ReplayFast.packedGroup 6 0x3bea3fac26903dd1de62b787790b3e1e6c3168e3f1e5a17f404c82f31e65032e74282ab009218b40ed84ef0c0a032c6a58c1e8dd31d8c25586e88ef319dc2ec87790bb512e60248cd5153212e43fa87e6953301240fa8049055612e414686050212364423a81211bb22a6419d832b173e2b2459c8c5303de265c2888e0a953311d40848dd9024236440a48f7506d60d3405a83f91d9e31b45eb82f3030d28c65a082bd05e2357c2da44b98556012433b8f1509721e6c49dc099122709bc7dd47f5809213bc6df47c18212301a3cdc2f10b4239023a3c3370e8d0aae024879b16760cdc155479b98760aac0248a310d5d1d1e23b8b95180210142038c1e8d5f0cdc23d83c1080a2a6227ac5170bf613cc27a8e0908590aae3a389130556150c0248747194e06fc357882a8e8f012466a86af18761e6c155c04905561abc66a882e8d5f1abc2a182ab00921d1c46287c112751d1e35785431462012416e874709e23b843e087f48e8f150c155804912761964469846107fa340c3a38d450aee06ec63881ef0202397447882e3179223da636c5751df631c40808e5a86af03641ab493b9b1218c40ed8c6d079e3afc63746af80921abc2788ee1055637fa489c0490f832cec65381c10ad2330427886050c62076c6368309181a388a357c2ab05ba0b7c3e086af11911f06155804909021fe43e0857703021cfc63846af855628c449d8049122623fc14686af0aee3b8463881011cb6238c46b82e30cad334e23088d6991b17f41438be10a2d310e1b28eb1074130ee15580490c62076c6c48c6d079e3afc024863103b631ba5c3c28317d12d965958ca118751f9e417879b8a8620aa357c2dd05ae1e6c12287e6861b307c50e86af061a0a0c75e4a31821218cc0248605146207040d78d9108ea04846908b65170e0d346068ac918ae2b9c288836a9463042415580490c0a18dc0a4847503de07ac090868103ae28c453e4c1f838206bc012442594c21092025c5770095300628b85fb084d2f5e302803b01b230345bf8c569727022404b83f8895b038c62144259c1239ba155c0490ade31c401082ab084a12b43a68e24895b1094024856f18e2004c1558dcb020203647358119023e05fc03e84ad025635e2256cad51ec212b24adc15712b5109602487b1009210943d2424984160924675451397c22dfc2894aa3804238923b2c4750ec9256e34d80af1c79015608282e900a922661fb835f0246047c53f8b1c8e7f036470947059e8a4012155c56f055631c2223c4471c650aae51b84f30bea0fa4767833306d60aac3cc847503c63ce42ee44ad825a0342212c27b19a50be65fd823485770fc41f0809882e7022c04a8186819318b417984ad0cdd01260648049057605cc149c3f30cfe12041b4836b05f21cfa0b9c1490093012446e82bb0092150446f4049884a03240b9867705760a4c74580490e0a148e29188288e0b150441582d711310a4e149842502e62b0444b82d705b220a46ed87f28de31fcc16c889685271094064817312b60aec2a087050de2231447888d309d618441fe8b93116e3e3c19086e118661bf460081a105262a8a5c9c6770ae212fc55490091e421fd2382c0c9084a05cc25c870495eb1fd416c889895472d1c415470588ea39ac6298ea6884b10943dd80c902e6109416f87051051109615d8541084a237a4adc5670e21109621281730c0e18b420186df03a62a2c0f549119546382a388c62d0cee164c7398aef0bb11bc62318465122110960648173084a0aec2a08677118a1ef423288d30c221bc441587059bb63c9c3c946f187fa18b416b80d711322f7414182eb0ece1b6c15c84970e09109673586771e2a12e423a8ea7030e2ac442c811b06d61f940f78735084a2c6a373c3c30bb11b7e23d8bb112b62f1231fc26b190905ce0b9863f1f662bd431ccf070f75148e16b889682e718fc46e81730c7e23ba0b9c1730c7e1c446c28b930506183c46188d10a4620a431c87bb0cae0b8c63b465787fa126432b452387fa12643078ba901a61b7c5ee87470db62afc37285228c73126431c46578cae2f545eb80d31e7505ce3888b930c7e23bc44b8f45118623440b988290a43376c13bcab50f2508be5b78acc82e70ff424c860f045e09dc0b984cb0dde1bc435586e70a42307a388cc8d05761c440644c8d819239ac6464b938c7e0aec473450b9a32142a31fc541057618fc47b4a2d9c3a125231fc63b0c7e3432388c2831cd618cc38884751b22362c5c98cfb03a62ac41b4836b06a20d3401e82e70686348463a87771c2118fe30682830a820aec06488df145a234c6a98ab5105618fc7d988c48c7f12642a083fd05ba340c3fa86f10e8e09ac264863f157d354e2a082bb0f7a150415d82df1056376c68dc2e10fe928b646f8633021211d45c9812105c605cc5168bd695eb11ec1d6c0ef15ea0ca41d64d0d8a820aec44c8d0d05b61ef2686c899156a0b5c4154cb59762323c7668b5d0d7e0482646c63302121c4423a8d911d4e2b545d0900b1ec2312422b8ae706a20dac62989968fcb15cc34f85e28f271e4c16d82e10fc9311e64783c917092e762048fa6970b100c6464b778bf612325b7c08719692bbe17982f1156111163038a611aa50d161a2844495630f941fb809894bb2dbc3a2491598a6026434f8fb6921f243c48a4a2185e2)) (q (ReplayFast.packedGroup 6 0x1c409384c702da05c40b1813f0b6616ec78787db845605322ddc5ff0bfa2fcc1a7831b06be0482263c39b024e00b43d08071059e2fac2f985f90bfa0d3c29985cf1d2101c603884c6873700b42b9804907360224043808b07ee09b43f285dd0cee0bf42dd87db00de08e411a83a9031e2be41938d468b770e6c0458089005a0fdc04387e50cee09b42ee85bb15de236a487c36906d60d3c1a148db99ea0e6c045802d07ee021c3f2867704da2c2c04485dd0b761d6473d84bd009215f417e813f121e07c448981a111b5244e1cd802d04da07ba487c2cd0bfe12321cdc02d07360f9413587590bba166c73c8d528737012401685730eb20e6c5a68aa1005a1d642b9839b169a354a3acc9f319ae256a1cdc02d1cf2354c016857304d61d6417c81f11cf201242d981a1073615f446dc63719be08f4754882d1ac236b244cc13514590e6e016839b0ae609ac3ac82f903f202643d08e790bba22641c38888913313e41a78fe30a663c0c2fb8e3b11322fe2444c1350fa612442ff8e3a8fa704d42494759805a0e6c135857307d217743e98e2d162a0b4416689530eb11f4e01683e9073639e42b987d31cc602642d981b917e63c3c71d822b027e0e921cdc02d073609ac2b98e708b67350c016439b805a39e46a983e90b66398c1cd80988fa70fa43e9439b805a09ac1f485dd0e1601d42b9874b03563bbc7078b5107360d9479c81ec8e97401c0f4470b84d615cc11c8235035639422d9c02d1cf2354c73c87a11cf60d541f48f75163e265c44c41318042004c68e8beb03f204c404c454b91b611844664447838603ac7a4419984fa1c2c5d4412586aa11d451585ff0013041c71d800880b718ac02d407d8b6607b202dc099168612ec22a402d805a016c2b78dc50cee06642a58c710982004c2238913013201f409244478ade0fa4199874b06ca0dac2238eb08a9700b433b805b0ade37142a58c71098200841c3893b082212dc099849490ff19dc76d8b791efd152e2b783e915b9016e02d8df50332016c1228af50a821bc202dcd89033200b4024879304fa2ea454780db035a11fc42981ed04ce09bc02d82ef10b22de455884b506ff0dfc1a583d28a2724bc48741b58c1e21fa04fc1b50a26008453b402d805a357c2b7809f154631c204fc02d033215bc1f4833306d611d4621402d9abe3ecc0cc8bcd0c76357c0248d8903322c646fa82451b322224016809f047711d46a6402d9abe01246c48e05037a06646c28b191b7e01f46ce81791bea09142a58d9905ee039c09d888907ca2ac442c823b005a11d404fc6f10a82237c462865711a500b64ff8a3d1412290c016821f013d36760738ccb1b3936fe2b88d9f87d2254a6c6cd8d06cd36660248f1f0a823b126c4c1991aa51fce3f987ba9b0b384463a4d538092354a6afc793009206643d2827d197e2a3c13381ad10a607b26a9ccdf0a82346e43482c11055346668d87bc958f04dc5634bcd91de150447b4b5d88122f342468b5d1942114a066c0cd02d234365e582a09a070b6444a40f581ea0064150833906523092675caaf198f03a423d8cc7080e38ba58ccb19037a06b467547a9956204a43d48e1e8b33041c58b41998b3237d40cc4ccb81ce27a258cc29f054a03c46124085810a0a8a0ccc199163216640248ccb17a6381407385f90bfa0a040de8c09069e14cc2cd859d18a6367408c807d010e043a665c59903320d5431784fb199616742cc8b9d156239ea665cf4f1e06332a680c5370bba07645584cfb82e205b42294b198b322c640cc4ceb984a332e04282a096b7217416c87e096330fa45e98e0504fe0a040de80250fa70c9c1a7836483331664122819905823ca20ccc04903323c843e94a2b8c5e0d5458c45998092332c62e8a2b02e2166463a862919d62d6c7dc809899d7317451581711f8e0bd412681ec99971e94024879304fa2a3c5d48cbf152603042ce81d91b3e302265fc27d191b2a3c02d8f9d1525016e13e8a8f00b60b32637c0ef1d1d2a8654481b704d62a8243fc6110c2621fa4adc57304d634040dd8c6f047219dc4ad4c6f8ae63f9217cc2f90465143e2fa850e98db2e145d84c3b894230ea630c63710a130ee0668c98980f06fc702489d9c122e5a0b5c16b09791fce17087f28ff31fe416c889c97af060442b872302a12e566658a9302d220d25a8ce1d0266124a581c67f160511263048bd301ce11247024aef8c1206dc7368a89111a0a7a3f3c2c1105113d6304827d151e2ea40d681bd01b62a7c65f430d8092337a155ca9f0a69032e19b84f480930aac02480cb050f13c42b48ca716763b8466081c109e21814316830d050e388a186c56909e2181418640cb81963354024450f8bf61284630825e8973022c13840cb85562bbc143862d02020ae41758049019612e40e081af0a1e06ec3f34aef80920aac06584b9038206bc28781bb18e2192c57782eb0fcf06643f34aef8c5a3a1c33681d70ef3093c0f6450f8c5a15bc33b8dcb0a2604043cc82b903c62bbc5dc44b980923b3c155862d09721de45ca85fb019607bc0f581d703a613cc5eb8c8d0202396c30282eb1e7a2d442878c07187603047444c3b8026046406880ad046d301e53e811901b21e4a5a8ce7f16a12f5e6388be10aee2d46138808b016e2d425cac1eb03a6323430285170c020cec70e4a99865a) (ReplayFast.packedGroup 6 0x1cc438686f91702332c5e68c271456068470288029703184c7d98705005a18f43988b81197623425c0c6371f66334c3098705005a18f439886dd0e5e0b045ee80d3179a310c5c04cd3847a039c5d48fd119251fc668187f099971b7406980e70582208c5ee8824997722cc37a88be98fb2e044144c2d8806389c6474bcd95f23f443f3432f838a0cba5d5c1a1038a309c43340f3984a0a7a070c0f301c22dfa136c573011209b46e68232970320944108f5b10452dd6726801a954302f45504b518cee3a723f5c7eb05b2223a577c57f1eed2a66139829e94f306fc7674a2b94da13ac67281a1063a090a505c24b03c127062bf877e928315bc53c488d84ba270228dcbab1bf912b653081fd18d50d0633b8de8865f15dc1978e550a360d04256480390061e922e6c27d0b99112655a84488a3f092c28f48878cf23a323c2c4650f09187e308861e909b13cc5c044df8bf22d42254c4a909bd1f8633b8d6e8f03022c4a040c98cf20322279c4f31531131e2b68c7c882f346c47a42b385ba1f82121c781185a1eb205ec02d111a117412184c70f2630fc6038ab517a6039c70286f116b617fc13985fd050206840de84eb0c262dd46138c930dee02f420b84151f32047c5058e2f02f2388473d884d056634ac44344c7911a090c13e85cd1a96131a121c45d036e3bcc7368e770d4632542ff846103de311c1aa8e7b1456090c781488d805a22345778793187e301c55a8e050de22d6c0d0861314d92bbe4468609005a09f42e68a8f17a63a6c011801709f206843df87f314da182c711488d8c1227cc0db8ef31cda2bbc7e88e770d4632547b98a6501d617fc2fe85e5185215e43938bcd064e0d3c44683650636286c11b4c2394da1bfc2f38c2299271fb416c889098c3310c3da4c5b8f560b843f04c4f8fde0b843db4c4389d6310a42ec85d05b61eaa3dcc7b905b62252623cc931125310e1fe8e831bc530fe3fb889b85b2226a3dac7ed05c21ed23d9c7b305c21faa3dfc7f705c21efa61dcc290f063252614c88f05b61eca5ffc89b05b61efa5fcc3271ee92f36240834f064e0d9a108c26304212e165c28387012a2f2c6234b7383b2079e13181e696a317fc61d8eaa807b00f41a14b43961e052a58acdf311992c2e66988c8958b2b140f2486d90da3812443c355110d21365e985fd0bfe11d41aa8e7b1996341c42685af15cd221e31788871cf50b961e28da08157184c31e87370d0e1cc43868a6d09d61da42c08bff0a9e0b940554a3d85de0bb404c44c784fa17345478023002e13e41a784c704fa1824527495785de38ec7c2473d8e7a3262393cc251479131e65f8b9503b21c9a071c3390652038c186ca611cdd046e213842f080a038a016c02d00920c34630830d098e046c2a1895715ba39547708cd71cfe13cc7128be092af342c4f98f2b100612040c0895701b231c442b83f5025e313a56ecd451055200e1228f2a861b236c08dc02d02360c3453b8b0a861b00b456e88030619263e4c788289007200c77988030a8a371c37848038a8a200c2634b0b962a2d0c0168b0b1de6046a5a1c02d15bb2b742634b15861a151458a8ef315f12c562a288039ee639b43f947c990060b843e44b0b848a1fe257cc2450de12b763848e6d14c92b2e6298d9c951313e41a78327081e3b2253bc48103023e62527c6291c45290e23a836b06d208ec7108a3d98e6007c23f4a2d8c9608ca504c0ef185127fe1b5823b06850cce24083e70665255e0c08fae929f120407381811277052c5f6811e91b706fc46d829e925f253c2a0895692270c9c58c445388a6293a46dc5fd04fe0a045f08db88b9b17345d447e5974e05b4090434596c627d4069831d023e0d9c07d8344898f131c02487e50a86346a263c4c713e61e92186c545061921d60e08d7086670ccc1b5487388ea2132266c873099a21d2439c46508c621ca43dc82508c2208a3d4c62909021742229c3e308a61ea2421c46508c2210a3f2c049005a31823dec31d1855040e31783551eea13ec1938335004a040c68847a996822dcc15e44a790ee118443e445387ea0d545a084a7057a11bc56b84528e9720ac16f87bc8e17214c0f545bb824602fc09044c7805a046e024863710a2151466f402d805a09ac08d81ef073706e40d5813194c211ec214847b1f62382208dc02d0736046c09883e9181609ac25f8c3f0bba34c433b8b148263046c1cd802d07d2295419380491596302c03b826b0036177469881ab1c1e04c4385411b805a131c08d85b384d606dc5448af303cd131e08d8dc7073504c6010801318b6222c0108013026204ac145895d05a6058c3ed411b805a0e6c2b9804904d601c42cd84c70112021c04583f700d6046c63a87e5047208d433b82fd035608440f68e1118b614bc298890f00420d946bc82cb1e8d166e135857313e606ec2dd44c79aa600b413584c70bba15cc1cd80711cc6166c04c85b30e9606ac0948e1d1976124a2d9c4c7073600b413585dd0b3632ec2d944c7898e354a2ddc1e714be08ca2d9c8890b65131e31d84c6899b118443d44c7805a09ac26383e5099a02640ec81ec899b012401686370ae609ac1cd874b0342024c3d4812902ca052c0698cdf047a3aa4266882c898f0f94016839b098e16ce13580990b3a07640fc8d011fe6079c1a782d30256383a263c02d0736))))) (q (q (q (ReplayFast.packedGroup 6 0x3432229c57912a60662224c0ab1de616140168033027a02ac2248fc51de618dc42184750f72114c234c6811ed1114e3098a6d03422a3c64d4449954202aa20aceef0e4d055618e88de815702ac3d2813d02aa0ccc019815508e206046108449015618dc16088510fce306c64387d485533cac0bd898e82ab200c055c13d0156084c1c4863705822f32055c13d0af200cc2248613005a18dc234870b08e221443f384eb0cfa306c0558e930b021d2432a82a902aa2bf411e841508a51c2e2bc86130c7220ec57e87590c7a339439b831d18561dfc2bf874a88d304f42bc8033089200b431b807708d211c40c08c2110a21f9c2c1cc1b07ce3a8a234c033155e04f4309802d0eb21f9c31e8a131455112622487a5089204f401983d9100511262cd8033027a11242388fd6889311a40168033027a1124309802d19ee338c232863d0b061cc2234c03315fa04f2224caaf07b22e745b0869f0036068422443d988e20f62224c6130eb229b43f3413d806604f42388b2b0fca11a424e870b0cfa0db42248a09005a06fc3da87b30e121f143f98321188912760c080e702a211c4595849d1e9a011a224c033027a1f9422484710cfe12745ae8b2b093a32842708d3717511f9623487a5027a00cc2348c031e551c2e24e8a8f16b911a64368469006604f4238849d1cda2d72234c86d08d204f47fc88930c7215dc3f289f30582207463881bb003e0a2c385489399c600cc01683210f4220ec229cb2b08a60db46228bda90db3bcc09e803310da22362bb818113d20364638486d827a00cc01685228faf0f5454145239bea11c40c08c2118062cac24e8d250a46394c1b68a8309d616041ea8a3288d304f40198469063a2dc45578a090c0e00b45ed87d7066e18e241dccf3105d1f5e1608c89105e3b0c622413d827a1f5c41d883d8f261e943fe8465155a1ed241dc13d0fae09140198aaf192611943f847d790761f5c09e883d10861ee62328e6d0f71210e7368c94907b03bc7e8483b827a1d643eb813d08ba00cc0168637058236047548ef1107637f43f3483b972e3f0c5e289a110660c7441783d719f91f9616b8cec8faf3bcc0198aaf027a1d6631b8d8108ca08f2236c6770cdd09e65588914827b11b409e82790eb2373c3c94759827a200a13cc46d180e09e209ec46d0fae0cbc3ac8613005a18f409e87308faf184c016863d0eb200cc23689f30e9611d47fc87370d0e00b40dd82a1144a0a544138aef105d1d66236851b04f311b455182788e8f1a7c776809888db1d1c236875915f21fca3acc613005a1d643d987930ffa29b43c281a10f6a03bc7a447598c261d62236c7d700661d1c016846d0b0b39b47b9446d8c2618f43988a6d034211b45478c3a88db11b42c247d79de61d1a3acc02d0c7a1cc437c886c8e8f00b43a387588f0f338c3c18ff88eb3184c31b8d810fce08f47748ea88e8f00cc5578613005a18e4672831d195918060c087868b0b03bc54c8c3689bf13bc52742818bfa0a0413f8519065a0cfc01243d983023b1a150c9f312b509e66fe8802815b210c41d8463107900ce05688db006600b413c82a0868b137c30042a18c2618dc160823d104a118431e87310e5e1b743728481068909e60198747015b0a84056827907b2234446183fd08c202f4473858511d636c41398e770fe51a7636e83fd16c61aac06987d687b309e405682a10c2600b42c283d90d3a132c398863d08c21fbc46b80bd0436234a34ec8c90fda02f410d88c487b300b434e84cb0e6218f423083d889971be42658c2707fa06845478c468d3b13ac01688c9017a3f4473681b71cee231406d85ff0afe1a74381871b0a5a22342e3469d8e1a31041b68eb68b0b02b401980bd0525132e27586f90d56309c1398de088533ac41b14279815a3a5401940ad806600b431b80ad05821f9c11e882507fa11845148d73063a12047ea83e706d502b61508033046e02b43d2423788f210a4091811f080e05f408740ad85820a8401980ed026206ac076813100461e7c23c82db103a351c0fe8d2d080630b43f280ad046e08c43258d51167104f636e81c5176a2a3c152831d01a6108c64a4033854200cc30988db005a31bc382863d0e621cbc13c813d189d09e6382827907b31edc73682db112509e6016863d0e621b747e88e6d01a62d8c64a413d98c21fca019c2a10c2600b431b82c11b021e7c621863d0e62160c42882e105b61f5440e80331dc206ec4f98e5503d617f4429403385822094309863d0e621ce437982e10faa1b7437c87370eb61d7c31b87e709d63154613831d006632b411e8c7d17ba0ff418f857901aa04f4355877f099e132c13c83d88b070b043cf802d0b061f9c3ac88028b071be461382e10342350c3ea43d9801e16142c1849b07b21a7261bc4eb0df21aac62a83fb186d310e6ea88269343037436f8023170a24ee011826b1c1e15cc4d042a18542060462180e71275310e16082a10c2600b44128b818c6e2e0467580d3047a11847404b81830224ee240893a91bf06845ba48cf91d6366c47742a18c263ecc5c0802d0c6e23044678d8107fa039c15082a5017a301c13981a111be23742768caa979b3f5466b87d49703184c7d98705005a18f439886dd058218dc6698b81179a310c28d8824988727d418e8e7e979b301c4014b818c263ecc382802d0c7a) (q (ReplayFast.packedGroup 6 0x13e403d860b1cda034c54781a10dda232c21186e10dfa14344764053881e256410287d3013101363c9804d00a5012e41e81b701e615dc2348e7704fe17e42ff82110095014e3c98e770bf2377c3c981b71a86069c3c981b704260bdc1468481092a00cc70680531cee20f41728726892b1e4c73b883d04fe2052234cc630465069e3c98e790f2611a43c981b71cee09fc10982f7107a0a3424a803304da38342c280538e5a16c451189f10052014c3468683034e30540c58a2f14be28fa2c2c793036e125473b827f107a09b45b987f503d61c9c3858e691f5a27f406744958f2606dc6a1883d0f2615b43938fd101a606dc3518e770bfa17fc1c2855d0b6a3e8c04a83d10b0a12522dac56d0aba15f42d2834f03de1fd418d825d182e179c18e823b08ba3dcc42f87ab0f7e32546238c290846187c37086db0d0e245c2e486550b69217e7068b1508461b843438d0514c9217624083f313fe0a4a421c0330fc9105641e8414905b0a7c13f882c907b06f460941739aea121455282b50f7a2e9c5aa8173016a3ed2416c1ef141607aa40acc730fef00841c28e1d1d6d1f9e45282d910111f9645382d9101d1ebe3d788048fa31c243f987b30bca1ed2352c6a512a11f2617087c28f7f24a44a2893917aa257a3dec0930eb201f23dccab10bb11ebe16c88a28f57299464a85e518511dfe2b38e1b0ab91d66049808704e11cce6c9819503d91c4e40a82e10fa10b962fe85f9069e1c2c17283688e170d3c78146ed8c7a1cc437c86dd0a1a108c3e446a5925e150c2a2894a8d3b0dec59e456589fa159233ecdab091d18061a786a106cd179e1fc890e8b970d3c18a8dfa8b6b0f5c4a3445b902a0b64456445188b6044c228459b86f61c9a2c1c0a50e49148e7a5855e89c719042af404b8aee012a03dc60904fa388a025c2a501d62a3c30480f3009608cc03d80891e79132e51389ec894f17f418d449d83e62012236c09715c5114e12785b487df11bc5b243d98c5a174219ec4ed0b1a1c4c21b852a865b18b412f42b381921ebc71c83ef09c60262154c60f0c22234a121c62d08d906666c881090c660a0c6c582d303a609446908764806700cc435824311b60662121c033046e00cc2298243055222340cc42a980660acc62d82a9009a0662136c26d00f63922159c2a9129e090a154c243006600b42914237856620620dac2590cd906660198867048606d415482370066066419e8c5b1cda21720ccc243006600b40cc849d18b5066627584710c12218442f832d06421bdc48b86ed07b2217413e84471752066406d834d1da221a45f48c9d10e10f660c080e71c0a05440d0805d1d861b4a0dac2a9046e00cc01681b507b221f443b84a707fa02f431e88850e6213b4355869d04e606dc5e98c5a87b30f641548237036a090c019802d067a218443184cb08c2336a1ecc03310ce00cc15481b5046e090c01683d910ba21845d4886310be034c1fe8dd687b306040738e05029606845f68ce714d90cf6300817b16b50aa611b8637047a090c019802d067a3aa4291824308e2337c019802d0c6e114c15483d90cfa15e403b858310a1148e43186111702114a19eccdf13921bfc22986e31eb6148c431432d90be2724430423784860cb40778a09046d0cb6019832c865f0f9c6fc432d99d6114a121c243065a00cc2e5432d865a00cc197432d8066090c196802d10c2219423288671de621745478ba903422eac0698c22865b090c352832c865f1c2c62d424384860cb466b8802848718dc197823d0eb2337c1968033005a090c398863d18b2179c3088d1b14521ef4431432f865a00cc2cd833d19620cba2cdc32d006618dc6c0873308c6166a399c32d006600b412187310c7a18442cdcafd10c5090e38686f910ce200c2758c55184e0c740d0824308a50cb619680330b36172e2e58c5b172221722e5c51b0e15166e2e5832d006600b440188650efe3aa44f9859b1a361c743998c588eff21942328860836b02f40da45cb9ab20cb22cdc6370b3627cc4288aef1a350cbe62d832f08a7114c40c432d806600b42e5832d0efe2ab442e477f90ca217c433878510c10cb6019802d06591c2e1228b5a865b217c19688668b9700cc016885f10ce2064196845385be1eaa196c8650f0a3ecc4304033865a236c01988e908a61efc01984530fee172c0bd889a8d4b03bc7af45cb806622e419684530c2600b42e58e95118e1e0c23088d5093a1efa2e5c613005a238477488c7155a30fa229c45300660cb47368bfe899f1be436e85070bd21082262c465099d114e779832d806620b20a9c3d71eee3c2465785cb077a09040a986a4838b11843c1413d918e02ae1fe8b7c806702ac09e8a79006604f4055832d038a114c1f384a90e15114e09e81c5006602ac595840b86f217320e2c32d038a102c3c9444987d20daa205c32d006604f40558fc5038a184c016827d08920a7c0d085cd08a6102c1bc848d092e131479188ce898b20f453644538c5609f430485cd18ca27ba224c0ab065a071409e8ba901d618242b8864f0b9a0de4193873a865b02ac09e803317a617f458c8327069a0de472541c5827a02ac22480f3838a114c07580db1b520cb40794453838a15e415184530bfa36ca229c1c5054636dc2fe84c4889302ac019813d08923bcc1f384a908a61c2e722858596ae) (ReplayFast.packedGroup 6 0x2342af8b331b1d0dbe01983190f250d8623a8c9a853b0a743f886f119261e143f54349894234ec33d431980120d2418c434f80120d261b782ef05da164c2b386770f710c660b5800918b62ea406986130fe61c242a2827d0c121ff42e68aad146a1ed47a28e81189d0c4e2c884f71b810c463e487fa8417024c1058f0e843723e410d87fa85cb0cd41b542ad859a3c3c17e429d8ff2151437841e99cea07a207ac0f50ff509ce76c83651d623cdc1e78023062a1dfc57b422f86421f1a10fc0b5163908467188270841f38545d342099c6e08ba006ce1d091d00260068a77001105ae0268b1881eb0b6444f400d8012003413e8b191cee0914026c12f0033103c1c28492801b002458c804d001a0a742d9800d01ea2a0400c40f58656250200cc009009a003414e8023041e0ab4104803318ea03d41938adb00320bdc51f8a01043e1fea07ac009009a003414e803301ea0ab4011820f041236fc17b87e5042200660b5801904e508465228a3f04220c843f542ad809a003414e80331502383214ec56709fa29d2139c2d9102105ae45588ae803330fc2c688a1102d003600c8327009a0064004829d04e600341bc840f092605ac2468129069612f2006cc8b00660bdc1a68aa500190a76004804d0032322c0198e0d154a0a7402983130696124c7aa848c853b322c0198e0d154a05ae1bc840f092612340b581291c6e374a006cc8b0e5a291c1c4843106f200345244211924a1274451407f84222474491401980123bcc00c807f069a0024029834b06261ef425e848c80ff0d3c00cc009009a01fc00c8273053a0ab47ab8644855b006403f8009009a09cc242829d8042008c5f0803305ee38343968a4b1de6116c3f2853f15e909ce004804d04110066004801902d62f4a0c4c2ad0c2905ae2ff84a68033013418c830b003233e41b283bf182e2e4c03e401980120c2c00c831906da01fc019804d05ee18247068db904121cb40b58a45149606dc0c486a5144630c4282894c84131c2c5e9416b8d0215ec327407f802e013401084fd070a15742b685650046082404b80930cf612f45c98a42809b002458c804d06260024029834d02d5014e1888b18809b0024026805300fe15c455485cf12260e8203fc00916320024026805300fe09cc2d886231556192c19385b107422c641e284f91b4109ce48987ad04ab2c6427e81739efa1a7203fc053009a1824340872b0b6201fc0048913009901fe0048b190046005c27c8e1d0635014e004804d06f22c62026c04d00fe014c5e785f70c4a05ae246849307a205aa079c089011616e203fc0091de601fc7cc836902f23b6442a8cfe80ff00245e985fd1de6013413f80530efe00cc60385ff04e6117423d847510861ebc3f3861f07fa03cc18e8c3309d630fa029c0091de601fc0048bd30bfe3bcc026847500a632a40ec81731f5a12320b9c00917a6039c779883d02e62fb46dd417380a6046465481d90b4a314a0a8c4fd0efd03ce18d8b188137093c138407f801218241b3836900a61c8c1e28ed907f203cc0f780b50a5e2c64350829d02a1014e02982590ef1014e2dc84b900f901360048bd31de62c641858017079601340298365176e3b641fb8d9d03da05e44fe405386160f2c2dc8b9306c901367798ca906ca07645db8aca8013182441e804d1cda1734004805300fe0c2439d809b0e5632fc044807907ce0e8a04dc04d04fa18242e6807f16960c4c02980091cda05cc6458cbf0126026c226848c82e701fc02685cd04fa18241e781731c76301425e4173809a173403f831300a6123203fc009009a173403f817307ce0c9c1b042119256154449341a7830a04820b9c48100ff014c004804d0b9a008c736827d107a01fc04d8e3b1131026e207848d097a025c1e88c8b197d01fe004804d17f21732029c00908160132004c04d0b9a09f43048009090601fc0048481090601345478dcf0b9a2ab4736827d107a182404d805310ba18d4350836302e62a4c2bd8bed18f505ce41e804d151e0024241809b00a618d42e6802104fa18241ff4053809a002424085cd1cda09f4304860106ce0da418583f507c603cc0ec852f00a632fa079c5371db207b204dc4810b9a00840118b2b076e0d9a004c04d1cda05cc02685cd04fa1824004807f869a0c4c2e5400980fe01342e680231cda09f430480f306d20d9c1f2830b0d42026c429863503da002442c409b951e09f404d8ecb0a6e06545ca40f380fe01342e680231cda09f4304847501e6214c31a81ed0bc21a841338365197e174c2ea8b3081e7013403f8a8f0b9a00840118e6d04fa20f404d8537198607645588cbf1c7619ea04dc5910b3a32fa03fc04d1cda05cc02685cd004609f403f88531cda026c5c981ed016e09c204dc04d0b9a09f403f8609047618d45a586a106c900261a6800880ff01347368173009a173427a8021004639b441e807f172608fc33d8cbe80ff01342e68023107a13e403d860b069e373c55684f51cda01fc5d480d3151e0c0413e890f06ca117408b8113063a0c2c0798c5b013607b405c81d90a5e32fc02983d3092e1ed421186dd0fa21c4c3e28a050ff9026e28e875903c620d429b82cd04aa364c138854901362dbc5078a0d07620dcc3678ad90d1e0d2439284ca81e701342e6834f06ca0c745d48dcf107a2ab4487845d0046))) (q (q (ReplayFast.packedGroup 6 0x33540db80df019a031c0a8804b81be03345598ddb04fa012c30480f1156e15c40b98b3516320914645837b0b2a173c1d2814500da16120b9c0cd01be376c0788f27009615c455b8b47037a06b4559827d02e62a4c1058e1d018211fc1bc820882e7033406f8ddb01e23c9c0258ab7168e06f40d685cd191616541748e1d097a2e2a078c0df04fa2f4c02980cd19aa376c10d80df019a031c6ed8b47037a012c2b585cd0b3613f426540c7968e06f46ed827d0c5a0bac6bd80c706e5033602586090012379c06f827d1cee03340b980f0819b012c2b5800901be09f430485cd107a166c14f80210e5603341ff41739b9e037e025860904da037c0df800904f62d1c31981ad02e60e844cd417384aa06fc0048cd51bb603c6029821a81bf012c1368053037e00246ed8ab319aa2d1c07880df034206b40b981f30ae22adc58c8e1d06f2124c2468df1028a38dc1d241f391fa1fec476890111ea227c47c8ccd03e62ef47c341bf84da3bcc13680e700a6012c5a88255043606fc2ba828105450956136804b1de6095213bc593095d04ce25b8133126d09b620a804a82d718b422d40f5867e1462025c0f504fa39dc547804b035a2a44025816b01eb03d40048ab50095079e1ef8fb481eb012c7798a9700a603d20dbc50116961032025c04b04fa39dc0db800900a63bfc18841b780962a3c0de81ad1c3a06fc5d4827d0c1206dc69a862b0962079c13b850083cf12c431581bd04fa182469d83fe836f2a5c02581b7151e06b413e8e7703ce082c6ca8853152604dc604860900a606fc13681ed10b212d42cf83e506fd09b62bd8b2f0695079e025827d1cee079c793834e83cf012c54781bd035a0d240db805300962a3c0df834a836f2ab402540ef9dfe0022025c04b0012376c3c940eb866e300206dc25710fd012e1b08a9701b6114407780eb00a61e4c6ed81b71cee012c13f826d069617e433c81b503ce116a113c62d09ea116a06dca9708a2089c316827b01b603ac30483ff168d089e22880db01d60dbc2c98567044e138c3208a5f075a15721b7c45100a603bc46d836e88b7120437444519fa21e4a1b7c36f06950f4e1e5866a869723f447688f5117623644728fbf119507862b1855d0b56294a0dac1e11f3e06d214ec53f11e9086e47e88ed043623d2106ca71041a19b2066c5f50cb6157202ac6771785014e02a81b7053e17fc6ed80330ada002414e8fe70c52149475a8ee31642014c0f78269160a12dc33980cd091d0a7602a8ddb036e20b2139c0251a4202fc22a40bd896e387a01ac4c7006a3de202ac8db053a015405e8567169a002431881db1429015602a83d304e60d2c3198ba9151e09ec54980c1037a06b4012860916963484206c4751da90826104848c869709cc556805507a609ec1398a8f035a2a441e9829d04e63c9c32c805504f62a3c0d6820b17522a4c06081bd004a034c0d080491b0a39ac04c8ab106960da41b2845d063a1bb21d0c57107d20c9c63283a0870315c41f48ff4862b18f439886dd0df229b45ef8935120e3d6448d4277862a1142139c27707a5033e1e580ce80ab01541e984b9037a0a742b382730b9a166c1f48327074109ce0de81ad1566036c0b9405587a6116c0a884b9037a06b402a80ef14c230ba0a8c27b17423d9408484a703ae008406d840d01a21734568405589720f4c0de829d0a5e036c29b81510b9a0154139859510b207b2139c64100aa159c271855d040a0e0447941518a6e12e40de81ad08b60a742b385050aa2054413985cf06c915461e9852f01b612e40de829d0ace138c7358a528a6f14bc06d84b907a62ad4580829d03ae078c29b85510b2a15942e78fb50b2a045c05c82e719462bea2b2c5670aca178a2c2c2e7059d159655882e985d2328a2a8c1bd035a0a742b384948a6f12e429780db037a06b414e8a6f0939054679b8eb102a114be55983d284e709cc0f64505963e0d0c50e815089732d1c1e941738c8205cc01244a79f5209ec3048f6503a6129a24ec025070a29ea24ac64114ea009222dc29d0ace1c441e9c29d001200cc50884b7096a216415842278012164c2b386770bb231d4158877d09822b4c11384b7149a10f21d6ca11070612dc42c81e4853b0a7422d83d308ba0eb222dc3d308ba0a7413d86091f52116c54785cd035a387424a863316963b5224ac29d156a12e41e9445b893a12540d6829d156a3ea41e9845d1c3a116c6048eef1d6e2874650836688b7117422d44f58c5a0bc457644cb99163e8c07983c500f20c9c1d1449d87a60a7455a827b093a182454781bd035a173427e890909731ed42308c4e894f1904484449d853a12540d68fa9156a1fdc6f54495968e0a7222dc0db0d310f4e14e8ab507a510a6274852c87a70a7413d86091f521e4c5478ba9035a036c1e986310f2d102e1e88fa287a70a747d48793151e06b470e8ba901b60dcc0d085cd009209ec30483d30c662e840848b4b05c62e8c24b87410f890f4e32c863d0e621be43f98709199a34621b9ca8f04f61824422429d80120dcc54781ad00660a740de834886e7002414e803306e612847198b190046005c33d43b188520e821b9c29d06df120400486790942174464d81390bee3aac5f68bcb023d0c662fb8a591d550a76019831918de0dbc12a829c811b18a42d184f70a6a13dc2d1862914de) (ReplayFast.packedGroup 6 0xcf64fd83d2866f322c5f8820700490c960728de486470df4662430d86fa295c76e812f11121d720a9c7390de61cdc34387310da2015c0a9417382e6242a182c677097d0a8631b80091835086e18e8bae828f0024019821b028e05d43d2421b801233d2105c2010559062603a823882eb0df47a887730bf603820a3c009028d05ce4a187851241051e754876b05be051c2a08545005a1dac417882b05c21f547b88cf4828f1dac16f8637028e306c019876b003a06843ad875f1032184c0ba83251b02062442883d71aae33d40b981b90a4a118c68d828117be1be4778871b1dca28620c4c8190c2600cc2b382a117be1bf439b863d0fc237520bac637028e306c019876b003a355c67a81b903560d220b9c2e10c7a1cdc39c86870de63ddc7f68f09077a09040ba41478ed60b7c00e8147064a0e6c6ab4147903200740d080330c6e355c67a81b90356051c11e8479061a29842a680dd084e0edc7a8414799ea00cc19081c50a1a0a0437b87a1122e20ec0b98d1b028e049473d85a714cd05ce0c4848a806b074c691401d8012013c31c8035003a2d1c7fc401d806a2d1c01a8cf505061e94024801d01a218440e28ce3019634bc275817319ee118c672863d06461cc439c870d0de6082c5ed8d7703e2154c1b683051b922dea105c72f122e1cc4386846309322bac54e830505c62f945b6417380920714671820b02e62f6a105c049038a338c30387a5191220ec23b8d2f0c22160410d8bc5063a082c62a8ce50e961bdc48b833c838b18440e240d1904a0b7c3db401d8f4a00d467a804901a233dc3c28ce3019634bc2358d43107600747e18bda803b0f5c00e8cfc81a333d43d2803501a20fba195c8b3117a3a644584325904e1e14411431985e2075c633824f03c905ce31681728623032431681450cd6319c2558a2085cf0c84210420b8c0e100c68b86de81a30a0c7bc8393190a03447fd849f07062dda0b9c6070806143c1a24035801200cc0b986370f4a33d42b68f79006a3214263863f04c6032c057801310a2338c2a285e50f0a11746c0810f023e048c78b8419163a136c1a8820a82e73fe43d9817318510a860048833169a20aa140c7cf1049092e16084cc843713ac38186fb0df21c3438e838b18a905d60ba86b8841b212c42087851071082e34d8362837b33c421b8324836f170435d410b8c2e195a070c7770eae1c3a068c0af1acd032e1408035175901fe40688010f0a201a027c04f1d0a082a027c07f009e032c070851681970cdc03fc07f1cfe01fc6a7820b0c0a092c79281eb0a2e07bc0eb85fd0bea09c405b81b680ff013c03f8ca7067615dc5518b7f0a2901fe0048ca710060cec195807f08ba013c10581810e7e38a40f5407f8196013c653813b0416086c0c0848100fe18b433c820d021501fe240804f194e06f419d831d0416086c2d883ef055218f439886dd15462dfc28a8bd714b6034c211807e8197329c105804f1b2a0cec18e821b030212040658b7f01a2125c7578d1f055218f439886dd198a3e9463b83fb01a60b8c20f8741119906f619d8ca7009e38fc72785fd0bea06f207dc0fb037d06f63028aa30379042e2728723144a2904503821d196d03460c08e9f09c1032e141812b01b2040453480d0809f032c027405185d6351a027c20b00120ba4653804f0216014431682a11dbe17f427a845b0e090a8667a8d7703e234bc3a58da3107501461748009009e086c1058ca70552042c1348edf09ce39fc19d857708d207bc0f8825d00a2118467140519a5e1d2c46b8bdb0afe01442a742698c7a1cc4397870d122e0c42085cca705420ba2027c20b18320ba4653820b021615dc73f833b009e11a2085c21b0012082c1748ca705420c6422e857718e23b7c0f7810b1cce09a472e835105cd0c661418d2f0e9620ec5ed8da317ce1da2188cd2f17b633d45c3874a85d300243d2424b83de07ac1258a7c81c317ec070842c81f303e409142db98da2ec45e2830b1709013e5798edf1caa013c51d42a3897a38dc1e885de84f31cdc34387310da209e2140c4c700723de2087c123023e0584087427987223ddc1b6827884f72d9c24a42798afa2e32136cf670d3e177212ac105159d086e653802c8417329c01942099206017c40241f3810e37420dfc611157906f65bf8e22836f022c6d241ad8b46149a0b9c0351e9105b62b98677156209e42cf85de82a32a2c5a941458b5616a404c41438ae61d1a08cc3e90bbd03c64478891112a3ba444b40ef900a202422f880a81bf299c272407b80f621e2066c37d1d5a12442fd865d14ad01ee03d8880818f005c5a240bd83260c642e8407b88be220a029c31d1675012e59d802c8013012c029827d0012076c6b68ab3017e352c23f40098012012c31480530b9a20f401184f900f5014e29080090096014c2588409017a2f4c719848d1c0a09fc50e8c2a817b00241b080538096014c5558a850cea002413d81db1ada044c55940538096014c004827b0c62076c6b682b702da0bec12d8fa90f320aaa029c05304f6012c0ed86290f323ea43048b47035a1e5a029c0531de6014c58c8021081e02f4087804b09f2005c30486290046388c073870b151204642d785ad1b76050c561405380a61f0c16d889e8097012c0778a970097037c0668b47037a06b4304827d009624245598d210c66)) (q (ReplayFast.packedGroup 6 0x1e940cc800e806b04243198d9108ea036407280251a420d3422b402f850a00d2007c00901a201fc00d8049054e05cc0078293005e0c7419a8327181a089c05d882b104a255441140bb855202ec585854b017603c423082dd0fdd02ee31e87310df21b74074402f87ce12041d883630c96215c7588da709ba0e8c0638394801f0aa4382863d0e621cbc37c86dd0dca06e441588270ebe20943ea875b0586208c2748bdd05b21af45d78509005e207418f81a3001e035405d879f092e3b740bd41b985521c1431e87310df20a545ef8adc82e7006c0b98eeb1e5505ce00d81db1e02097474281a101a201fc28181b70e0a0124694872f122e1cdc34387310df2336453686310a12139c2f485350afa171c0dc859111f623840b988d483730124694872f122e23fc471817311ad06de780851f0c62076c3cc8e8509020f9c0aa83ed06d20b9475083530556063c7bd85b681d303a4286417380922bac24c82e31b6a06fa074c1730a0d0346696807f801203a403f80d082ab3a5c6fc8f0107ea147c138407f809203a403f801b0a06060424081230e7e03940db83d905520604240812301a637d40aa8b0b10f6152c19580f108c20c840bc88d282ab0aa469487310df2055414a88230dea20820dbc6311a963a140ed8a9f1a7e37e47808ed90a6905e62c3853b18721bdc1ea89171f2e2a0a0b9c5e9034a0a6420f87ec80ff00240b9801b0e0a012431881db1e56200c77586d709ee01fc1718d3d0a6905ce154801b0e0a012431e87310df2055414a834b1ac903a6637847b1762006c07487a482cb175c1d2414987a2177200dc0090036030631881db0f32352c7078e848037006c0a480c0827b053402384891815030600d80c1030212040908105018a299c0f38046818b075c13181ec8183006c060848107ce0dcc19781e71f6a0c9c09e81eb03a60314546413d8182006c1f3848103ce0cbc1938e0f018b0404766811e818300740dc81ab0262034202dc1e71f6a2fdc1b440459b2205e4792401b8036066400d80490a06011409e817300b63064135863308ea2d847928d9103de0fa44f28fe3018a325c0dc85dd181a2e240a880c11c16155c0b28b2480b704f400d8045037a012400d8503008a04f402d81b90712042423a8b611e4a36440f282910b7206da02dc13d0036011402d81bd88ea2d8479281e5037a07ba02dc01b027a05cc022804903720e24084821308ea2d846c8829113ee3f8c0628697173e281c037805a82e704f42bc801b008a0424319845d16c23c946c881e514fe3f8c0e981bd03de06e464b8b9f04e605c45738099162208d40b98c19133217746c28559018505ce281801b008a36447f1863308ba04f45b081e503a63c940de81ef037209cc0848b9f14fe01241c4817314c606da0dece17037906de0e98fe30c66084c0dc8c9703c61f2c5cf8c0d04e62b545738b8f122226ec4ef89eb04820ecc0db41bd967231220b9cc19003504f6281801b008a012400e81a1035606e409e81bd039a05cc31e87310df20d3a0e6c26b0ae618cc78a879b0cee3be46cb41bd85f63fe209ec1090c6611747928d9105223f8c01e827315ce0daa022cafd003a06ac70c401b855201241bb870504d201142b9826b037a01dc00d81a1039a07ec6948a6d11aa04f447041cd84d61c141588d290e6e1cbc3808917039906f6022826b06ee1c141548049037a07bc0d0831482db05b417984b7048506f6024804504d60ac41bb87051a521cc437c82a903de06840aacbdf116e1e0c462404584d20ddc38282a9009218f439887370df21a1c022857900ee06f40aa8baf063a2dd40d08ccd060a29b4478430580ee3132022c04506c109a61bb8705055201241bd837f06920c14134434986ee01241a4437f86f609ac1bb870500920ac469487370e5e1c0448b8349039b09ac15882a907d207bc0f685dd035606e40e6857d085223dc32984971c3a2e2a1bdc3770e0a0aa4024863d0e6e0d2467a81750af21d2c41d89c11a5d0dde7d98d2d073600721b9c075066a3d8a055c0ab0c7905ce306860f02e507ee56081fa86df17fc21542fb99c6179441d41999b223c940728179828205e40bf847502120a443198199013237643b282fb1ec10a46564834d1fb906f647188c90156235a0aac7370d0e1cc437c88c502aa2322078c8c501e222fc2748291037a1aac219843519d106f63818745037905565ef81550a750d8615480490e0a208c1a5c783104103c646286d9117d011615480490e0a18f439789170e620b5c36e8503197603c45608045052e2d8a022c8c5119a232402288c086330d2c6c58ac51c0d0796792834b1c0e2ce40f2416b8632075c0b54319819219e431683e70af212043cc8da7065e13740c283270956383c18c89fb16220e92022cd8700890d3e5ef874a81a300240248ff919c60714068434b8c6600246c88799192d0d2615487050f0d0d160c08b12864b13dc6f785911d960c943c5837718a501b62b583a50aba2cf40368010867f04ac16943378bf619040968eac861b102c2ae40cd819a0c8c2fd830c819b15ac0668a7306450c96192833f066d0c0e0ea8cc8819b04bc066420d9c6619ea03fc07f05ba083207ec4f716ce3702022cc510e6e1a1c38087310df218342748bdf0a76360c68485870a5a14ac02280fd06050cfe09580d90295) (ReplayFast.packedGroup 6 0xdd41bc8f69047a04d434f81b1038606220d8cd47004a0b240d88a2c848715c411a8239103607f450e423d82ea04fc13e83791a760b4c0fe84470049089e3b882d2841b07b418181ee83f73d0c02741df8c6e072e0078850802f008c00b81ca83bb028c5f780290d61075e558869f1771074e58781cd8942097c12d8c988317216c16b88ac815b022412786a880b3062c02c403b80762a3a04ecb37013a2cfa050c0ad0399018e05083db00c507464c6864e838f0aec1d241ab825e08040d541b9801e002411e41b3819a09120d7c1d1036900762798077003a036471a41ab8e2e32e20d3c00f1a29068e0fc823481e703cc22c82f8833f04dc24e41878b62096452f852282e7003c11e416d801e337a0b5c00f050223620aacbf500463ce2084c6eb0a8d04162b58acc820305cc64887a681db003c17b40d1838e06cc0124037831e15c41f480ed01a20cd401b83a881db0fa451b84f1049103ae007803281d3003c20b40df9f0203460c78009039503160ee8cf080db15ac1be83231dba22242f885fb09a601b2060c12f0157193c03fc5f305a5016e226844b1515014626886bf091d012672382ce806b0f142dc400f8012003a017cf1111b1007672a8025038e213200dcd2d0dbe100c00a8a8b033d003e06f801b0f42003a00dc01d0036003e06f804900a20074007802f006a18e2024c0df003a01240848577037631c423a87f503de02ac72e4049801e23b4552801d81be00743d0805b01be0124028c1bb00a1012602d804901be0074135800f11a2237403f88ef0f3603040b687ba8183003c783407f88c635f424c857d153a0f542ee405b80b600743d880de80b700745e881fa80a33b3c027401d81be014400e857713e606ec2408c7100b603140828ee103de04042dd8a671cb63f2c0f38d3a80a3037c00e857713e606ec77f80eb19ae39fc3a68c71009e0c7477081011cb623f446c82e300a201fa055c5bb023e058c06c818680ff2404175805782aa349c40f405180a21d1436e81d280a3185c575848b179224fa00ec0df001e014400e88ef0182016a00ec00f01be014400e88c311a223ac06088e70b0e089c024846112623c1c5fe84970fae1eea00ec00f00a200740d188ee803b0144007862701be02ac3288fb301a203b409881ab003a23b2028c00f11d63bfc02880ab01be003c060825511a2003c06f821300fe239c30d88c303f6012431e88b50e621cdc39c83d70da21a1c37980570b8a3fb465784c50b161624053849b0ef61aca03fc51308be2462028cfb31dfe02ac06f800f018223ac46888dd11ce01fc4778cad0dbe0ce4074805080ff161c03f80491a2501fe6be807f127902ae06f800f1dfe02ac468832f063a0cc40b588ef11da01244618d5b08c2267a055c0df018215e400781a700ee377446888e711ba186c10680490e0a02ac46141a781be030477f800f1a5a2344473861b11da01243dd870511860ff434480d7105103ee1fe825d093203ea03fc2bf120a24cc4a483d709321c6200dc02f1c32042423881a703be006c33c807e81bf098c0eb8481020a06e4121804f035e1e940c0873f18e2192c2b480df0e6630d4795426383ae003c199898e844f003c24188ec83471204113836f0345095600788dc83af090c0eb82871005075e12181d70ade372c638810104a9097630684991d3228e454d425586ae1e920ebc2431dfe1a0430281d68487003c4c740eb88f61abc0758d4b10ea13bc0d78444847715bc6608e5f09e60092106ceff03f7003c47641d7900615a432741b78576206a0bcc56d070a0c34106417399221e720aac2d7106103a6142817280e70cd40398c4c808b0a7447e400f808a189c004800f1ad21e8402286270012003c68981811e4a003c0048155008a189c47a88fd0a7e344c07488cb036e0a0c113890102f20c74190832f117506de0fd883082ab011428180e902a904f61f384810279016e14986790c5a1204082805b14ce0f8c1fa82f103ae0c44633845303d904f60c080770279006e68f801a82ab00240608e8502aa2c6c15981b683f70a5416b828f115a22a465988a483d706643ef82d9103d066616e82d70fd101160748009001e06645e88d691a26232c472826b00e203040f7804511ea0684274823b063a0c840f581fb106d08ee28581d283f713a414788bb11b20c8422f81e483d70fa42208b26837b297455f4199801e06640fd831d037a002477f8d691a2603043d68a5511ea0db41ea84e90a7e0c140f588f883f73bfc47e41eb8afe28ca0ccceff033107961fe861b1865077657087dc833303a4004800f1ad2344c47e80c111ea1f7437f86e30332074e47288cb03a607344fa884683a70a5c5ee88d8837b003c77f81bd018203a40048d1311fa23d4472819903a5076e1b5823b0079074e46c88cb1f7e22ea0e6c84919a220fa0dec00f001206e677f8d68834b2434190892c820b041429c40d188f239bc2178407080a0ce470780d10849068e11382850261014623d86df05b6008c02840e981d21b7c0d58fee833f3074234417b92760092068c1d3095a03420b9c1ab033d03c623e8a8481d33ecc17440d5834a20c2068c1d318d6380c12a8ca4818f00ec0e540bb82122c5c68881dd194901fe1888a30801f0024007401b821211c40d38f2502fa0c640eb8099094a0d443e0400f8036)))) (q (q (ReplayFast.packedGroup 6 0x2ac01b8c5101f605ac23a8c2b017213a422481df0d02119c3954037801e051c00480510c6e05cc054832101560c74019803b08ca01fc01b85410a8a03a40e58c2b18220c940b580771e3a042a054c0090c6e003c02881730076119403f860d006615240a3813b01ba15042a280e903960c4c0b583fd0932042c4fa81bd154e091c36d86dd0776163c37286ef0e2a110c5ec84c90d4e056405440dd801218dc02881730076119403f8c5f18a100de01b8051801e3ecc0a34037801218dc02880af001e3c840a3803301ee18dc16e80a1104e183406e817302d612641fe8819006e150407483250156042c6b58f5a81ef003c07b80dd81ba1514019814704260b740048f2b1a6635943c2806d104103de019805104260c4c03f847505ba002456e8d331aca15043c28465104231441f4873104360daa079c8211f36359206ec00903bd014616e86370012038c007814700a2037405587851f6605ca06ec00f028e00cc16c80dc81c7003c01980090c6e15042a280b914a2072a06ec00900da2072028c00900a102260b68089109d02762358d628037006c656405b828e05b200dc05b0ada0ca42008fcd155e11ac57e800f0c0e027402a889d03fe13fc23485971f1a006c0c88721041605742268cb4813b2e5c303805b01220ca42008fcd155e11ac2a6889d09fe027432f8d471935027602d856d155e2bf430381ff09fe158c1c1801b0c5e03ca02dc05b065210047e68d47155e11ac04e405b95fa11ac7e1805a804b00945f98ee680b72abc2358afd001e016c67d80dd01c611b407b40e380b603745cb846b19f60ca45578afd001e38240fe888b1aba3f4a06ecb9706520374707405b81c62bf465083290c0e227402d8c8081c7038c2008fcd02620d4457e8ca10c0e32040cb81e881ef1c7c17f869b16d608c2071cafd194205c45bd40e18cee2ee2067cf6d0bd20b9a066c29516bd03260978226817b038c08d409d88062aec16d4027804e027205dc00f050102e60078d1a815f003c60d40ab801e3aa2044c00f19c101b603680cc80ff003c15040799ac62d5203ac00f0ec101be30284de80d306ec00e804e80bf13b40f240518c6e00ee0078d80807309940d14037837e0abc3a040318f5200c424081928063128433c8031006e060c0a08eab092217dc0e6833d03a500de25080311d9a19e401b80390e7a02f42fb80508073128433c8795007217dc315848d1d563ac401d84dd1d821d541768671028a363201dc117006100e601881170ba100de7f8832d094219e43b380c90302033c6d74031801e128433c8031193219c45a085f7091a3aac758815f030a051401b84d91b1900de33c84a1160d00c6018825b0cca116a018c2bd04be17dc7558bed094200c426c811e806319e4583402b804e00ac501401f8412017c0184013801e3f52008c0110cfe004c00f81b30f49007e00f8013002219fc0d9800f006e1cec1be867719de09f403c8089191900de01d8ba8803f004c008867f036619dc324801f06fa3b2c03a8037040e01bc102872300721e3c0828e1d16de03847568c7f05960c3c62b807c803f00440348009002619fc0d9801f0cee08ec2b883e9074a2b3405785dd041a3842034c009066a01a2037c57106fa01d444483a5040a0aea00fc01f158d01a6008867f0cee1924009813f06ea0de42448069081212cc1be837909122fcc2398633178d01a67a98bea806f00442b8837d00ea403444482070b9e01a457d4011802600442b88037036604bc036807e806f0044009806f006e01d203fc64f0be62a4a037c06f00fe00440098571091202ac0c78cdc80ff004c1c0406f802615c4554813f07010046008806f00eb15c41be8f931ef615840cf81350b2e2bec15d877480df0044009857100de01d403f84c10f2a0aec2b88ff480ff01bc0098571002201d407b807f04de099c56682bb07c204d405c849116463d4a03fc571002201bc2ed85e300fe02e45e082ba817304d416a87d280ff0fc4543825b092204d415d4075825e01fc73e406f8ae20044554813f091202aa008c01106fa15c403784890c9e182409f406f8ae2004c008837d19ba080c0cd8375199e01d403784a310b22c0a03ac571096e0aec2ec8669059d01be009801106fa15c4667848719ba06740cd819506ea0fa457b8dbd1c7619f2008c5710c9e15c478585f1091a1f4c03783e107e21b1c00885710bb501be2f88cc5002615c456680af0e69004e2b881750026222403a826b017208e4119806f03f2004415d85de8173004c2b880750c9e22240ba80b903f208ac0e340b984d617cc2b88235059a01bc543811880eb02ec324801302ca22240a8869f165201d405c81370ae2367c7074151802615c41f080970cee19240b280751112003c17e89531a8d02ee009864902ca01d405c8137111215c40fe81f9004a0aec4a940b9892617fc7738e1c802705d42b8848906ea004c05d80b90c9d02ee2f9826b1c760b3c1698b6b00de0fc412140b984d6004c1bc85711c1e08e4516807503fa0092009c37d02ea121c1bc8375091215c400f8013051631fc71d82d316d61a7c0fc806f07e208e40db8735017219fc1458e3b0026007c63f86490cee25746bf8c3d0c66144405d815082eb05d4246840f0be2059403a8d3b02f505964448571074a05940d182ba82eb34ec0ba8571027e) (q (ReplayFast.packedGroup 6 0x5cc3028089039600d40f6818d013627ac29f88f5185608940b5835d08be279a04dc6030c12181c0b981cb001e00d402d8c2b044a05ac1ae845f137216fc4f2405b8bde17b432486030c9a297c0da855f0e59014601a81ed00a20f1418e86050bde193430485f1031a096402d80b119920264115809b165a0c6c0998e0e81370e6402c405b84b206341e286050c12016c04d80c70c122b0c3d2409b806a17cc324864d046a1d4c64f8f4112ae2bfc02cc6050c06181c304805880b70c7430286030c0e193430483a700b302240b983210025014601a81ed031a003c5fa404592ea1a5c4c540358be200d402283c7079a1232022c04501d6014401a4045806a0114028c0510bde193426a40518be20e0c2464045806a17b4324864d00a20f2c1e483bf0bb2089433580450085014601a808b012e180c02d878107860f441388225042623d4022822512ea277c4f589dd13b2160c294868b13561ab40f18051134e01644d740458c0a180c02288ec80b717c424640458c060112027cad3091900d62f785ed0be6193401a878909022c34027809b0eb22d3c1088b0500b5026e01a84810c92026a027c03509022c343c48649009e026e73a817d1c2a04e2027c5ef0bda17cc32486030c9a1d641388b4f0136084458286c7015a013a041ce0d138501de30186090395014e3018609010500d630186050c12014c30180351cea18246b44035801e00d42f6864900ee3c4c050c6050be6180c3038609014205ac0448173015e117c01b810b1c1a04d416740a18c06182401d40838076180c304816b093202ba03bc1710be205a4247406f8c061fea01ac03500de00d42f785f11b8236f473d859907a2020a037c5f110e5013e15b82cd0cda383439689c28087180c2d8872d13d500d630180350c1211d405980431cea35a201ac6030c1203a401a86050c06182404440358bde181c018804f01d6193471885230a9210c42a0807713d600d42dc83cf0796277c1d589d913ba0c1c05086c50d9a0dc41c6898b045201ba050c34713b101de02786070062180c30481df0b0e02ba037c5ef0c9a1dba02dc2b70065015623a80431561014e01b8088809f11d402180b310b1010e48f8e56806303ac021804f0c6e00c402a800900b600ec0b981cb01d211942a18d0f00a61cc436e846500aa002431b81cb04f227d40098f95017501a60e080f480b701dc07581ad0ad2003c5d98c4b031e0cec5f081bb00dd013e004800f00b5010e0078033008600c401b80091fd605b2026c2890fb1010e021800f006601a402780a1152a01dc30284f1038201345f98e22809f00c401b8009009e05b2050c00f006601a409580770ad231c2034c009006200dc0b6800f006613c42b4806901420df40f08f428143010c0078069006615a42788605009e07841c28c1f038204b40618dba80ef00c401b80f88097263c41081c51049010e018802f8c4206e40048043006e05b400486210c5200bc02180e300ee028431685f50096035c41340ab801202aa06bc03301f6035c41040fb8a863b8456e40d780a609e2025c0a1008600243108629005e038c03b87310dba18ac07d841b083a0c7406b804b0012188431480770c5a0b04055876d02a6219207dc3fd0175038e02180370c5a00cc310800901c603e6004816c81c701540e540a18c5a010c07c803280ef343c0744043805e18842fa80e3014203e407d81290232046c310862b0bea010c78689328087188431488f509da09d430585f500860c7403b8eb311d9046e786894c823304a408d80fb01c600bc310862911ea18ac305800902320ff40b541298c42232a08dc62111fa02842f68de68143028407dc6210c5a21ba050c62111ca028433b85ed18f201da050c12901c609d4310862911ea00bc0048131026e01dc07d86670142046c16f81e5045e1f3207dc3fd05ae062c07d88a6826f18840dc40a18bea17e405041318bea3b8403b41298c561884004816a823713a4276894c823309d4274853f0c3a2b7c36d829b083903ee27482750bd61e44371829b17b903e62fa85f714ae198c5c540e38012188441840a1872619943c6402f8c4200bc315862100120284316824a805f18ac017862111c903862dd80f8819b038c06680e10aee38ec4f98e7f1a9209ac0dd81f9047203ec0a4826c81f70f0c0a1815681c70a2c6fe40e19dc217ec09f848c819b15dc33b8ee10bfa17d407d80cd0cde0bbc51e869f01c202c46a040cd8aee038c33b8e3b03ad023600780cc80df0234145806e819b218408c88c90012208c0b9811b119a35d424288c50c8a17d409480cd118504a60048ee11ac9046e0048a9702e5046654081b8822f12ec7158eda80bf202402f8812820b03ec33b809916f2176c126866c81f719dc2cf86e7169103d607a804e81ef34547a940e38cee168413285da81bb037410e8223135903764d18219134902e628e85468153094c5c18a1e80ef188400481eb0cce040202ac60500a901ce2b6812d0c8204a4011827b02f101460078a5e806f18dc0078147006600dc00480e3007601440b58aaf02e61e147ca80aa80a300dc00486370076003c0718033028e10c430884630c7a1cc436e8cc702e627d43c2831d015615ac039806d06fa313419b87ad03c207bc13b876e806f003c0288637001205cc01d846500fe00cc054831d0642) (ReplayFast.packedGroup 6 0x12040138d270302004c0978eba80270a340078027005202bc3d081cb003e060400983210056011c24b80c501d200d473d8020806b011c0c0800f0952083a015c01f051a004c190800f004e349c01480af0f42072c0c083d51f4203a401581271f060494107808e8057349c007818118062e9a014c18115e2221c5d34027833212040078023980606047d780e5041e04845418b5917da0f9c6f64021801e2e9a00fc009011100060008090802f00042f0401580023ef2005c0011571001e000864e800b0e740664001800200d40f64003801e0bf2000c607000a001c1f983e9006a18142f785ed0c92180c3268609001e00040188003169a06d452f88f5002a063421e8233176e010c3f188050ffe203c3ef80ef04ea0c8402f40038002001400383f7000617b432485f1022e036c5584001801e001400383f700020f0c00180350bda192432685f1001611d422b816f1cc20262005c00507e600041e18e371ea60282001c03503da00041e68005006a192432685e307ee176c00580030bda17cc12c8ab1021a0ae4535400b84b61552001c001089e05bc00280350bda192432683f707e6041415140018002003c0038005006a192432683f707e607bc2ed81ed1d4a2b5c12c8c5d156201540504001800e17b42f8800100161152000c007000a000400189e307d20d7c01f40038002001c002800313ae0d6c00b89cc8007182430180208003001c00286030c120004001801f1326008621d816a803f0d6c4c8801787d20162001c001000e00144ca83e906be01644c840018002001c00280350c9219340ad801f087210fc00780171372275400189a902aa176a00bc3e906ba0d7c02c89c4800317b42f889730002258c00b897108aa10e400fc6030c1205aa00bc007000a0fa41af802280170d74641400192e619243018609001625c400b843100022584088896509c2130c01d4017800e002c00789730bda192400b8961017e2ba479a81390cde014a00bc005001625c41f2800f006a192432680d30002048c0878437016a0584010896b01323bd41ac400b801e181430186070c12044c08a8961011211d45f6814b028e3c62003c005006a2662002c03503da001c002800f14be002c01a864d0466005c30286490c061824044806f028e0d1401b400b800e00140078a5f003e002c01a89a5042e268a00fc64d000a297c2f786070062061c2af8032801718143018609004d001e007818d000a17bc2f685f30c92180c3268a5f1d4a06d47cf88530abe00cc02d8082800b01044ba8035002e1d44002821300a201044ef800b13d614c44ec83650a3a1c94345868d0d861a5475c81f713ba0c0400383b9008a262a005c2410b821adc130400583aa014402080170c0a192430186070c9a182403280050a62277c4f582410766170401489a71d423324063802b139e262c1d481d100160e3c03181df003d00a601485c1048208840054005806a005c032875103aa0144020851d0c0a18244ef89d9044a0d941d7857d063a3a8400289a700522da4345868d0d861a0c75c89dd077201844d789f903ba2efc0d44065808225d2028c041006a26ea020c077006a010400b89b70b7a26f4298805080c3156c0ca4051802e00d40208967136e0d944d983af014a147458487250602001c183868d136a1a541dc897f008b00d430286070c1207540f78ea11a7e084c1c480648083147400b80350c0a181c30480450ea201442df85c313c214c44e9836503aa07bc750821300821a2c34686c30d2a3ae44ed830b077234fc0e7898680a3011428e86090082077c0848692808b005c4b785c300ed010e01a80dd12fe25ec10a897c802f005c01a81ee807f01644e6402781aa23b2011c05912d1005e02880170046009c00780350bde17b432486030c9a18240f6807d1d4a297c0d789d10abe01d2013c9c50c1225a401a89b101461c9434586c30c06181c28e8c2b1d720d9c4e38481143600ec0e5817302d6260c36a802705c21a5a011c051002e25a401a89b101461c9434986eb001e0d7403381ed139606345fa863b13a216fc05c805a802f003c01a86050bda17cc32486030c1200fc1ad804312d601140118021002e084c1af806103da27644ea8f9f036a214c31d8e0d137d01861ad896b006a26cc051835f0e4a07b411286910d2607641e286a70d0a02b409d8c5301022672021c03f01360d6c30480350c0a17b4303804312ce25b4030851d06be3ae40f6822509f625c436486cb03b20f1475086a70d0a084c03d8b1f015a04ec6298965014e020635a808102ed01ee30186090c0e05cc1f381030076117c0b54061801e00d41af81ed12ea25c40c68ea50c76016c4bb4043807e026c00780350c0a17bc2f686490c0619343048045004607b4030807d036a025c7f081cb011203a4075853f0085018601a860500f607b41af8609008a005c1098301004200fc04d835b0c9a14740ec8225078a02b409d8061015202c411583f90ec62cb2056c6070c12265c070821f023d02a601a897f130a028c1da8b0880f70c9c022c03f0c12003c01a86050c06181c326834306be0e241cf83eb07ce0f740f6818d1d42084c11a8e0f0d2e011452f80a904a203fc4c48103130225e431d82af00f5026e302860706160e5c1a14051863a1814301860900a2016404483e7007600dc30186090c0e))) (q (q (ReplayFast.packedGroup 5 0x7f411682c5029a053c0248163002a32f42498b25081e1044009401580460db461880430c62005c6e183871c66004e0728a8c801b0b8c011812f05a617fc2fc85fd0506124c247836d194200343948c3104ae14f40214001825e080400082d100061a02008c01500221a02006c2d305a205c45f14005803a0014097801317361a04251849f09ae3e0c0a6806b013207e400682d316fe17fc1448493076e3aca00ec39d003a04bc5cd80130cc20b3c2ff85fd09263abc7594013825e32f4719848f0bf60c5c2bb802501a21e8c28c400f977601e2001c0130682003c00180130f42009c07b8009142d009e00d80128007004c00d800f0f42004c5728d2d111603dc00181ab17f6032a001c01315ca000c2b98039055a0b1c6474013800615cc6aa80090006004c01986770ae60302009c009002606ac019401383420024008800300260b8c066801f006600bc021812f004613ac064836d029a30c402e8027007e1b4a017c011001200cc001812f019232e41698ca102e23bf2006c28b067d000e135800900660b2400987db00e207f4164800302e20032001c7a10ae608e4035802f04a6000a017c2ef005d004e1358012800b146c00240138ae6058c0098045001e0bdc17a86770b42177a022c045008f00240194045802634e43d0816302fe00bc0d38c528027004c12b81ec8027058c3d080b50026000c017c57305da0d040178d96802715cc0768677000d002e00580128087002c47a40418016015a01fc00b034900ee00581ea806f002c0804035801635a2019c00b1a2500c60058830805b002c437402b80161fea014c00b1201009e005890c8047002c47c402181be0212005c00f0016002401082e10ed5008600480230041002e0078033001618dc00f81fb0ad2009c0e4809e804f18dc007800b003e008c01984f10ad23fac638806901b23e947954023801e00cc00586370e9a007a005c00b001e00dc0198147000219e40118bd301ce009c1524023801e00cc0058147006e000433c807f0c6e37d40c084810a06077c7d785451c86048406981b9027a02ac19081c5099e05ac38d810703b60f541fa8d8301fa03a2010c7d5001e1d0a005c009005200c479587a5181e183401b800b001e008431e845d0045008600780330f4a3cac398806d0dba1be428187a5006e003c019800b0052359401580211042012c27b862f06aa033c2378dc118d2034c2d38b0f023a2d0c0b383688057003c1608236805300a401b802b08ee02f2015c27f001e2f4c0a340298f4a390c01b400b805a15140058e00804f06047988fff0386002c0398c24804303cc56e4013851a004c72181728027) (ReplayFast.packedGroup 4 0x1c008800b000a006c00b808d1a5a2e4c03e80b7001d000600685f70032000400a80050036005c00180b5001e0f746bf848d1d620e5c1b3400f972607cc11f804e8007000c00740019ac6000200dc2b5000100665dd8000802f190c00040158c8e0002009c48500010036322800080070004078847d00060032007c00115022a9400084851aea377c1b485f506d63ed47588309012e022c04a807d001e09c47708c0b163e00f40874011954a0002005c001090a002a006cceb1f6a022c04a800e801700045528a850c8a0da40f385f71d621232003c4830001001654280018012001401580010081001600482dd006100060008046800707d4004809d003600ec01b80010006091401a827d025e0064026802105a5000e6e3800280030004002800b05de0bb409784b5000d002e097848f1c66103c3a78024800b00140fc8001025e0b3c2ff848f096a12dc003c09900d6314c0a64005825e0b42000c12f000206040a68001000a001c13e8002800f001400082d304560a7c001c00b006100060088005003e0004011812f0052001c00182d10d820b3c0f885ff0bf217f4249848f06da328424b8b9916da010c383802d0a661d2430c8ba4800f04bc3408007001a0b4416781f9045a17fc0a68493091e0f24629400d800204bc01482e3001a)) (q (ReplayFast.packedGroup 1 0x3c6c2dd81f3000a0e7c0a68996800b002c00d800703e6021c0498003082600640088001000a00240918f1b078201f47f18ebb04e1000e00685f70032) (ReplayFast.packedGroup 0 0x4c00184130032001c008800b0002006c0048ba70246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24151 : (runProg 6 (evenMask 217) (s24151,get4 s24151 0) p24151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h54 h64 h69 h76 h84 h96 h100 h109 h110 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24151 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5267,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1058,Z7008,Z1058,Z1058⟩,(R u121 Z2112 121),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z314 7),Z5479,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u121 Z1271 121),(R u100 (R u76 Z2286 76) 100),(R Z3315 u96 96)⟩,⟨⟨(R u76 Z522 76),(R (R Z5652 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1659,Z2556,Z3784⟩,⟨⟨(R u76 Z797 76),Z6066,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1909,Z2827,(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5341 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1087 30),(R Z7520 u116 116),(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R (R Z2161 u46 46) u58 58),(R u121 Z3045 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z5520 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1337 u92 92) u94 94),(R u109 Z2430 109),Z3422⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z5782,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,Z1729,Z2616,Z3830⟩,⟨⟨Z864,Z6338,Z864,Z864⟩,(R Z1971 u110 110),Z2860,Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5381,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z7683 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2210,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u65 Z418 65),(R (R Z5610 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 Z1398 28),Z2459,Z3635⟩,⟨⟨Z679,Z5845,Z679,Z679⟩,Z1758,Z2668,Z3880⟩,⟨⟨(R u84 Z906 84),(R Z6594 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u71 Z2010 71),Z2888,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,(R (R Z5433 u32 32) u96 96),Z268,Z268⟩,(R Z1205 u20 20),Z2245,Z3247⟩,⟨⟨Z473,(R (R Z5634 u32 32) u96 96),Z473,Z473⟩,(R u62 (R u30 Z1520 30) 62),(R Z2503 u110 110),Z3712⟩,⟨⟨(R u71 Z736 71),(R Z5958 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R u100 Z1865 100) u116 116),(R Z2769 u125 125),Z4274⟩,⟨⟨Z969,Z6686,Z969,Z969⟩,Z2059,(R Z2929 u116 116),(R (R Z5209 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5283,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1070 u69 69),Z7141,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 (R u109 Z2121 109) 121),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z321 71),Z5502,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1279 121),(R u109 Z2336 109),Z3337⟩,⟨⟨(R u76 Z529 76),Z5745,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u65 Z1689 65),(R (R Z2582 u54 54) u58 58),Z3799⟩,⟨⟨(R u1 Z814 1),Z6086,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1924,Z2831,Z4554⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5346 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,Z7599,Z1105,Z1105⟩,(R Z2185 u110 110),(R u121 Z3055 121)⟩,⟨⟨(R u7 Z343 7),Z5579,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1342 28),Z2434,Z3489⟩,⟨⟨(R u109 Z629 109),Z5786,(R u109 Z629 109),(R u109 Z629 109)⟩,(R u100 Z1740 100),Z2632,Z3839⟩,⟨⟨(R Z887 u20 20),Z6434,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1976 u110 110),Z2865,Z4952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5401,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),Z7786,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2222,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5614 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1487,(R (R Z2475 u46 46) u64 64),Z3647⟩,⟨⟨(R Z700 u110 110),Z5855,(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1788 u36 36),Z2719,Z3884⟩,⟨⟨Z910,Z6610,Z910,Z910⟩,(R u71 Z2018 71),(R (R Z2902 u54 54) u64 64),Z5015⟩⟩,⟨⟨⟨Z286,(R (R Z5438 u32 32) u96 96),Z286,Z286⟩,(R u84 Z1220 84),Z2269,Z3257⟩,⟨⟨(R u76 Z479 76),(R (R Z5639 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1591,(R u57 Z2509 57),Z3722⟩,⟨⟨(R u71 Z745 71),(R Z5998 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R u126 Z2803 126),Z4306⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z6702 u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,(R u100 Z2068 100),(R u57 Z2945 57),Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5305,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1075 u69 69),(R Z7225 u116 116),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u121 (R u109 Z2128 109) 121),(R u57 Z3021 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z5511 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u28 Z1290 28),(R (R (R u109 Z2345 109) u110 110) u125 125),Z3355⟩,⟨⟨(R u76 Z573 76),Z5756,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u65 Z1698 65),Z2596,Z3806⟩,⟨⟨(R u65 Z845 65),Z6202,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1945 u46 46) u54 54),Z2852,Z4666⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5350 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),Z7615,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2189,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z5598 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u28 Z1349 28),(R u109 Z2439 109),Z3521⟩,⟨⟨Z637,Z5799,Z637,Z637⟩,(R u100 Z1749 100),Z2658,Z3859⟩,⟨⟨Z895,Z6502,Z895,Z895⟩,(R u7 Z1986 7),Z2872,Z4977⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5408,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1167 71),Z7827,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2236,Z3211⟩,⟨⟨Z436,(R (R Z5619 u32 32) u96 96),Z436,Z436⟩,(R (R Z1497 u94 94) u125 125),Z2487,Z3672⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5862,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u100 Z1796 100),(R (R Z2743 u54 54) u61 61),Z4086⟩,⟨⟨(R u84 Z944 84),Z6626,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u71 Z2023 71),Z2913,Z5054⟩⟩,⟨⟨⟨Z290,(R (R Z5442 u32 32) u96 96),Z290,Z290⟩,(R Z1232 u96 96),(R u76 Z2275 76),(R Z3261 u125 125)⟩,⟨⟨Z483,(R (R Z5643 u32 32) u96 96),Z483,Z483⟩,Z1597,(R u121 Z2538 121),Z3760⟩,⟨⟨(R u71 Z751 71),(R Z6014 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1894,(R u126 Z2812 126),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z6855 u68 68),Z1023,Z1023⟩,Z2072,(R u121 Z2952 121),(R (R Z5240 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5314 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z7276 u116 116),Z1079,Z1079⟩,Z2151,(R u57 Z3031 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5516 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u28 Z1302 28),Z2407,Z3380⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z5777,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,(R u65 Z1704 65),Z2611,Z3826⟩,⟨⟨(R u65 Z853 65),(R Z6226 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1954,Z2856,Z4933⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5372,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),Z7631,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2196,(R u28 Z3080 28)⟩,⟨⟨(R Z386 u68 68),(R (R Z5604 u32 32) u96 96),(R Z386 u68 68),(R Z386 u68 68)⟩,(R Z1390 u92 92),Z2444,Z3550⟩,⟨⟨(R Z646 u69 69),Z5814,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u100 Z1753 100),(R Z2663 u116 116),Z3863⟩,⟨⟨(R u84 Z902 84),Z6518,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1995 7),Z2876,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5413,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z7834,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2240,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u76 Z467 76),(R (R Z5623 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u62 (R u30 Z1509 30) 62),Z2498,Z3696⟩,⟨⟨(R u7 Z722 7),Z5868,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1817,Z2758,Z4254⟩,⟨⟨(R u84 Z950 84),(R Z6646 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2050,(R Z2925 u116 116),Z5202⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5471,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z1250 57),(R u76 Z2281 76),(R u126 Z3293 126)⟩,⟨⟨Z491,(R (R Z5648 u32 32) u96 96),Z491,Z491⟩,(R Z1602 u96 96),(R u121 Z2547 121),Z3776⟩,⟨⟨(R u76 Z785 76),Z6034,(R u76 Z785 76),(R u76 Z785 76)⟩,(R u109 Z1902 109),(R u126 Z2818 126),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z1051,(R Z6957 u116 116),Z1051,Z1051⟩,Z2080,(R u121 Z2957 121),(R (R Z5244 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5271,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1060,(R Z7014 u116 116),Z1060,Z1060⟩,(R u121 (R u109 Z2115 109) 121),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z317 7),Z5492,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1274 121),(R u76 Z2287 76),Z3319⟩,⟨⟨(R u76 Z523 76),Z5715,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u1 Z1663 1),Z2560,Z3786⟩,⟨⟨Z799,Z6070,Z799,Z799⟩,(R u109 Z1911 109),Z2828,(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5342 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z7538,Z1088,Z1088⟩,(R (R Z2162 u46 46) u58 58),(R u121 Z3046 121)⟩,⟨⟨(R u7 Z340 7),Z5549,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1339 u94 94),(R u109 Z2431 109),Z3428⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z5783,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,Z1731,Z2619,Z3833⟩,⟨⟨Z871,Z6354,Z871,Z871⟩,(R Z1972 u110 110),Z2862,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5383,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),Z7701,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2212,(R Z3120 u92 92)⟩,⟨⟨(R u65 Z421 65),(R (R Z5611 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z2461,Z3642⟩,⟨⟨Z680,Z5846,Z680,Z680⟩,Z1763,Z2671,Z3881⟩,⟨⟨Z907,Z6598,Z907,Z907⟩,(R u71 Z2012 71),Z2897,(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R (R Z5434 u32 32) u96 96),Z269,Z269⟩,(R u84 Z1209 84),Z2248,Z3254⟩,⟨⟨Z476,(R (R Z5635 u32 32) u96 96),Z476,Z476⟩,Z1553,(R Z2504 u110 110),Z3713⟩,⟨⟨(R u71 Z739 71),(R Z5962 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 (R Z1866 u68 68) 100),(R Z2770 u125 125),Z4278⟩,⟨⟨(R u84 Z997 84),Z6690,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u100 Z2061 100),(R Z2930 u116 116),Z5220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5296,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u69 69),(R Z7150 u116 116),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u121 Z2123 121),Z3018⟩,⟨⟨(R u71 Z322 71),Z5503,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1280 121),(R u109 Z2339 109),Z3351⟩,⟨⟨Z535,Z5746,Z535,Z535⟩,(R u65 Z1692 65),(R (R Z2585 u54 54) u58 58),Z3801⟩,⟨⟨(R u1 Z817 1),(R Z6094 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1925,Z2832,Z4562⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5347 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z7602,Z1108,Z1108⟩,Z2186,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z344 7),Z5582,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1344 28),Z2435,Z3505⟩,⟨⟨Z631,Z5787,Z631,Z631⟩,(R u100 Z1741 100),Z2634,Z3840⟩,⟨⟨(R u84 Z891 84),(R Z6442 u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1977,Z2866,(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5402,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R Z7796 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2226,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5615 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1490,(R (R Z2477 u46 46) u64 64),Z3649⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5856,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u100 Z1792 100),Z2735,Z3885⟩,⟨⟨Z915,Z6614,Z915,Z915⟩,(R u71 Z2019 71),(R (R Z2904 u54 54) u64 64),Z5019⟩⟩,⟨⟨⟨Z287,(R (R Z5439 u32 32) u96 96),Z287,Z287⟩,(R u84 Z1221 84),(R u100 Z2270 100),(R Z3258 u125 125)⟩,⟨⟨(R u76 Z480 76),(R (R Z5640 u32 32) u96 96),(R u76 Z480 76),(R u76 Z480 76)⟩,Z1592,(R u57 Z2512 57),Z3729⟩,⟨⟨(R u71 Z746 71),(R Z6002 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R u126 Z2806 126),Z4310⟩,⟨⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z6710 u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,(R u100 Z2069 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5236 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5308,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z7259,Z1076,Z1076⟩,Z2136,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z5512 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1293 30),(R (R (R u109 Z2346 109) u110 110) u125 125),Z3357⟩,⟨⟨(R u76 Z576 76),Z5758,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u65 Z1700 65),(R Z2607 u116 116),Z3808⟩,⟨⟨(R u65 Z847 65),Z6206,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1948 u46 46) u54 54),Z2853,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5351 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),Z7627,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2190,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5599 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1387,(R u109 Z2440 109),Z3545⟩,⟨⟨(R u109 Z638 109),Z5805,(R u109 Z638 109),(R u109 Z638 109)⟩,(R u100 Z1750 100),(R Z2660 u116 116),Z3860⟩,⟨⟨Z897,Z6506,Z897,Z897⟩,(R u7 Z1987 7),Z2873,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5409,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1169 71),(R Z7828 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2237,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z440,(R (R Z5620 u32 32) u96 96),Z440,Z440⟩,(R (R Z1498 u94 94) u125 125),Z2488,Z3674⟩,⟨⟨(R u7 Z714 7),Z5864,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1797 100),(R (R Z2744 u54 54) u61 61),Z4102⟩,⟨⟨(R u84 Z945 84),Z6634,(R u84 Z945 84),(R u84 Z945 84)⟩,Z2024,Z2914,Z5193⟩⟩,⟨⟨⟨Z291,Z5464,Z291,Z291⟩,Z1235,(R u100 Z2276 100),(R Z3263 u125 125)⟩,⟨⟨Z484,(R (R Z5644 u32 32) u96 96),Z484,Z484⟩,Z1598,(R u121 Z2541 121),Z3762⟩,⟨⟨Z758,(R Z6018 u68 68),Z758,Z758⟩,(R Z1897 u45 45),(R u126 Z2813 126),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z1032,(R Z6866 u68 68),Z1032,Z1032⟩,(R u100 Z2073 100),(R u121 Z2953 121),(R (R Z5241 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1081 30),Z7287,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R Z2157 u46 46) u58 58),(R u57 Z3032 57)⟩,⟨⟨Z334,(R (R Z5517 u32 32) u96 96),Z334,Z334⟩,(R u30 Z1305 30),Z2408,Z3382⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5779,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,Z1706,(R Z2612 u116 116),Z3827⟩,⟨⟨(R u65 Z854 65),(R Z6286 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1957,Z2857,Z4934⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5373,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z7641 u116 116),Z1129,Z1129⟩,Z2198,(R u28 Z3091 28)⟩,⟨⟨(R u1 Z389 1),(R (R Z5606 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1391 u92 92),Z2446,Z3551⟩,⟨⟨Z652,Z5815,Z652,Z652⟩,(R u100 Z1754 100),(R Z2664 u116 116),Z3866⟩,⟨⟨(R u84 Z903 84),(R Z6526 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1996 7),Z2877,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5415,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z7851 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2241,Z3242⟩,⟨⟨(R u76 Z469 76),(R (R Z5624 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,(R u62 (R u30 Z1510 30) 62),Z2500,Z3707⟩,⟨⟨(R u7 Z723 7),Z5869,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1845 100),Z2761,(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u84 Z952 84),Z6654,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2053 u36 36),(R Z2926 u116 116),Z5204⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5474,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u121 Z1265 121),(R u100 (R u76 Z2283 76) 100),(R u126 Z3301 126)⟩,⟨⟨Z493,(R (R Z5649 u32 32) u96 96),Z493,Z493⟩,(R Z1603 u96 96),(R u121 Z2548 121),Z3778⟩,⟨⟨Z788,Z6046,Z788,Z788⟩,Z1903,Z2821,(R (R Z4445 u32 32) u96 96)⟩,⟨⟨Z1053,(R Z6980 u116 116),Z1053,Z1053⟩,Z2083,(R u121 Z2961 121),(R (R Z5245 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1064,Z7031,Z1064,Z1064⟩,(R u121 Z2117 121),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z319 71),Z5494,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1276 121),(R u100 (R u76 Z2288 76) 100),Z3326⟩,⟨⟨(R u76 Z525 76),Z5741,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u1 Z1666 1),Z2576,Z3787⟩,⟨⟨(R u76 Z802 76),Z6078,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u109 Z1914 109),Z2829,(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5343 u32 32) u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u30 Z1093 30),(R Z7562 u116 116),(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2171,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z341 7),Z5557,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1340 u92 92) u94 94),Z2432,Z3469⟩,⟨⟨Z626,Z5784,Z626,Z626⟩,(R Z1734 u36 36),Z2620,Z3835⟩,⟨⟨Z882,Z6358,Z882,Z882⟩,(R Z1974 u110 110),Z2863,Z4948⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5386,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z7775,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2213,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u65 Z422 65),(R (R Z5612 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1484,Z2463,Z3644⟩,⟨⟨Z683,Z5850,Z683,Z683⟩,Z1765,Z2677,Z3882⟩,⟨⟨Z908,Z6602,Z908,Z908⟩,(R u71 Z2013 71),(R (R Z2899 u54 54) u64 64),(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5436 u32 32) u96 96),Z270,Z270⟩,Z1212,Z2254,Z3255⟩,⟨⟨(R u76 Z477 76),(R (R Z5636 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1566,(R Z2506 u110 110),Z3716⟩,⟨⟨(R u71 Z740 71),(R Z5970 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z2771 u125 125),Z4290⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R Z6694 u116 116),(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,(R u100 Z2062 100),(R u57 Z2939 57),(R (R Z5222 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5297,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1073 u69 69),Z7221,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u121 Z2125 121),(R u57 Z3019 57)⟩,⟨⟨(R u71 Z327 71),Z5508,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1288,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3352⟩,⟨⟨Z538,Z5752,Z538,Z538⟩,(R u65 Z1694 65),(R (R Z2586 u54 54) u58 58),Z3803⟩,⟨⟨(R u65 Z840 65),(R Z6162 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1928,Z2836,Z4582⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5348 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R Z7603 u116 116),Z1112,Z1112⟩,(R Z2187 u110 110),(R u121 Z3057 121)⟩,⟨⟨(R u71 Z362 71),Z5584,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z1346 28),Z2437,Z3517⟩,⟨⟨(R u109 Z632 109),Z5788,(R u109 Z632 109),(R u109 Z632 109)⟩,Z1744,Z2635,Z3854⟩,⟨⟨(R u84 Z892 84),Z6450,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u7 Z1981 7),Z2868,Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5404,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),Z7818,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2232,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z5616 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1495 u94 94) u125 125),(R (R Z2478 u46 46) u64 64),Z3663⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5858,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u100 Z1793 100),(R (R Z2740 u54 54) u61 61),Z4062⟩,⟨⟨Z917,Z6618,Z917,Z917⟩,(R u71 Z2021 71),Z2908,Z5045⟩⟩,⟨⟨⟨Z288,(R (R Z5440 u32 32) u96 96),Z288,Z288⟩,Z1224,(R u76 Z2272 76),(R Z3259 u125 125)⟩,⟨⟨(R u76 Z481 76),(R (R Z5641 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1594,(R u57 Z2518 57),Z3756⟩,⟨⟨(R u71 Z748 71),(R Z6006 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1871,(R u126 Z2807 126),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R Z6757 u68 68),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,Z2070,(R u121 Z2949 121),(R (R Z5237 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z7262,Z1077,Z1077⟩,Z2138,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z5514 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u30 (R u28 Z1299 28) 30),(R (R u109 Z2347 109) u125 125),Z3373⟩,⟨⟨(R u76 Z579 76),Z5768,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u65 Z1701 65),(R Z2608 u116 116),Z3822⟩,⟨⟨(R u65 Z849 65),Z6218,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1949 u46 46) u54 54),Z2854,Z4927⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5369,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R Z7628 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2191,Z3069⟩,⟨⟨(R u71 Z369 71),(R (R Z5602 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1388 u92 92),(R u109 Z2441 109),Z3546⟩,⟨⟨(R u109 Z641 109),Z5807,(R u109 Z641 109),(R u109 Z641 109)⟩,(R u100 Z1751 100),(R Z2661 u116 116),Z3861⟩,⟨⟨Z899,Z6510,Z899,Z899⟩,(R u7 Z1990 7),Z2874,(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5410,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1171 71),(R Z7830 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2238,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z447,(R (R Z5621 u32 32) u96 96),Z447,Z447⟩,(R Z1499 u125 125),Z2489,Z3675⟩,⟨⟨(R u7 Z716 7),Z5866,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1799 100),Z2755,Z4114⟩,⟨⟨(R u84 Z947 84),Z6638,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2030,Z2920,(R (R Z5195 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,Z5466,Z292,Z292⟩,(R u57 Z1239 57),(R u100 (R u76 Z2277 76) 100),(R u126 Z3291 126)⟩,⟨⟨Z485,(R (R Z5645 u32 32) u96 96),Z485,Z485⟩,(R Z1600 u96 96),(R u121 Z2542 121),Z3763⟩,⟨⟨Z762,(R (R Z6022 u68 68) u116 116),Z762,Z762⟩,(R u109 Z1899 109),(R u126 Z2815 126),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z1044,(R Z6878 u68 68),Z1044,Z1044⟩,(R u100 Z2074 100),(R u121 Z2955 121),(R (R Z5242 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5327 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,Z7392,Z1082,Z1082⟩,(R (R Z2159 u46 46) u58 58),(R u57 Z3033 57)⟩,⟨⟨(R u7 Z335 7),(R (R Z5518 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1322,(R u109 Z2428 109),Z3384⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5780,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,Z1712,Z2613,Z3828⟩,⟨⟨(R u65 Z856 65),Z6322,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1960,Z2858,Z4935⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),Z7656,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2204,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5607 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1392 u92 92),Z2452,Z3582⟩,⟨⟨(R u30 Z664 30),Z5841,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1755,Z2665,Z3868⟩,⟨⟨(R u84 Z904 84),Z6530,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u7 Z1997 7),Z2884,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5418 u32 32) u96 96),Z247,Z247⟩,⟨Z1182,(R Z7852 u116 116),Z1182,Z1182⟩,Z2242,Z3245⟩,⟨⟨(R u76 Z470 76),(R (R Z5632 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u62 (R u30 Z1518 30) 62),(R Z2501 u110 110),Z3708⟩,⟨⟨(R u7 Z725 7),Z5871,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1849 100),(R Z2766 u125 125),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨Z958,(R Z6666 u116 116),Z958,Z958⟩,(R u100 Z2057 100),(R Z2927 u116 116),Z5205⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5475,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R u76 Z2284 76),(R u126 Z3302 126)⟩,⟨⟨(R Z514 u12 12),(R (R Z5650 u32 32) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z1604 u96 96),(R u121 Z2550 121),Z3780⟩,⟨⟨(R u76 Z791 76),Z6054,(R u76 Z791 76),(R u76 Z791 76)⟩,(R u109 Z1905 109),Z2825,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨Z1054,(R Z6990 u116 116),Z1054,Z1054⟩,(R u57 Z2086 57),(R u121 Z2962 121),(R (R Z5246 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5276,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1067,(R Z7032 u116 116),Z1067,Z1067⟩,(R u121 Z2119 121),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z320 71),Z5500,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1277 121),(R u109 Z2332 109),Z3335⟩,⟨⟨(R u76 Z526 76),Z5743,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u1 Z1672 1),(R (R Z2581 u54 54) u58 58),Z3789⟩,⟨⟨(R Z808 u96 96),Z6082,(R Z808 u96 96),(R Z808 u96 96)⟩,(R Z1920 u69 69),Z2830,(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5345 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z7598,Z1103,Z1103⟩,(R Z2183 u110 110),(R u121 Z3048 121)⟩,⟨⟨(R u7 Z342 7),Z5575,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1341,Z2433,Z3472⟩,⟨⟨Z628,Z5785,Z628,Z628⟩,(R u100 Z1739 100),Z2623,Z3837⟩,⟨⟨(R Z885 u20 20),(R Z6394 u116 116),(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z1975 u110 110),Z2864,Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5388,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z7781,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2220,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u65 Z424 65),(R (R Z5613 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1485,Z2472,Z3645⟩,⟨⟨Z689,Z5852,Z689,Z689⟩,(R Z1787 u36 36),(R (R Z2691 u20 20) u36 36),Z3883⟩,⟨⟨Z909,Z6606,Z909,Z909⟩,(R u71 Z2016 71),(R (R Z2900 u54 54) u64 64),Z5010⟩⟩,⟨⟨⟨Z284,(R (R Z5437 u32 32) u96 96),Z284,Z284⟩,(R u84 Z1215 84),(R (R Z2264 u12 12) u36 36),Z3256⟩,⟨⟨(R u76 Z478 76),(R (R Z5638 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1590,Z2507,Z3719⟩,⟨⟨(R u71 Z742 71),(R Z5986 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R u126 Z2800 126),Z4298⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z6698,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,(R u100 Z2067 100),(R u57 Z2940 57),Z5232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5301,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u69 69),Z7224,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u121 (R u109 Z2126 109) 121),(R u57 Z3020 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z5510 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 (R u28 Z1289 28) 30),(R (R (R u109 Z2344 109) u110 110) u125 125),Z3353⟩,⟨⟨Z545,Z5755,Z545,Z545⟩,(R u65 Z1695 65),Z2592,Z3805⟩,⟨⟨(R u65 Z843 65),Z6198,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1937,Z2848,Z4594⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5349 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,Z7604,Z1114,Z1114⟩,(R Z2188 u110 110),(R u121 Z3058 121)⟩,⟨⟨(R u71 Z363 71),Z5586,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1347 28),(R u109 Z2438 109),Z3519⟩,⟨⟨(R u109 Z635 109),Z5796,(R u109 Z635 109),(R u109 Z635 109)⟩,Z1746,Z2657,Z3858⟩,⟨⟨(R u84 Z894 84),(R Z6486 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u7 Z1984 7),Z2869,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5406,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1165 71),Z7820,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2233,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5618 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1496 u94 94) u125 125),(R (R Z2480 u46 46) u64 64),Z3665⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5861,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u100 Z1794 100),(R (R Z2741 u54 54) u61 61),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R Z938 u20 20),(R Z6622 u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u71 Z2022 71),Z2912,Z5049⟩⟩,⟨⟨⟨Z289,(R (R Z5441 u32 32) u96 96),Z289,Z289⟩,(R u84 Z1227 84),(R u100 Z2273 100),(R Z3260 u125 125)⟩,⟨⟨(R u76 Z482 76),(R (R Z5642 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,Z1595,(R u121 Z2535 121),Z3759⟩,⟨⟨(R u71 Z749 71),(R Z6010 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1893 u45 45),(R u126 Z2809 126),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R Z6761 u68 68),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,Z2071,(R u121 Z2951 121),(R (R Z5238 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5312,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1078 30),(R Z7263 u116 116),(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2140,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5515 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 (R u28 Z1300 28) 30),Z2401,Z3375⟩,⟨⟨(R u76 Z585 76),Z5771,(R u76 Z585 76),(R u76 Z585 76)⟩,(R u65 Z1703 65),(R Z2610 u116 116),Z3823⟩,⟨⟨(R u65 Z851 65),Z6222,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1951,Z2855,Z4931⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5371,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z7630 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2194,Z3071⟩,⟨⟨(R u71 Z370 71),(R (R Z5603 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1389 u92 92),(R u109 Z2443 109),Z3547⟩,⟨⟨(R u109 Z644 109),Z5810,(R u109 Z644 109),(R u109 Z644 109)⟩,(R u100 Z1752 100),(R Z2662 u116 116),Z3862⟩,⟨⟨(R u84 Z901 84),Z6514,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1992 7),Z2875,(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5412,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z7831,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2239,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z459,(R (R Z5622 u32 32) u96 96),Z459,Z459⟩,(R u62 (R u30 Z1507 30) 62),Z2490,Z3677⟩,⟨⟨(R u7 Z720 7),Z5867,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1805,Z2757,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u84 Z948 84),Z6642,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2044,Z2924,Z5198⟩⟩,⟨⟨⟨Z293,Z5467,Z293,Z293⟩,(R u57 Z1242 57),(R u100 Z2279 100),(R u126 Z3292 126)⟩,⟨⟨Z486,(R (R Z5646 u32 32) u96 96),Z486,Z486⟩,(R Z1601 u96 96),(R u121 Z2544 121),Z3775⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z6026 u68 68),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1900,(R u126 Z2816 126),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z1046,(R (R Z6879 u68 68) u116 116),Z1046,Z1046⟩,(R u100 Z2075 100),(R u121 Z2956 121),(R (R Z5243 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5338,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1084 30),(R Z7510 u116 116),(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R Z2160 u58 58),(R u57 Z3034 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z5519 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1336 u92 92) u94 94),(R u109 Z2429 109),Z3385⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z5781,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,Z1720,Z2614,Z3829⟩,⟨⟨Z859,Z6334,Z859,Z859⟩,Z1963,Z2859,(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5380,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),Z7659,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2207,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z415 65),(R (R Z5608 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1393,Z2454,Z3613⟩,⟨⟨(R u30 Z669 30),Z5843,(R u30 Z669 30),(R u30 Z669 30)⟩,Z1757,Z2667,Z3875⟩,⟨⟨(R u84 Z905 84),Z6574,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u71 Z2007 71),Z2885,(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,(R (R Z5432 u32 32) u96 96),Z267,Z267⟩,(R (R Z1203 u20 20) u32 32),Z2243,Z3246⟩,⟨⟨Z472,(R (R Z5633 u32 32) u96 96),Z472,Z472⟩,(R u62 (R u30 Z1519 30) 62),(R Z2502 u110 110),Z3710⟩,⟨⟨(R u71 Z733 71),Z5872,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1855 100),(R Z2767 u125 125),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z961,(R Z6682 u116 116),Z961,Z961⟩,Z2058,Z2928,Z5206⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5476,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1270 121),(R u100 Z2285 100),(R u126 Z3304 126)⟩,⟨⟨(R u76 Z520 76),(R (R Z5651 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1605,(R u121 Z2551 121),Z3782⟩,⟨⟨(R u76 Z795 76),Z6058,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u109 Z1908 109),Z2826,(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z1056,Z7005,Z1056,Z1056⟩,(R u57 Z2099 57),(R u121 Z2963 121),Z5266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24151 ok24151)
